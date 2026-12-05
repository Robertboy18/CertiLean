/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Main

/-!
# Recordings of one code generator run

A `Recording` holds, as plain data, what Lean's compiler and C emitter compute
for one `emitCForDecls` call: the emitter's environment answers as finite
tables, the impure declarations, the emitter's internalized copies, the
other-module signatures and the closure-arity limit. `Recording.output` is the C
file of the transparent emitter on that data.

The impure LCNF types `UInt32`, `UInt8`, `tobj` and `obj`, the free variables
`_uniq.index`, owned parameters, the constructor information of field-free
constructors, the literal `let`s of the internalized `cases` on `Color` in
`EndToEnd.ToneOf`, the package name and the emitter's
view of an example module's environment, which the recorded examples share, are
defined here once. The constructor information of `Option` (`noneInfo`,
`someInfo`) is in `Impure.Layout`.

`record_codegen` (in `Tactic.Codegen.Record`) builds a recording from the real
compiler, and `check_bridge` (in `Tactic.Codegen.Bridge`) checks a recording
against the real compiler, preparation run, environment and emitter.
-/

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC

/-! ## Finite tables -/

deriving instance BEq for SimpleGroundArg
deriving instance BEq for SimpleGroundExpr

/-- A function on a finite key set: recorded answers and a default. -/
structure Table (κ α : Type) where
  entries : List (κ × α)
  default : α

/-- The recorded answer at `key`, or the default. -/
def Table.get {κ α : Type} [BEq κ] (table : Table κ α) (key : κ) : α :=
  (table.entries.lookup key).getD table.default

/-- The emitter's environment queries, each recorded at the keys it is asked. -/
structure EnvironmentRecord where
  imports : Array Import
  isModule : Bool
  package? : Option PkgId
  importPackage? : Table Name (Option (Option PkgId))
  usesModuleFrom : Table Name Bool
  constantType? : Table Name (Option Expr)
  exportName? : Table Name (Option Name)
  symbolStem : Table Name String
  isSimpleGroundDecl : Table Name Bool
  isClosedTermName : Table Name Bool
  externAttrData? : Table Name (Option ExternAttrData)
  externNameFor? : Table (Name × Name) (Option String)
  isExternC : Table Name Bool
  hasInitAttr : Table Name Bool
  isIOUnitInitFn : Table Name Bool
  isIOUnitBuiltinInitFn : Table Name Bool
  initFnName? : Table Name (Option Name)
  builtinInitFnName? : Table Name (Option Name)
  isMarkedMeta : Table Name Bool
  simpleGroundExpr? : Table Name (Option SimpleGroundExpr)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The environment view that answers every query from the tables, the names looked up by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def EnvironmentRecord.toEmitEnvironment (r : EnvironmentRecord) :
    Resolve.EmitEnvironment where
  imports := r.imports
  isModule := r.isModule
  package? := r.package?
  importPackage? := r.importPackage?.get
  usesModuleFrom := r.usesModuleFrom.get
  constantType? := r.constantType?.get
  exportName? := r.exportName?.get
  symbolStem := r.symbolStem.get
  isSimpleGroundDecl := r.isSimpleGroundDecl.get
  isClosedTermName := r.isClosedTermName.get
  externAttrData? := r.externAttrData?.get
  externNameFor? backend name := r.externNameFor?.get (backend, name)
  isExternC := r.isExternC.get
  hasInitAttr := r.hasInitAttr.get
  isIOUnitInitFn := r.isIOUnitInitFn.get
  isIOUnitBuiltinInitFn := r.isIOUnitBuiltinInitFn.get
  initFnName? := r.initFnName?.get
  builtinInitFnName? := r.builtinInitFnName?.get
  isMarkedMeta := r.isMarkedMeta.get
  simpleGroundExpr? := r.simpleGroundExpr?.get

end ByteComparisons

/-- The keys of every table at which `view` and the record disagree. -/
def EnvironmentRecord.mismatches (view : Resolve.EmitEnvironment)
    (r : EnvironmentRecord) : List String :=
  let check {κ α : Type} [BEq α] (label : String) (render : κ → String)
      (table : Table κ α) (real : κ → α) : List String :=
    table.entries.filterMap fun (key, value) =>
      if real key == value then none else some s!"{label} {render key}"
  let name (n : Name) := toString n
  (if view.imports == r.imports then [] else ["imports"]) ++
  (if view.isModule == r.isModule then [] else ["isModule"]) ++
  (if view.package? == r.package? then [] else ["package?"]) ++
  check "importPackage?" name r.importPackage? view.importPackage? ++
  check "usesModuleFrom" name r.usesModuleFrom view.usesModuleFrom ++
  check "constantType?" name r.constantType? view.constantType? ++
  check "exportName?" name r.exportName? view.exportName? ++
  check "symbolStem" name r.symbolStem view.symbolStem ++
  check "isSimpleGroundDecl" name r.isSimpleGroundDecl view.isSimpleGroundDecl ++
  check "isClosedTermName" name r.isClosedTermName view.isClosedTermName ++
  check "externAttrData?" name r.externAttrData? view.externAttrData? ++
  check "externNameFor?" (fun (b, n) => s!"{b} {n}") r.externNameFor?
    (fun (b, n) => view.externNameFor? b n) ++
  check "isExternC" name r.isExternC view.isExternC ++
  check "hasInitAttr" name r.hasInitAttr view.hasInitAttr ++
  check "isIOUnitInitFn" name r.isIOUnitInitFn view.isIOUnitInitFn ++
  check "isIOUnitBuiltinInitFn" name r.isIOUnitBuiltinInitFn
    view.isIOUnitBuiltinInitFn ++
  check "initFnName?" name r.initFnName? view.initFnName? ++
  check "builtinInitFnName?" name r.builtinInitFnName? view.builtinInitFnName? ++
  check "isMarkedMeta" name r.isMarkedMeta view.isMarkedMeta ++
  check "simpleGroundExpr?" name r.simpleGroundExpr? view.simpleGroundExpr?

/--
Record `view` at the keys the transparent emitter queries: the emitted and
called declarations, `main`, the imports, the `Lean` prefix and backend `c`.
-/
def EnvironmentRecord.ofView (view : Resolve.EmitEnvironment)
    (names : List Name) : EnvironmentRecord :=
  let table {α : Type} (f : Name → α) (default : α) : Table Name α :=
    { entries := names.map fun n => (n, f n), default }
  { imports := view.imports
    isModule := view.isModule
    package? := view.package?
    importPackage? :=
      { entries := view.imports.toList.map fun i =>
          (i.module, view.importPackage? i.module)
        default := none }
    usesModuleFrom := { entries := [(`Lean, view.usesModuleFrom `Lean)], default := false }
    constantType? := { entries := [(`main, view.constantType? `main)], default := none }
    exportName? := table view.exportName? none
    symbolStem := table view.symbolStem ""
    isSimpleGroundDecl := table view.isSimpleGroundDecl false
    isClosedTermName := table view.isClosedTermName false
    externAttrData? := table view.externAttrData? none
    externNameFor? :=
      { entries := names.map fun n => ((`c, n), view.externNameFor? `c n)
        default := none }
    isExternC := table view.isExternC false
    hasInitAttr := table view.hasInitAttr false
    isIOUnitInitFn := table view.isIOUnitInitFn false
    isIOUnitBuiltinInitFn := table view.isIOUnitBuiltinInitFn false
    initFnName? := table view.initFnName? none
    builtinInitFnName? := table view.builtinInitFnName? none
    isMarkedMeta := table view.isMarkedMeta false
    simpleGroundExpr? := table view.simpleGroundExpr? none }

/-! ## The recording -/

/--
What Lean's compiler and the emitter's preparation computed for one
`emitCForDecls moduleName declarationNames` call: the environment answers, the
impure declarations, their internalized copies with the local context, the
other-module signatures, and the runtime's closure-arity limit.
-/
structure Recording where
  moduleName : Name
  declarationNames : Array Name
  environment : EnvironmentRecord
  localDeclarations : Array (Decl .impure)
  internalized : Resolve.InternalizedDeclarations
  otherModuleDeclarations : Array (Signature .impure)
  closureMaxArgs : Nat

/-- The environment view answering from the recorded tables. -/
def Recording.emitEnvironment (r : Recording) : Resolve.EmitEnvironment :=
  r.environment.toEmitEnvironment

/-- The function section resolved from the recording. -/
def Recording.resolved (r : Recording) : Except String Resolve.FunctionSection :=
  match Resolve.resolveFunctionSection r.emitEnvironment r.localDeclarations
      r.internalized r.otherModuleDeclarations with
  | .ok resolved => .ok resolved
  | .error error => .error s!"the resolver failed: {reprStr error}"

/-- The pinned LP64 runtime boundary with the recorded closure-arity limit. -/
def Recording.runtime (r : Recording) : Resolve.RuntimeBoundary where
  closureMaxArgs := r.closureMaxArgs
  target := .lp64
  targetValid := by
    simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
      Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  inlineExpansion _ _ _ := none

/-- The C file of the transparent emitter on the recording. -/
def Recording.output (r : Recording) : Except String String := do
  let resolved ← r.resolved
  let unit ← match resolved.emit r.runtime with
    | .ok unit => pure unit
    | .error error => throw s!"the function section emitter failed: {reprStr error}"
  let initialization ←
    match Initialization.initializationAndMainText r.moduleName r.emitEnvironment
        resolved.localDeclarations with
    | .ok text => pure text
    | .error error => throw s!"the initialization emitter failed: {reprStr error}"
  pure (Envelope.fileHeaderText r.moduleName r.environment.imports ++
    unit.render ++ initialization ++ Envelope.fileFooterText)

/-! ## Data shared by the recordings -/

/-- The type `UInt32` in impure LCNF. -/
def uint32 : Expr := .const ``UInt32 []

/-- The type `UInt8` in impure LCNF, which represents `Bool` and enumerations. -/
def uint8 : Expr := .const ``UInt8 []

/--
The `let` binding the literal `10` in the `red` alternative of the internalized
`cases` on `Color` in `EndToEnd.ToneOf`.
-/
def redLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 2
  type := uint32
  value := .lit (.uint32 10)

/--
The `let` binding the literal `20` in the `green` alternative of the internalized
`cases` on `Color` in `EndToEnd.ToneOf`.
-/
def greenLet : LetDecl .impure where
  fvarId := uniqFVarId 3
  binderName := .num `_x 3
  type := uint32
  value := .lit (.uint32 20)

/--
The `let` binding the literal `30` in the `blue` alternative of the internalized
`cases` on `Color` in `EndToEnd.ToneOf`.
-/
def blueLet : LetDecl .impure where
  fvarId := uniqFVarId 4
  binderName := .num `_x 4
  type := uint32
  value := .lit (.uint32 30)

/-- The package of this library, as recorded by Lake. -/
def package : PkgId := "leanCodegen"

/--
The emitter's view of the environment of an example module that imports
`LeanCodegen.Program.Unit` and `LeanCodegen.Tactic.Kernel`. For each example that
uses it, it answers every query the emitter makes for that module as the real
environment does; the example's bridge check compares each answer.
-/
def environment : Resolve.EmitEnvironment where
  imports := #[
    { module := `Init },
    { module := `Init, isMeta := true },
    { module := `LeanCodegen.Program.Unit },
    { module := `LeanCodegen.Tactic.Kernel }]
  isModule := false
  package? := some package
  importPackage? moduleName :=
    if moduleName == `Init then
      some none
    else if moduleName == `LeanCodegen.Program.Unit ||
        moduleName == `LeanCodegen.Tactic.Kernel then
      some (some package)
    else
      none
  usesModuleFrom modulePrefix := modulePrefix == `Lean
  constantType? _ := none
  exportName? _ := none
  symbolStem name := Mangle.name name ("lp_" ++ Mangle.string package ++ "_")
  isSimpleGroundDecl _ := false
  isClosedTermName _ := false
  externAttrData? _ := none
  externNameFor? _ _ := none
  isExternC _ := false
  hasInitAttr _ := false
  isIOUnitInitFn _ := false
  isIOUnitBuiltinInitFn _ := false
  initFnName? _ := none
  builtinInitFnName? _ := none
  isMarkedMeta _ := false

/-- The impure type `tobj` of an object that may be a boxed scalar. -/
def tobj : Expr := .const `tobj []

/-- The impure type `obj` of an object that is always a heap object. -/
def obj : Expr := .const `obj []

/-- An owned parameter with free variable `_uniq.index`, binder name `binderName`
and type `type`. -/
def parameter (index : Nat) (binderName : Name) (type : Expr) :
    Param .impure where
  fvarId := uniqFVarId index
  binderName := binderName
  type := type
  borrow := false

/-- The constructor information of a field-free constructor `name` with tag
`index`. -/
def constructor (name : Name) (index : Nat) : CtorInfo where
  name := name
  cidx := index
  size := 0
  usize := 0
  ssize := 0

end LeanCodegen.EndToEnd

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EndToEnd.constructor LeanCodegen.EndToEnd.parameter
