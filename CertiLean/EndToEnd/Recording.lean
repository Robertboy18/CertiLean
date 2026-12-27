/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Main

/-!
# Recordings of one code generator run

A `Recording` holds, as plain data, what Lean's compiler and C emitter compute
for one `emitCForDecls` call: the emitter's environment answers as finite
tables, the impure declarations, the emitter's internalized copies, the
other-module signatures and the closure-arity limit. `Recording.output` is the C
file of the transparent emitter on that data.

The impure LCNF types `UInt32`, `UInt8`, `tobj` and `obj`, the free variables
`_uniq.index`, owned parameters, the constructor information of field-free
constructors, the C names and modes of an ordinary emitted declaration
(`ordinaryInfo`), the literal `let`s of the internalized `cases` on `Color` in
`EndToEnd.ToneOf`, the package name and the emitter's
view of an example module's environment (and its variant with one export,
`exportEnvironment`), which the recorded examples share, are defined here once. The
constructor information of `Option` (`noneInfo`, `someInfo`) is in `Impure.Layout`.

`certilean_record` (in `Tactic.Certify.Record`) builds a recording from the real
compiler, and `check_bridge` (in `Tactic.Certify.Bridge`) checks a recording
against the real compiler, preparation run, environment and emitter.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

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

/-- The entries of `table` in the leaves of a `KeyTrie` by `index`, of the depth `KeyTrie.depthFor` of the number of
entries. -/
def Table.trie {κ α : Type} (index : κ → Nat) (table : Table κ α) : KeyTrie κ α :=
  KeyTrie.ofList index (KeyTrie.depthFor table.entries.length) table.entries

/-- The recorded answer at `key` in its leaf of `trie` by `index`, or `default`. -/
def Table.answer {κ α : Type} [BEq κ] (index : κ → Nat) (trie : KeyTrie κ α) (default : α) (key : κ) : α :=
  ((trie.bucket (index key)).lookup key).getD default

/-- The answers of `table` from the leaves of its `Table.trie` by `index`. It is expanded where it is used
(`macro_inline`), so that compiled code builds the tree once where the function is made, not at every key it is
asked. -/
@[macro_inline] def Table.getIn {κ α : Type} [BEq κ] (index : κ → Nat) (table : Table κ α) : κ → α :=
  Table.answer index (table.trie index) table.default

/-- For every lawful boolean equality and every index, `Table.getIn` is `Table.get`. -/
theorem Table.getIn_eq {κ α : Type} [BEq κ] [LawfulBEq κ] (index : κ → Nat) (table : Table κ α) :
    table.getIn index = table.get := by
  funext key
  simp only [Table.getIn, Table.answer, Table.trie, Table.get, KeyTrie.lookup_bucket_ofList]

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
components (`EmitC.Utf8.Name.bytesBEq`) in the leaves of their `Name.index` (`Table.getIn`, which is `Table.get` by
`Table.getIn_eq`). -/
def EnvironmentRecord.toEmitEnvironment (r : EnvironmentRecord) :
    Resolve.EmitEnvironment where
  imports := r.imports
  isModule := r.isModule
  package? := r.package?
  importPackage? := r.importPackage?.getIn Name.index
  usesModuleFrom := r.usesModuleFrom.getIn Name.index
  constantType? := r.constantType?.getIn Name.index
  exportName? := r.exportName?.getIn Name.index
  symbolStem := r.symbolStem.getIn Name.index
  isSimpleGroundDecl := r.isSimpleGroundDecl.getIn Name.index
  isClosedTermName := r.isClosedTermName.getIn Name.index
  externAttrData? := r.externAttrData?.getIn Name.index
  externNameFor? := Function.curry (r.externNameFor?.getIn fun key => Name.index key.2)
  isExternC := r.isExternC.getIn Name.index
  hasInitAttr := r.hasInitAttr.getIn Name.index
  isIOUnitInitFn := r.isIOUnitInitFn.getIn Name.index
  isIOUnitBuiltinInitFn := r.isIOUnitBuiltinInitFn.getIn Name.index
  initFnName? := r.initFnName?.getIn Name.index
  builtinInitFnName? := r.builtinInitFnName?.getIn Name.index
  isMarkedMeta := r.isMarkedMeta.getIn Name.index
  simpleGroundExpr? := r.simpleGroundExpr?.getIn Name.index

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
def package : PkgId := "certiLean"

/--
The emitter's view of the environment of an example module that imports
`CertiLean.Program.Unit` and `CertiLean.Base.Kernel`. For each example that
uses it, it answers every query the emitter makes for that module as the real
environment does; the example's bridge check compares each answer.
-/
def environment : Resolve.EmitEnvironment where
  imports := #[
    { module := `Init },
    { module := `Init, isMeta := true },
    { module := `CertiLean.Program.Unit },
    { module := `CertiLean.Base.Kernel }]
  isModule := false
  package? := some package
  importPackage? moduleName :=
    if moduleName == `Init then
      some none
    else if moduleName == `CertiLean.Program.Unit ||
        moduleName == `CertiLean.Base.Kernel then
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

/-- `environment` with the one export `@[export exported] name`: `exportName?` answers
`exported` at `name` and nothing at every other name. Inlined, so a recorded example's
definition compiles to the structure it builds. -/
@[inline] def exportEnvironment (name exported : Name) : Resolve.EmitEnvironment :=
  { environment with exportName? := fun other => if other == name then some exported else none }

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

/-- The C names and modes the emitter resolves for an emitted declaration with signature
`signature` and C name `cName` that has no attribute, `extern` or boxed name: it is declared and
called as `cName`, its initializer is `_init_` followed by `cName`, and its reference,
declaration and call modes are ordinary. Inlined, so a recorded example's definition compiles to
the structure it builds. -/
@[inline] def ordinaryInfo (signature : Signature .impure) (cName : String) :
    Direct.FunctionInfo where
  signature
  cName
  declarationCName := cName
  initName := "_init_" ++ cName
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

end CertiLean.EndToEnd

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EndToEnd.constructor CertiLean.EndToEnd.parameter
