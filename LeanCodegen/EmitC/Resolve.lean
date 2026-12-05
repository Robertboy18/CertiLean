/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Compiler.ClosedTermCache
import Lean.Compiler.LCNF.EmitUtil
import Lean.Compiler.LCNF.Internalize
import LeanCodegen.EmitC.Direct

/-!
# Resolution of LCNF data for C emission

Lean's C emitter internalizes every impure declaration before
emitting its definition. The internalization run stores refreshed parameters,
let declarations, and join declarations in `CompilerM.State.lctx`; the emitter
then obtains binder names and types from that local context.

This module retains the exact internalized declarations and the contents of
the final local context from the same sequential computation. It also resolves
C symbol names and extern modes from the environment queries used by
`LCNF.EmitC`.

Every value consumed by the transparent emitter is plain data. The queries the
emitter makes against Lean's environment are collected in `EmitEnvironment`,
and the internalized local context is kept as association lists, so the kernel
can evaluate every transparent stage on a concrete input. The real
environment enters only through `EmitEnvironment.ofEnvironment`, which the
preparation run `prepareFunctionSection` applies to the environment it reads.
-/

namespace LeanCodegen.EmitC.Resolve

open Lean
open Lean.Compiler.LCNF

/--
The environment queries made by Lean 4.35's C emitter, as plain data.

`ofEnvironment` reads each field from a real `Lean.Environment`. A concrete
value lets the kernel evaluate the transparent emitter; whether it agrees with
the environment of an actual compiler run is a property of that run, checked
by the emitter bridge rather than assumed here.
-/
structure EmitEnvironment where
  /-- `Environment.imports`. -/
  imports : Array Import
  /-- `Environment.header.isModule`. -/
  isModule : Bool
  /-- `Environment.getModulePackage?`. -/
  package? : Option PkgId
  /--
  The package of an imported module, through `getModuleIdx?` and
  `getModulePackageByIdx?`; `none` when the module has no index.
  -/
  importPackage? : Name → Option (Option PkgId)
  /-- `usesModuleFrom`. -/
  usesModuleFrom : Name → Bool
  /-- The type of a constant, through `Environment.find?`. -/
  constantType? : Name → Option Expr
  /-- `getExportNameFor?`. -/
  exportName? : Name → Option Name
  /-- `getSymbolStem`. -/
  symbolStem : Name → String
  /-- `isSimpleGroundDecl`. -/
  isSimpleGroundDecl : Name → Bool
  /-- `isClosedTermName`. -/
  isClosedTermName : Name → Bool
  /-- `getExternAttrData?`. -/
  externAttrData? : Name → Option ExternAttrData
  /-- `getExternNameFor` at a backend. -/
  externNameFor? : Name → Name → Option String
  /-- `isExternC`. -/
  isExternC : Name → Bool
  /-- `hasInitAttr`. -/
  hasInitAttr : Name → Bool
  /-- `isIOUnitInitFn`. -/
  isIOUnitInitFn : Name → Bool
  /-- `isIOUnitBuiltinInitFn`. -/
  isIOUnitBuiltinInitFn : Name → Bool
  /-- `getInitFnNameFor?`. -/
  initFnName? : Name → Option Name
  /-- `getBuiltinInitFnNameFor?`. -/
  builtinInitFnName? : Name → Option Name
  /-- `isMarkedMeta`. -/
  isMarkedMeta : Name → Bool
  /--
  `getSimpleGroundExpr`: the static value of a simple ground declaration. A view that
  does not give it answers `none` everywhere.
  -/
  simpleGroundExpr? : Name → Option SimpleGroundExpr := fun _ => none

/-- The emitter's view of a real Lean environment. -/
def EmitEnvironment.ofEnvironment
    (environment : Lean.Environment) : EmitEnvironment where
  imports := environment.imports
  isModule := environment.header.isModule
  package? := environment.getModulePackage?
  importPackage? moduleName :=
    (environment.getModuleIdx? moduleName).map
      environment.getModulePackageByIdx?
  usesModuleFrom := Lean.Compiler.LCNF.usesModuleFrom environment
  constantType? name :=
    (environment.find? name).map ConstantInfo.type
  exportName? := getExportNameFor? environment
  symbolStem := getSymbolStem environment
  isSimpleGroundDecl := Lean.Compiler.LCNF.isSimpleGroundDecl environment
  isClosedTermName := Lean.isClosedTermName environment
  externAttrData? := getExternAttrData? environment
  externNameFor? := getExternNameFor environment
  isExternC := Lean.isExternC environment
  hasInitAttr := Lean.hasInitAttr environment
  isIOUnitInitFn := Lean.isIOUnitInitFn environment
  isIOUnitBuiltinInitFn := Lean.isIOUnitBuiltinInitFn environment
  initFnName? := getInitFnNameFor? environment
  builtinInitFnName? := getBuiltinInitFnNameFor? environment
  isMarkedMeta := Lean.isMarkedMeta environment
  simpleGroundExpr? := getSimpleGroundExpr environment

/--
The impure part of an LCNF local context as association lists, in the order
returned by `Std.HashMap.toList`. Keys are distinct, so lookup agrees with the
hash maps it was read from.
-/
structure LocalTable where
  letDecls : List (FVarId × LetDecl .impure) := []
  params : List (FVarId × Param .impure) := []
  funDecls : List (FVarId × FunDecl .impure) := []

/-- Read the impure binders of a compiler local context. -/
def LocalTable.ofLCtx (localContext : LCtx) : LocalTable where
  letDecls := (localContext.letDecls .impure).toList
  params := (localContext.params .impure).toList
  funDecls := (localContext.funDecls .impure).toList

/-- The declarations returned by one sequential internalization run, with the impure local context it leaves. -/
structure InternalizedDeclarations where
  declarations : Array (Decl .impure)
  locals : LocalTable

/--
Internalize declarations sequentially in one impure `CompilerM` state, matching
the order and `uniqueIdents` setting used by `emitFns`.
-/
def internalizeDeclarations
    (declarations : Array (Decl .impure)) :
    CompilerM InternalizedDeclarations := do
  let declarations ← declarations.mapM fun declaration =>
    declaration.internalize (uniqueIdents := true)
  return {
    declarations
    locals := .ofLCtx (← get).lctx
  }

section ByteComparisons

attribute [local instance high] Utf8.FVarId.bytesBEq

/-- The binder name of a free variable in `locals`, looked up among the let declarations, then the parameters, then the
function declarations. The free variables are compared by the UTF-8 bytes of the components of their names
(`Utf8.FVarId.bytesBEq`, which is `Lean.instBEqFVarId` by `Utf8.FVarId.bytesBEq_eq`). -/
def localBinderName?
    (locals : LocalTable) (fvarId : FVarId) : Option Name :=
  if let some declaration := locals.letDecls.lookup fvarId then
    some declaration.binderName
  else if let some parameter := locals.params.lookup fvarId then
    some parameter.binderName
  else if let some declaration := locals.funDecls.lookup fvarId then
    some declaration.binderName
  else
    none

/-- The type of a free variable in `locals`, looked up among the let declarations, then the parameters, then the
function declarations. The free variables are compared by the UTF-8 bytes of the components of their names
(`Utf8.FVarId.bytesBEq`, which is `Lean.instBEqFVarId` by `Utf8.FVarId.bytesBEq_eq`). -/
def localType?
    (locals : LocalTable) (fvarId : FVarId) : Option Expr :=
  if let some declaration := locals.letDecls.lookup fvarId then
    some declaration.type
  else if let some parameter := locals.params.lookup fvarId then
    some parameter.type
  else if let some declaration := locals.funDecls.lookup fvarId then
    some declaration.type
  else
    none

/-- The C name of a free variable in `locals`: `Direct.binderName` of its `localBinderName?`. -/
def surfaceLocalName?
    (locals : LocalTable) (fvarId : FVarId) : Option String :=
  (localBinderName? locals fvarId).map Direct.binderName

/-- The function declaration recorded for a free variable in the `funDecls` of `locals`, which the context of a function
section uses as its `joinInfo`. The free variables are compared by the UTF-8 bytes of the components of their names
(`Utf8.FVarId.bytesBEq`, which is `Lean.instBEqFVarId` by `Utf8.FVarId.bytesBEq_eq`). -/
def joinDeclaration?
    (locals : LocalTable) (fvarId : FVarId) :
    Option (FunDecl .impure) :=
  locals.funDecls.lookup fvarId

end ByteComparisons

/-- The resolution errors: an export name that is not a single string component, a `c` extern entry of the unsupported
`adhoc` mode, and a function name added twice to a `FunctionTable`. -/
inductive Error where
  | invalidExportName (name : Name)
  | unsupportedExternMode (name : Name)
  | duplicateFunction (name : Name)
  deriving Repr

/-- The result of a resolution step, failing with a resolution `Error`. -/
abbrev ResolveResult (α : Type) := Except Error α

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/--
Transparent specification of `toCName`, excluding only its private
memoization cache. The name is compared with `main` by the UTF-8 bytes of its components (`Utf8.Name.bytesBEq`).
-/
def cName (environment : EmitEnvironment) (name : Name) :
    ResolveResult String :=
  match environment.exportName? name with
  | some (.str .anonymous exported) =>
      .ok exported
  | some _ =>
      .error (.invalidExportName name)
  | none =>
      .ok <|
        if name == `main then
          "_lean_main"
        else
          environment.symbolStem name

end ByteComparisons

/--
Transparent specification of `toCInitName`, excluding only its
private memoization cache.
-/
def cInitName (environment : EmitEnvironment) (name : Name) :
    ResolveResult String :=
  match environment.exportName? name with
  | some (.str .anonymous exported) =>
      .ok ("_init_" ++ exported)
  | some _ =>
      .error (.invalidExportName name)
  | none =>
      .ok ("_init_" ++ environment.symbolStem name)

/-- The reference mode of a constant: `simpleGround` if `isSimpleGroundDecl` holds for it, else `closedTerm` if it is a
closed-term name, else `ordinary`. -/
def referenceMode
    (environment : EmitEnvironment) (name : Name) :
    Direct.ReferenceMode :=
  if environment.isSimpleGroundDecl name then
    .simpleGround
  else if environment.isClosedTermName name then
    .closedTerm
  else
    .ordinary

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/-- `Lean.getExternEntryFor` with the backend names compared by the UTF-8 bytes of their components
(`Utf8.Name.bytesBEq`): the first entry of `data` for all backends or for `backend`. -/
def externEntryFor? (data : ExternAttrData) (backend : Name) : Option ExternEntry :=
  data.entries.find? fun entry =>
    entry.backend == `all || entry.backend == backend

end ByteComparisons

/-- The byte lookup `externEntryFor?` is `Lean.getExternEntryFor`. -/
theorem externEntryFor?_eq : externEntryFor? = getExternEntryFor := by
  funext data backend
  unfold externEntryFor? getExternEntryFor getExternEntryForAux
  rw [Utf8.Name.bytesBEq_eq]

/-- The call mode of a function from its `c` extern entry: `standardExtern` or `inlineExtern` for a standard or inline
entry, `ordinary` for an opaque entry or none, and the error `unsupportedExternMode` for an `adhoc` entry. The entry is
looked up by `externEntryFor?`, which compares the backend names by their UTF-8 bytes. -/
def callMode
    (environment : EmitEnvironment) (name : Name) :
    ResolveResult Direct.CallMode :=
  match (environment.externAttrData? name).bind
      (externEntryFor? · `c) with
  | some (.standard _ externName) =>
      .ok (.standardExtern externName)
  | some (.inline _ pattern) =>
      .ok (.inlineExtern pattern)
  | some .opaque
  | none =>
      .ok .ordinary
  | some (.adhoc _) =>
      .error (.unsupportedExternMode name)

/-- The reference mode used to declare a function: `ordinary` for a non-local function or one with a `c` extern name,
else its `referenceMode`. -/
def declarationMode
    (environment : EmitEnvironment)
    (isLocal : Bool)
    (name : Name) : Direct.ReferenceMode :=
  if !isLocal || (environment.externNameFor? `c name).isSome then
    .ordinary
  else
    referenceMode environment name

/-- The C name a function is declared under: its `c` extern name if it has one, else `resolvedLeanName`. -/
def declarationCName
    (environment : EmitEnvironment)
    (name : Name)
    (resolvedLeanName : String) : String :=
  (environment.externNameFor? `c name).getD resolvedLeanName

/-- The UTF-8 bytes of `_boxed`, the last component of the name of a function's boxed version
(`Lean.Compiler.LCNF.mkBoxedName`). -/
def boxedSuffixBytes : List UInt8 :=
  [95, 98, 111, 120, 101, 100]

/-- `boxedSuffixBytes` is the UTF-8 encoding of `_boxed`. -/
theorem boxedSuffixBytes_eq : boxedSuffixBytes = Utf8.bytes "_boxed" := by
  decide +kernel

/-- Whether the last component of a name is the string `_boxed`, as in the name of a function's boxed version
(`Lean.Compiler.LCNF.mkBoxedName`). The component is compared by its UTF-8 bytes with `boxedSuffixBytes`, so an
evaluation compares no strings; `endsInBoxed_eq` says that it is `Lean.Compiler.LCNF.isBoxedName`. -/
def endsInBoxed : Name → Bool
  | .str _ component => decide (Utf8.bytes component = boxedSuffixBytes)
  | _ => false

/-- `endsInBoxed` is `Lean.Compiler.LCNF.isBoxedName` at every name. -/
theorem endsInBoxed_eq (name : Name) : endsInBoxed name = isBoxedName name := by
  cases name with
  | anonymous => rfl
  | num => rfl
  | str prefixName component =>
    unfold endsInBoxed isBoxedName
    rw [boxedSuffixBytes_eq]
    by_cases boxed : component = "_boxed"
    · subst boxed
      rfl
    · simp only [Utf8.bytes_inj, boxed, decide_false]
      split
      · next same => cases same; exact absurd rfl boxed
      · rfl

/-- The `Direct.FunctionInfo` of a signature: its C and initializer names, its reference, declaration and call modes,
whether it is a boxed version (`endsInBoxed`), and the attribute and extern facts the emitter reads, where `isLocal`
distinguishes the emitted declarations from other-module ones. Fails when `cName`, `cInitName` or `callMode` fails. -/
def functionInfo
    (environment : EmitEnvironment)
    (isLocal : Bool)
    (signature : Signature .impure) :
    ResolveResult Direct.FunctionInfo := do
  let resolvedCName ← cName environment signature.name
  let resolvedInitName ← cInitName environment signature.name
  return {
    signature
    cName := resolvedCName
    declarationCName :=
      declarationCName
        environment signature.name resolvedCName
    initName := resolvedInitName
    referenceMode := referenceMode environment signature.name
    declarationMode :=
      declarationMode environment isLocal signature.name
    callMode := ← callMode environment signature.name
    hasInitAttribute := environment.hasInitAttr signature.name
    boxedName := endsInBoxed signature.name
    declarationIsExternal :=
      if isLocal then
        environment.isExternC signature.name
      else if (environment.externNameFor? `c signature.name).isSome then
        environment.isExternC signature.name
      else
        true
    declarationOmitsErased :=
      environment.isExternC signature.name
    groundValue := environment.simpleGroundExpr? signature.name
    closedTermName := environment.isClosedTermName signature.name
  }

/-- A table of resolved `Direct.FunctionInfo` entries, kept in insertion order. -/
structure FunctionTable where
  entries : List Direct.FunctionInfo

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/-- The first entry of the table whose signature has the given name, the names compared by the UTF-8 bytes of their
components (`Utf8.Name.bytesBEq`). -/
def FunctionTable.lookup
    (table : FunctionTable) (name : Name) :
    Option Direct.FunctionInfo :=
  table.entries.find? fun information =>
    information.signature.name == name

end ByteComparisons

private def FunctionTable.insert
    (table : FunctionTable)
    (information : Direct.FunctionInfo) :
    ResolveResult FunctionTable := do
  let name := information.signature.name
  if table.lookup name |>.isSome then
    throw (.duplicateFunction name)
  return {
    entries := table.entries ++ [information]
  }

private def addSignatures
    (environment : EmitEnvironment)
    (isLocal : Bool) :
    List (Signature .impure) → FunctionTable →
      ResolveResult FunctionTable
  | [], initial =>
      .ok initial
  | signature :: signatures, initial => do
      let table ←
        initial.insert
          (← functionInfo environment isLocal signature)
      addSignatures environment isLocal signatures table

/-- The function table of the local declarations followed by the other-module signatures, each resolved by
`functionInfo`; fails on a resolution error or on a name that occurs twice. -/
def resolveFunctionTable
    (environment : EmitEnvironment)
    (localDeclarations : Array (Decl .impure))
    (otherModuleDeclarations : Array (Signature .impure)) :
    ResolveResult FunctionTable := do
  let table ←
    addSignatures environment true
      (localDeclarations.toList.map Decl.toSignature) { entries := [] }
  addSignatures environment false otherModuleDeclarations.toList table

/-- The data a function section is emitted against that does not come from the environment: the closure argument limit,
a valid target model, and a partial map from inline extern calls to `Surface.InlineExpansion`s of their expanded
patterns. -/
structure RuntimeBoundary where
  closureMaxArgs : Nat
  target : Surface.TargetModel
  targetValid : target.Valid
  inlineExpansion :
    (functionName : Name) →
    (pattern : String) →
    (arguments : List Surface.Expr) →
    Option
      (Surface.InlineExpansion
        (Lean.expandExternPattern pattern
          (arguments.map Surface.Expr.render)))

/--
The resolved input of the transparent function-section emitter.

All fields are plain data. `functions_eq` records that the function table is
the resolution of the internalized and other-module declarations under
`environment`.
-/
structure FunctionSection where
  environment : EmitEnvironment
  localDeclarations : Array (Decl .impure)
  internalized : InternalizedDeclarations
  otherModuleDeclarations : Array (Signature .impure)
  functions : FunctionTable
  functions_eq :
    resolveFunctionTable environment internalized.declarations
        otherModuleDeclarations =
      .ok functions

/-- The `FunctionSection` of the given declarations, resolving the function table of the internalized and other-module
declarations; fails exactly when `resolveFunctionTable` fails. -/
def resolveFunctionSection
    (environment : EmitEnvironment)
    (localDeclarations : Array (Decl .impure))
    (internalized : InternalizedDeclarations)
    (otherModuleDeclarations : Array (Signature .impure)) :
    ResolveResult FunctionSection :=
  match functions_eq :
      resolveFunctionTable environment internalized.declarations
        otherModuleDeclarations with
  | .error error =>
      .error error
  | .ok functions =>
      .ok {
        environment
        localDeclarations
        internalized
        otherModuleDeclarations
        functions
        functions_eq
      }

/--
Collect, sort, and internalize exactly the declarations selected by the public
`emitCForDecls` entry point, then resolve the data needed by the transparent
function-section constructor.
-/
def prepareFunctionSection
    (declarationNames : Array Name) :
    CoreM (ResolveResult FunctionSection) := do
  let (localDeclarations, otherModuleDeclarations) ←
    collectUsedDecls declarationNames
  let environment ← getEnv
  let indexMap :=
    getImpureDeclIndices environment declarationNames
  let localDeclarations :=
    localDeclarations.qsort fun left right =>
      indexMap[left.name]! < indexMap[right.name]!
  CompilerM.run
    (do
      let internalized ←
        internalizeDeclarations localDeclarations
      pure <|
        resolveFunctionSection
          (.ofEnvironment environment) localDeclarations internalized
          otherModuleDeclarations)
    (phase := .impure)

/-- The `Direct.Context` of a resolved function section: local names, types and join points from the internalized
locals, function information from the function table, the fields of `runtime`, and the default current function with no
parameters. -/
def FunctionSection.context
    (resolved : FunctionSection)
    (runtime : RuntimeBoundary) : Direct.Context := {
  localName :=
    surfaceLocalName? resolved.internalized.locals
  localType :=
    localType? resolved.internalized.locals
  functionInfo :=
    resolved.functions.lookup
  joinInfo :=
    joinDeclaration? resolved.internalized.locals
  currentFunction := default
  currentParameters := #[]
  closureMaxArgs := runtime.closureMaxArgs
  target := runtime.target
  targetValid := runtime.targetValid
  inlineExpansion := runtime.inlineExpansion
}

/-- The names of the other-module declarations of a function section, in order. -/
def FunctionSection.otherModuleNames
    (resolved : FunctionSection) : List Name :=
  resolved.otherModuleDeclarations.toList.map (·.name)

/-- Emit a resolved function section as a Surface-C translation unit by `Direct.emitFunctionSection` over its
internalized declarations, in its context under `runtime`. -/
def FunctionSection.emit
    (resolved : FunctionSection)
    (runtime : RuntimeBoundary) :
    Direct.EmitResult Surface.TranslationUnit :=
  Direct.emitFunctionSection
    (resolved.context runtime)
    resolved.otherModuleNames
    resolved.internalized.declarations.toList

/--
The context of a resolved function section names a local by `surfaceLocalName?` over the
internalized locals.
-/
@[simp] theorem FunctionSection.context_localName
    (resolved : FunctionSection)
    (runtime : RuntimeBoundary)
    (fvarId : FVarId) :
    (resolved.context runtime).localName fvarId =
      surfaceLocalName? resolved.internalized.locals fvarId :=
  rfl

/--
The context of a resolved function section types a local by `localType?` over the internalized
locals.
-/
@[simp] theorem FunctionSection.context_localType
    (resolved : FunctionSection)
    (runtime : RuntimeBoundary)
    (fvarId : FVarId) :
    (resolved.context runtime).localType fvarId =
      localType? resolved.internalized.locals fvarId :=
  rfl

/--
The context of a resolved function section finds the declaration of a join point by
`joinDeclaration?` over the internalized locals.
-/
@[simp] theorem FunctionSection.context_joinInfo
    (resolved : FunctionSection)
    (runtime : RuntimeBoundary)
    (fvarId : FVarId) :
    (resolved.context runtime).joinInfo fvarId =
      joinDeclaration? resolved.internalized.locals fvarId :=
  rfl

end LeanCodegen.EmitC.Resolve
