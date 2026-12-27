/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Direct
public import CertiLean.EmitC.KeyTrie
public import Lean.Compiler.ClosedTermCache
public import Lean.Compiler.ExportAttr
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.LCNF.EmitC
public import Lean.Compiler.LCNF.EmitUtil
public import Lean.Compiler.LCNF.Internalize
public import Lean.Compiler.ModPkgExt
public import Lean.Environment

import all Lean.Compiler.ExternAttr
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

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

@[expose] public section

namespace CertiLean.EmitC.Resolve

open Lean
open Lean.Compiler.LCNF

/--
The environment queries made by Lean 4.37's C emitter, as plain data.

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

/-- The three association lists of a `LocalTable`, each split into the leaves of a `KeyTrie` by the index of the
free variable. -/
structure LocalIndex where
  letDecls : KeyTrie FVarId (LetDecl .impure)
  params : KeyTrie FVarId (Param .impure)
  funDecls : KeyTrie FVarId (FunDecl .impure)

/-- The `LocalIndex` of a local table: each of its lists in the leaves of a `KeyTrie` by `FVarId.index`, of the
depth `KeyTrie.depthFor` of the length of the list, so that a leaf holds a few entries when the indices spread. -/
def LocalTable.index (locals : LocalTable) : LocalIndex where
  letDecls := .ofList FVarId.index (KeyTrie.depthFor locals.letDecls.length) locals.letDecls
  params := .ofList FVarId.index (KeyTrie.depthFor locals.params.length) locals.params
  funDecls := .ofList FVarId.index (KeyTrie.depthFor locals.funDecls.length) locals.funDecls

/-- The local table of the entries of `index` in the leaves of `fvarId`: the locals of the same index as `fvarId`. A
lookup of `fvarId` in it scans one leaf of each list instead of the whole list. -/
def LocalIndex.table (index : LocalIndex) (fvarId : FVarId) : LocalTable where
  letDecls := index.letDecls.bucket (FVarId.index fvarId)
  params := index.params.bucket (FVarId.index fvarId)
  funDecls := index.funDecls.bucket (FVarId.index fvarId)

/-- `surfaceLocalName?` of a free variable in the leaves of its index is `surfaceLocalName?` in the whole table. -/
theorem surfaceLocalName?_index_table (locals : LocalTable) (fvarId : FVarId) :
    surfaceLocalName? (locals.index.table fvarId) fvarId = surfaceLocalName? locals fvarId := by
  simp only [surfaceLocalName?, localBinderName?, LocalIndex.table, LocalTable.index,
    KeyTrie.lookup_bucket_ofList]

/-- `localType?` of a free variable in the leaves of its index is `localType?` in the whole table. -/
theorem localType?_index_table (locals : LocalTable) (fvarId : FVarId) :
    localType? (locals.index.table fvarId) fvarId = localType? locals fvarId := by
  simp only [localType?, LocalIndex.table, LocalTable.index, KeyTrie.lookup_bucket_ofList]

/-- `joinDeclaration?` of a free variable in the leaves of its index is `joinDeclaration?` in the whole table. -/
theorem joinDeclaration?_index_table (locals : LocalTable) (fvarId : FVarId) :
    joinDeclaration? (locals.index.table fvarId) fvarId = joinDeclaration? locals fvarId := by
  simp only [joinDeclaration?, LocalIndex.table, LocalTable.index, KeyTrie.lookup_bucket_ofList]

end ByteComparisons

/-- The resolution errors: an export name that is not a single string component, a `c` extern entry of the unsupported
`adhoc` mode, and a function name added twice to a `FunctionTable`. -/
inductive Error where
  | invalidExportName (name : Name)
  | unsupportedExternMode (name : Name)
  | duplicateFunction (name : Name)
  deriving Repr

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/--
Transparent specification of `toCName`, excluding only its private
memoization cache. The name is compared with `main` by the UTF-8 bytes of its components (`Utf8.Name.bytesBEq`).
-/
def cName (environment : EmitEnvironment) (name : Name) :
    Except Error String :=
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
private memoization cache. The prefix is put in front by `Utf8.append`, which is `++` (`Utf8.append_eq`).
-/
def cInitName (environment : EmitEnvironment) (name : Name) :
    Except Error String :=
  match environment.exportName? name with
  | some (.str .anonymous exported) =>
      .ok (Utf8.append "_init_" exported)
  | some _ =>
      .error (.invalidExportName name)
  | none =>
      .ok (Utf8.append "_init_" (environment.symbolStem name))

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
    Except Error Direct.CallMode :=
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

/-- The reference mode used to declare a function: `ordinary` for a function with a `c` extern name, its
`referenceMode` for a local function, `closedTerm` for a non-local one whose `referenceMode` is `closedTerm` (a closed
term that the section declares without its initializer's definition), else `ordinary`. -/
def declarationMode
    (environment : EmitEnvironment)
    (isLocal : Bool)
    (name : Name) : Direct.ReferenceMode :=
  if (environment.externNameFor? `c name).isSome then
    .ordinary
  else if isLocal then
    referenceMode environment name
  else if referenceMode environment name = .closedTerm then
    .closedTerm
  else
    .ordinary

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
  | anonymous | num => rfl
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
    Except Error Direct.FunctionInfo := do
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

/-- The entries of a function table keyed by the names of their signatures, in the leaves of a `KeyTrie` by
`Name.index`, of the depth `KeyTrie.depthFor` of the number of entries. -/
def FunctionTable.index (table : FunctionTable) : KeyTrie Name Direct.FunctionInfo :=
  .ofList Name.index (KeyTrie.depthFor table.entries.length)
    (table.entries.map fun information => (information.signature.name, information))

/-- The entry of a name in its leaf of `table.index`, the names compared by the UTF-8 bytes of their components. It
is expanded where it is used (`macro_inline`), so that compiled code builds the index once where the function is made,
not at every name it is asked. -/
@[macro_inline] def FunctionTable.indexed (table : FunctionTable) : Name → Option Direct.FunctionInfo :=
  let index := table.index
  fun name => (index.bucket (Name.index name)).lookup name

/-- The lookup of a name in its leaf of `table.index` is `FunctionTable.lookup`, the first entry of that name. -/
theorem FunctionTable.indexed_eq (table : FunctionTable) (name : Name) :
    table.indexed name = table.lookup name := by
  show (table.index.bucket (Name.index name)).lookup name = _
  rw [FunctionTable.index, KeyTrie.lookup_bucket_ofList, FunctionTable.lookup]
  induction table.entries with
  | nil => rfl
  | cons information entries ih =>
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases same : information.signature.name = name
    · rw [same, beq_self_eq_true]
    · rw [beq_false_of_ne same, beq_false_of_ne (Ne.symm same), ih]

end ByteComparisons

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/-- Resolve the signatures in order by `functionInfo` onto `resolved`: the entries so far, newest first, and the names
of their signatures in the leaves of a `KeyTrie` by `Name.index`. Fails on a resolution error or on a name that is
already there (compared by the UTF-8 bytes of its components). -/
def addSignatures
    (environment : EmitEnvironment)
    (isLocal : Bool) :
    List (Signature .impure) → List Direct.FunctionInfo × KeyTrie Name Unit →
      Except Error (List Direct.FunctionInfo × KeyTrie Name Unit)
  | [], resolved =>
      .ok resolved
  | signature :: signatures, (entries, seen) => do
      let information ← functionInfo environment isLocal signature
      let name := information.signature.name
      let key := Name.index name
      if ((seen.bucket key).lookup name).isSome then
        throw (.duplicateFunction name)
      addSignatures environment isLocal signatures
        (information :: entries, seen.insert key (name, ()))

end ByteComparisons

/-- The function table of the local declarations followed by the other-module signatures, each resolved by
`functionInfo`, in that order; fails on a resolution error or on a name that occurs twice, at the first such
signature. -/
def resolveFunctionTable
    (environment : EmitEnvironment)
    (localDeclarations : Array (Decl .impure))
    (otherModuleDeclarations : Array (Signature .impure)) :
    Except Error FunctionTable := do
  let resolved ←
    addSignatures environment true
      (localDeclarations.toList.map Decl.toSignature)
      ([], .empty (KeyTrie.depthFor (localDeclarations.size + otherModuleDeclarations.size)))
  let (entries, _) ←
    addSignatures environment false otherModuleDeclarations.toList resolved
  return { entries := entries.reverse }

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
    Except Error FunctionSection :=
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
Sort the local declarations `used.1` by their index among `declarationNames`, internalize them, and
resolve the data needed by the transparent function-section constructor, with the other-module
signatures `used.2`. A declaration without an index is an error.
-/
def prepareUsedDeclarations
    (declarationNames : Array Name)
    (used : Array (Decl .impure) × Array (Signature .impure)) :
    CoreM (Except Error FunctionSection) := do
  let (localDeclarations, otherModuleDeclarations) := used
  let environment ← getEnv
  let indexMap :=
    getImpureDeclIndices environment declarationNames
  for declaration in localDeclarations do
    unless indexMap.contains declaration.name do
      throwError "no index of the compiled declaration {declaration.name}"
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

/--
Collect, sort, and internalize exactly the declarations selected by the public
`emitCForDecls` entry point (`collectUsedDecls`, then `prepareUsedDeclarations`).
-/
def prepareFunctionSection
    (declarationNames : Array Name) :
    CoreM (Except Error FunctionSection) := do
  prepareUsedDeclarations declarationNames (← collectUsedDecls declarationNames)

/-- The state of `collectUsedDeclsCut`: the names visited, the local declarations and the
signatures collected. -/
structure CutState where
  visited : NameSet := {}
  localDeclarations : Array (Decl .impure) := #[]
  signatures : Array (Signature .impure) := #[]

/--
The declarations that `names` use, as `collectUsedDecls` finds them, except that a local closed
term not in `names` that is not simple ground is not entered: its signature goes with the
other-module signatures, so the section declares it, with its `_once` cell and its initializer,
without defining the initializer (`Resolve.declarationMode`), and the declarations that only its
initializer uses are left out.
-/
partial def collectUsedDeclsCut (names : Array Name) :
    CoreM (Array (Decl .impure) × Array (Signature .impure)) := do
  let (_, state) ← go names |>.run {}
  return (state.localDeclarations, state.signatures)
where
  go (targets : Array Name) : StateRefT CutState CoreM Unit :=
    targets.forM fun name => do
      if (← get).visited.contains name then return
      modify fun state => { state with visited := state.visited.insert name }
      let environment ← getEnv
      if let some declaration ← getLocalImpureDecl? name then
        if !names.contains name && isClosedTermName environment name &&
            !isSimpleGroundDecl environment name then
          modify fun state => { state with signatures := state.signatures.push declaration.toSignature }
        else
          modify fun state =>
            { state with localDeclarations := state.localDeclarations.push declaration }
          declaration.value.forCodeM (·.forM visitCode)
          if let some initializer := getBuiltinInitFnNameFor? environment declaration.name <|>
              getInitFnNameFor? environment declaration.name then
            go #[initializer]
      else if let some signature ← getImpureSignature? name then
        modify fun state => { state with signatures := state.signatures.push signature }
      else
        throwError "collectUsedDeclsCut: no declaration or signature for {name}"
  visitCode (code : Code .impure) : StateRefT CutState CoreM Unit := do
    match code with
    | .let declaration _ =>
      match declaration.value with
      | .const callee .. | .fap callee .. | .pap callee .. => go #[callee]
      | _ => return ()
    | _ => return ()

/-- The `Direct.Context` of a resolved function section: local names, types and join points from the internalized locals
(looked up in the leaves of their index, `LocalTable.index`, built once), function information from the leaves of the
index of the function table (`FunctionTable.indexed`, the same answers as `FunctionTable.lookup` by
`FunctionSection.context_functionInfo`), the fields of `runtime`, and the default current function with no parameters.
-/
def FunctionSection.context
    (resolved : FunctionSection)
    (runtime : RuntimeBoundary) : Direct.Context :=
  let locals := resolved.internalized.locals.index
  {
  localName := fun fvarId =>
    surfaceLocalName? (locals.table fvarId) fvarId
  localType := fun fvarId =>
    localType? (locals.table fvarId) fvarId
  functionInfo := resolved.functions.indexed
  joinInfo := fun fvarId =>
    joinDeclaration? (locals.table fvarId) fvarId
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
    Except Direct.Error Surface.TranslationUnit :=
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
  surfaceLocalName?_index_table _ fvarId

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
  localType?_index_table _ fvarId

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
  joinDeclaration?_index_table _ fvarId

/--
The context of a resolved function section finds the information of a function by
`FunctionTable.lookup` over the function table.
-/
@[simp] theorem FunctionSection.context_functionInfo
    (resolved : FunctionSection)
    (runtime : RuntimeBoundary)
    (name : Name) :
    (resolved.context runtime).functionInfo name = resolved.functions.lookup name :=
  FunctionTable.indexed_eq _ name

end CertiLean.EmitC.Resolve
