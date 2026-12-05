/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.EntryCheck.Render

/-!
# No persistence at the erased type, and the base rendering theorems as corollaries

Scope: the typed initialization builder `InitializationClight.declarationStatements` at a
parameterless declaration with an initializer.

**The erased type.** Lean 4.35 marks the value of such a declaration persistent exactly when its
type is an object type (`emitMarkPersistent` of Lean's `EmitC.lean`: `if decl.type.isObj then`).
The base typed builder (an earlier form, copied below) marks it for every non-scalar type.
`erasedDeclaration` (type `erased`, which is neither a scalar nor an object type, with the
initializer `initValue` in the emit environment `environment`) separates the two:
`erased_statements` is the current builder's result there, with no `lean_mark_persistent`
statement, and `base_erased_statements` the base builder's, with one; `erased_text` is its
rendering through `Render.declarationStatements_render`, which has no premise.
`object_statements` is the object-type case, where both mark it. `base_erased_excluded`:
the base exclusion `initializerTypesCheck` rejected exactly this declaration.

**The base theorems.** The base `Initialization.declarationInitializationText`
(copied first, so that the base `declarationStatements` copy reuses its matcher as the original
does), `declarationStatements`, `localStatements`, `phaseSection` and
`InitializationClight.build` of `LeanCodegen/EmitC/Init.lean`, `Clight.build`
of `LeanCodegen/Program/Unit.lean`, and `initializerTypesCheck`, `initializersCheck` and
`of_initializersCheck` of `LeanCodegen/EndToEnd/EntryCheck/Render.lean`, word for word, under
their full names in a separate namespace.
`declarationStatements_base` and its consequences equate each base builder with the current
one where every declaration passes the base `initializerTypesCheck`, and the base rendering
theorems (`declarationStatements_render`, `mapM_render`, `localStatements_render`,
`phaseSection_render`, `initialization_render`, `sections_render`, `render_eq_of_valid`) are
proved from the current ones under their full names in that namespace.
-/

namespace LeanCodegenTest.InitializerBase.LeanCodegen.EmitC.Initialization

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EmitC.Initialization

/-- The initialization text of one declaration. For an `IO Unit` initializer (a builtin one only when `isBuiltin`): a
checked call of it and `lean_dec_ref(res);`. For a parameterless declaration with an initializer (`builtinInitFnName?`
first when `isBuiltin`, then `initFnName?`): a checked call of the initializer, the assignment of its result (unboxed
for a scalar type), `markPersistentText` for a non-scalar type and `lean_dec_ref(res);`. For another parameterless
declaration that is neither a closed term nor a simple ground declaration: `x = init();` with the `Resolve.cInitName`
function and `markPersistentText`. Otherwise the empty text. -/
def declarationInitializationText
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure)
    (isBuiltin : Bool) : RenderResult String := do
  let declarationName ←
    liftResolve <| Resolve.cName environment declaration.name
  if
      (isBuiltin &&
          environment.isIOUnitBuiltinInitFn declaration.name) ||
        environment.isIOUnitInitFn declaration.name then
    return (
      withErrRetText (declarationName ++ "()") ++
        line "lean_dec_ref(res);")
  else if declaration.params.isEmpty then
    let initializer? :=
      (if isBuiltin then
          environment.builtinInitFnName? declaration.name
        else
          none) <|>
        environment.initFnName? declaration.name
    match initializer? with
    | some initializer =>
        let initializerName ←
          liftResolve <| Resolve.cName environment initializer
        let assignment :=
          if declaration.type.isScalar then
            line <|
              declarationName ++ " = " ++
                unboxOpName declaration.type ++
                "(lean_io_result_get_value(res));"
          else
            line <|
              declarationName ++
                " = lean_io_result_get_value(res);"
        let persistence ←
          if declaration.type.isScalar then
            pure ""
          else
            markPersistentText environment declaration
        return (
          withErrRetText (initializerName ++ "()") ++
            assignment ++ persistence ++
            line "lean_dec_ref(res);")
    | none =>
        if
            environment.isClosedTermName declaration.name ||
              environment.isSimpleGroundDecl declaration.name then
          return ""
        else
          let initializerName ←
            liftResolve <|
              Resolve.cInitName environment declaration.name
          let persistence ←
            markPersistentText environment declaration
          return (
            line
                (declarationName ++ " = " ++
                  initializerName ++ "();") ++
              persistence)
  else
    return ""

end LeanCodegenTest.InitializerBase.LeanCodegen.EmitC.Initialization

namespace LeanCodegenTest.InitializerBase.LeanCodegen.EmitC.InitializationClight

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open _root_.LeanCodegen.CompCert.V318
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EmitC.InitializationClight

/-- The statements initializing one declaration, by the case split of `Initialization.declarationInitializationText`;
fails with `unsupportedType` when the declaration type has no Surface-C type. -/
def declarationStatements
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure)
    (isBuiltin : Bool) : BuildResult (List Statement) := do
  let declarationName ←
    liftInitialization <|
      Initialization.liftResolve <|
        Resolve.cName environment declaration.name
  if
      (isBuiltin &&
          environment.isIOUnitBuiltinInitFn declaration.name) ||
        environment.isIOUnitInitFn declaration.name then
    pure <|
      withErrRet (Direct.runtimeCall declarationName objectPointer []) ++
        [decrementResult]
  else if declaration.params.isEmpty then
    let initializer? :=
      (if isBuiltin then
          environment.builtinInitFnName? declaration.name
        else
          none) <|>
        environment.initFnName? declaration.name
    match initializer? with
    | some initializer =>
        let initializerName ←
          liftInitialization <|
            Initialization.liftResolve <|
              Resolve.cName environment initializer
        let type ← ofImpureType declaration.type
        let assignment :=
          assignIoValue declarationName type <|
            if declaration.type.isScalar then
              some (Initialization.unboxOpName declaration.type)
            else
              none
        let persistence :=
          if declaration.type.isScalar then
            []
          else
            [markPersistent declarationName]
        pure <|
          withErrRet (Direct.runtimeCall initializerName objectPointer []) ++
            [assignment] ++ persistence ++ [decrementResult]
    | none =>
        if
            environment.isClosedTermName declaration.name ||
              environment.isSimpleGroundDecl declaration.name then
          return []
        else
          let initializerName ←
            liftInitialization <|
              Initialization.liftResolve <|
                Resolve.cInitName environment declaration.name
          let type ← ofImpureType declaration.type
          let persistence :=
            if declaration.type.isObj then
              [markPersistent declarationName]
            else
              []
          pure <|
            [directInitialize
              declarationName type initializerName] ++
              persistence
  else
    return []

/-- The concatenated `declarationStatements` of the declarations of phase `phases`, selected and with `isBuiltin` set as
in `Initialization.localInitializationsText`. -/
def localStatements
    (environment : Resolve.EmitEnvironment)
    (declarations : List (Decl .impure))
    (phases : IRPhases) : BuildResult (List Statement) := do
  let statements ← declarations.mapM fun declaration =>
    if
        phases == .all ||
          ((phases == .comptime) ==
            environment.isMarkedMeta declaration.name) then
      declarationStatements
        environment declaration (isBuiltin := phases != .comptime)
    else
      pure []
  return statements.flatten

/-- The section of a module's initialization function for phase `phases`: the guard check and set, the runtime
initializer call, checked calls of the imported initializers, `localStatements` and `return
lean_io_result_mk_ok(lean_box(0));`. -/
def phaseSection
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure))
    (phases : IRPhases) : BuildResult Section := do
  let importedFunctions ←
    liftInitialization <|
      Initialization.importedInitializationFunctions
        environment phases
  let initialized :=
    "_G_" ++ mkModuleInitializationPrefix phases ++ "initialized"
  let functionName :=
    Initialization.moduleInitializationFunctionName
      moduleName environment phases
  let runtime :=
    Initialization.runtimeInitialization? moduleName environment phases
  let locals ←
    localStatements environment declarations.toList phases
  return {
    importedDeclarations := importedFunctions
    runtimeInitialization := runtime
    initialized
    functionName
    statements :=
      [
        .returnIf
          (global initialized .bool)
          okZero,
        .setTrue (global initialized .bool)
      ] ++
      runtimeInitializationCall runtime ++
      importedFunctions.flatMap importedCall ++
      locals ++
      [.return okZero]
  }

/-- The initialization program of a module: the `.runtime`, `.comptime` and legacy sections when `environment.isModule`,
else the single `.all` section. -/
def build
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) :
    BuildResult Program := do
  if environment.isModule then
    let runtime ←
      phaseSection
        moduleName environment declarations .runtime
    let comptime ←
      phaseSection
        moduleName environment declarations .comptime
    let legacy ←
      legacySection moduleName environment
    return {
      sections := [runtime, comptime, legacy]
    }
  else
    let all ←
      phaseSection moduleName environment declarations .all
    return {
      sections := [all]
    }

end LeanCodegenTest.InitializerBase.LeanCodegen.EmitC.InitializationClight

namespace LeanCodegenTest.InitializerBase.LeanCodegen.EmitC.Clight

open Lean
open Lean.Compiler.LCNF
open _root_.LeanCodegen.CompCert.V318
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EmitC.Clight

/-- The base `Clight.build`, word for word. -/
def build
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) :
    BuildResult GeneratedSections := do
  let initialization ←
    liftInitialization <|
      InitializationClight.build
        moduleName environment declarations
  let entryPoint ←
    match declarations.find? fun declaration =>
        declaration.name == `main with
    | some declaration =>
        some <$> liftEntryPoint
          (EntryPointClight.build
            moduleName environment declaration)
    | none =>
        pure none
  return {
    initialization
    entryPoint
  }

end LeanCodegenTest.InitializerBase.LeanCodegen.EmitC.Clight

namespace LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EmitC.InitializationClight

/-- Whether the typed and the text emitter agree on the persistence of `declaration`: it has
parameters, a scalar or an object type, or no initializer (see the module docstring). -/
def initializerTypesCheck (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure) : Bool :=
  !declaration.params.isEmpty || declaration.type.isScalar || declaration.type.isObj ||
    ((environment.builtinInitFnName? declaration.name).isNone &&
      (environment.initFnName? declaration.name).isNone)

/-- Whether every declaration of `declarations` passes `initializerTypesCheck`. -/
def initializersCheck (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) : Bool :=
  declarations.toList.all (initializerTypesCheck environment)

/-- `initializersCheck` gives `initializerTypesCheck` at every declaration. -/
theorem of_initializersCheck {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    (checked : initializersCheck environment declarations = true) :
    ∀ declaration ∈ declarations.toList, initializerTypesCheck environment declaration = true :=
  List.all_eq_true.mp checked

end LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render

namespace LeanCodegenTest.EndToEnd.ErasedInitializer

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType

/-- A scalar impure type is not an object type (`Render`'s private lemma). -/
theorem isObj_eq_false_of_isScalar {type : Lean.Expr} (scalar : type.isScalar = true) :
    type.isObj = false := by
  unfold Lean.Expr.isScalar at scalar
  split at scalar <;> first | rfl | (simp at scalar)

open LeanCodegen.EmitC
open LeanCodegen.EmitC.InitializationClight

/-- The base `initializerTypesCheck` makes the base and the current `declarationStatements` equal:
they differ only at a parameterless declaration with an initializer whose type is neither a
scalar nor an object type. -/
theorem declarationStatements_base {environment : Resolve.EmitEnvironment}
    {declaration : Decl .impure} {isBuiltin : Bool}
    (agrees : InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck environment
      declaration = true) :
    InitializerBase.LeanCodegen.EmitC.InitializationClight.declarationStatements environment declaration
        isBuiltin =
      InitializationClight.declarationStatements environment declaration isBuiltin := by
  unfold InitializerBase.LeanCodegen.EmitC.InitializationClight.declarationStatements
    InitializationClight.declarationStatements
  rw [Initialization.isScalarType_eq, Initialization.isObjType_eq]
  cases hs : declaration.type.isScalar
  · cases ho : declaration.type.isObj
    · have excluded : declaration.params.isEmpty = false ∨
          ((environment.builtinInitFnName? declaration.name).isNone = true ∧
            (environment.initFnName? declaration.name).isNone = true) := by
        simpa [InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck, hs, ho]
          using agrees
      rcases excluded with hp | ⟨hb, hi⟩
      · simp only [hp, Bool.false_eq_true, ite_false]
        try rfl
      · simp only [Option.isNone_iff_eq_none] at hb hi
        cases isBuiltin <;> simp only [hb, hi, Bool.false_eq_true, ite_false, ite_true,
          HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;>
          try rfl
    · simp only [ite_true]
      try rfl
  · simp only [isObj_eq_false_of_isScalar hs, Bool.false_eq_true, ite_false, ite_true]
    try rfl

/-- `List.mapM` of two functions that agree on every member of the list. -/
theorem mapM_agree {α β : Type} {first second : α → BuildResult β} :
    ∀ {items : List α}, (∀ item ∈ items, first item = second item) →
      items.mapM first = items.mapM second
  | [], _ => rfl
  | item :: items, agree => by
      simp only [List.mapM_cons, agree item List.mem_cons_self,
        mapM_agree (fun other member => agree other (List.mem_cons_of_mem _ member))]

/-- The base and the current statements of the declarations that `select` keeps are equal when
every declaration passes the base `initializerTypesCheck`. -/
theorem mapM_base {environment : Resolve.EmitEnvironment} {select : Decl .impure → Bool}
    {isBuiltin : Bool} {declarations : List (Decl .impure)}
    (agrees : ∀ declaration ∈ declarations,
      InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck environment
        declaration = true) :
    declarations.mapM (fun declaration =>
        if select declaration = true then
          InitializerBase.LeanCodegen.EmitC.InitializationClight.declarationStatements environment
            declaration isBuiltin
        else pure []) =
      declarations.mapM (fun declaration =>
        if select declaration = true then
          InitializationClight.declarationStatements environment declaration isBuiltin
        else pure []) :=
  mapM_agree fun declaration member => by
    rw [declarationStatements_base (agrees declaration member)]

/-- The base and the current `localStatements` are equal when every declaration passes the base
`initializerTypesCheck`. -/
theorem localStatements_base {environment : Resolve.EmitEnvironment}
    {declarations : List (Decl .impure)} {phases : IRPhases}
    (agrees : ∀ declaration ∈ declarations,
      InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck environment
        declaration = true) :
    InitializerBase.LeanCodegen.EmitC.InitializationClight.localStatements environment declarations
        phases =
      InitializationClight.localStatements environment declarations phases := by
  unfold InitializerBase.LeanCodegen.EmitC.InitializationClight.localStatements
    InitializationClight.localStatements
  rw [mapM_base agrees]

/-- The base and the current `phaseSection` are equal when every declaration passes the base
`initializerTypesCheck`. -/
theorem phaseSection_base {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)} {phases : IRPhases}
    (agrees : ∀ declaration ∈ declarations.toList,
      InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck environment
        declaration = true) :
    InitializerBase.LeanCodegen.EmitC.InitializationClight.phaseSection moduleName environment
        declarations phases =
      InitializationClight.phaseSection moduleName environment declarations phases := by
  unfold InitializerBase.LeanCodegen.EmitC.InitializationClight.phaseSection
    InitializationClight.phaseSection
  rw [localStatements_base agrees]

/-- The base and the current `InitializationClight.build` are equal when every declaration
passes the base `initializerTypesCheck`. -/
theorem build_base {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    (agrees : ∀ declaration ∈ declarations.toList,
      InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck environment
        declaration = true) :
    InitializerBase.LeanCodegen.EmitC.InitializationClight.build moduleName environment declarations =
      InitializationClight.build moduleName environment declarations := by
  unfold InitializerBase.LeanCodegen.EmitC.InitializationClight.build InitializationClight.build
  simp only [phaseSection_base agrees]

/-- The base and the current `Clight.build` are equal when every declaration passes the base
`initializerTypesCheck`. -/
theorem clightBuild_base {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    (agrees : ∀ declaration ∈ declarations.toList,
      InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck environment
        declaration = true) :
    InitializerBase.LeanCodegen.EmitC.Clight.build moduleName environment declarations =
      Clight.build moduleName environment declarations := by
  unfold InitializerBase.LeanCodegen.EmitC.Clight.build Clight.build
  rw [build_base agrees, Utf8.Name.bytesBEq_eq]
  rfl

end LeanCodegenTest.EndToEnd.ErasedInitializer

namespace LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EmitC.InitializationClight

/-- The base `declarationStatements_render`, from the current one (which has no premise) and
`declarationStatements_base`. -/
theorem declarationStatements_render {environment : Resolve.EmitEnvironment}
    {declaration : Decl .impure} {isBuiltin : Bool} {statements : List Statement}
    (agrees : initializerTypesCheck environment declaration = true)
    (built : InitializerBase.LeanCodegen.EmitC.InitializationClight.declarationStatements environment
      declaration isBuiltin = .ok statements) :
    Initialization.declarationInitializationText environment declaration isBuiltin =
      .ok (renderStatements statements) := by
  rw [_root_.LeanCodegenTest.EndToEnd.ErasedInitializer.declarationStatements_base agrees]
    at built
  exact _root_.LeanCodegen.EndToEnd.EntryCheck.Render.declarationStatements_render built

/-- The base `mapM_render`, from the current one and `mapM_base`. -/
theorem mapM_render {environment : Resolve.EmitEnvironment} {select : Decl .impure → Bool}
    {isBuiltin : Bool} :
    ∀ {declarations : List (Decl .impure)} {statements : List (List Statement)},
      (∀ declaration ∈ declarations, initializerTypesCheck environment declaration = true) →
      declarations.mapM (fun declaration =>
          if select declaration = true then
            InitializerBase.LeanCodegen.EmitC.InitializationClight.declarationStatements environment
              declaration isBuiltin
          else pure []) = .ok statements →
      declarations.mapM (fun declaration =>
          if select declaration = true then
            Initialization.declarationInitializationText environment declaration isBuiltin
          else pure "") = .ok (statements.map renderStatements) := by
  intro declarations statements agrees built
  rw [_root_.LeanCodegenTest.EndToEnd.ErasedInitializer.mapM_base agrees] at built
  exact _root_.LeanCodegen.EndToEnd.EntryCheck.Render.mapM_render built

/-- The base `localStatements_render`, from the current one and `localStatements_base`. -/
theorem localStatements_render {environment : Resolve.EmitEnvironment}
    {declarations : List (Decl .impure)} {phases : IRPhases} {statements : List Statement}
    (agrees : ∀ declaration ∈ declarations, initializerTypesCheck environment declaration = true)
    (built : InitializerBase.LeanCodegen.EmitC.InitializationClight.localStatements environment
      declarations phases = .ok statements) :
    Initialization.localInitializationsText environment declarations phases =
      .ok (renderStatements statements) := by
  rw [_root_.LeanCodegenTest.EndToEnd.ErasedInitializer.localStatements_base agrees] at built
  exact _root_.LeanCodegen.EndToEnd.EntryCheck.Render.localStatements_render built

/-- The base `phaseSection_render`, from the current one and `phaseSection_base`. -/
theorem phaseSection_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)} {phases : IRPhases} {part : Section}
    (agrees : ∀ declaration ∈ declarations.toList,
      initializerTypesCheck environment declaration = true)
    (built : InitializerBase.LeanCodegen.EmitC.InitializationClight.phaseSection moduleName environment
      declarations phases = .ok part) :
    Initialization.phaseInitializationText moduleName environment declarations phases =
      .ok part.render := by
  rw [_root_.LeanCodegenTest.EndToEnd.ErasedInitializer.phaseSection_base agrees] at built
  exact _root_.LeanCodegen.EndToEnd.EntryCheck.Render.phaseSection_render built

/-- The base `initialization_render`, from the current one and `build_base`. -/
theorem initialization_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)} {program : Program}
    (agrees : ∀ declaration ∈ declarations.toList,
      initializerTypesCheck environment declaration = true)
    (built : InitializerBase.LeanCodegen.EmitC.InitializationClight.build moduleName environment
      declarations = .ok program) :
    Initialization.moduleInitializationsText moduleName environment declarations =
      .ok program.render := by
  rw [_root_.LeanCodegenTest.EndToEnd.ErasedInitializer.build_base agrees] at built
  exact _root_.LeanCodegen.EndToEnd.EntryCheck.Render.initialization_render built

/-- The base `sections_render`, from the current one and `clightBuild_base`. -/
theorem sections_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)} {sections : Clight.GeneratedSections}
    (agrees : ∀ declaration ∈ declarations.toList,
      initializerTypesCheck environment declaration = true)
    (built : InitializerBase.LeanCodegen.EmitC.Clight.build moduleName environment declarations =
      .ok sections) :
    Initialization.initializationAndMainText moduleName environment declarations =
      .ok sections.render := by
  rw [_root_.LeanCodegenTest.EndToEnd.ErasedInitializer.clightBuild_base agrees] at built
  exact _root_.LeanCodegen.EndToEnd.EntryCheck.Render.sections_render built

end LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render

namespace LeanCodegenTest.EndToEnd.ErasedInitializer

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open LeanCodegen.EmitC
open LeanCodegen.EmitC.InitializationClight

/-- An emit environment in which every declaration has the initializer `initValue` and the C
name of a name is its last string component. -/
def environment : Resolve.EmitEnvironment where
  imports := #[]
  isModule := false
  package? := none
  importPackage? _ := none
  usesModuleFrom _ := false
  constantType? _ := none
  exportName? _ := none
  symbolStem
    | .str _ last => last
    | _ => "anonymous"
  isSimpleGroundDecl _ := false
  isClosedTermName _ := false
  externAttrData? _ := none
  externNameFor? _ _ := none
  isExternC _ := false
  hasInitAttr _ := false
  isIOUnitInitFn _ := false
  isIOUnitBuiltinInitFn _ := false
  initFnName? _ := some `initValue
  builtinInitFnName? _ := none
  isMarkedMeta _ := false

/-- A parameterless declaration of the impure type `erased`, neither a scalar nor an object type. -/
def erasedDeclaration : Decl .impure where
  name := `erasedValue
  levelParams := []
  type := ImpureType.erased
  params := #[]
  value := .extern { entries := [] }
  inlineAttr? := none

/-- A parameterless declaration of the impure object type `object`. -/
def objectDeclaration : Decl .impure where
  name := `objectValue
  levelParams := []
  type := ImpureType.object
  params := #[]
  value := .extern { entries := [] }
  inlineAttr? := none

/-- At the erased type the typed builder calls the initializer, assigns its value and
releases the result, with no `lean_mark_persistent` (Lean 4.35's `emitMarkPersistent` tests
`isObj`). The base builder's result differs (`base_erased_statements`). -/
theorem erased_statements :
    InitializationClight.declarationStatements environment erasedDeclaration false =
      .ok (withErrRet (Direct.runtimeCall "initValue" objectPointer []) ++
        [assignIoValue "erasedValue" .leanObjectPointer none, decrementResult]) := by
  rfl

/-- The base builder marks the erased value persistent. -/
theorem base_erased_statements :
    InitializerBase.LeanCodegen.EmitC.InitializationClight.declarationStatements environment
        erasedDeclaration false =
      .ok (withErrRet (Direct.runtimeCall "initValue" objectPointer []) ++
        [assignIoValue "erasedValue" .leanObjectPointer none, markPersistent "erasedValue",
          decrementResult]) := by
  rfl

/-- The base exclusion rejected the erased declaration. -/
theorem base_erased_excluded :
    InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck environment
      erasedDeclaration = false := by
  rfl

/-- At an object type the typed builder marks the value persistent. -/
theorem object_statements :
    InitializationClight.declarationStatements environment objectDeclaration false =
      .ok (withErrRet (Direct.runtimeCall "initValue" objectPointer []) ++
        [assignIoValue "objectValue" .leanObjectPointer none, markPersistent "objectValue",
          decrementResult]) := by
  rfl

/-- The text emitter's initialization of the erased declaration is the rendering of
`erased_statements` (`Render.declarationStatements_render`, no premise). -/
theorem erased_text :
    Initialization.declarationInitializationText environment erasedDeclaration false =
      .ok (renderStatements (withErrRet (Direct.runtimeCall "initValue" objectPointer []) ++
        [assignIoValue "erasedValue" .leanObjectPointer none, decrementResult])) :=
  LeanCodegen.EndToEnd.EntryCheck.Render.declarationStatements_render erased_statements

end LeanCodegenTest.EndToEnd.ErasedInitializer

/-! ## The base `Evaluation.Valid`

The base `render_eq_of_valid` reaches the typed builder through `Evaluation.Valid`: its field
`stages`, whose field `build_eq` is about `Clight.build`. The base `Evaluation.Stages` and
`Evaluation.Valid` of `LeanCodegen/EndToEnd/Evaluation.lean` are copied word for word under their
full names in the namespace of the base copies, over the base `Clight.build` above. `valid_base`
gives the current validity from the base one where every declaration passes the base
`initializerTypesCheck`, and the base `render_eq_of_valid` is the current one at the base
`Evaluation.Valid`. -/

namespace LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open _root_.LeanCodegen.CompCert.V318
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EndToEnd

/-- The base `Evaluation.Stages`, word for word (over the base `Clight.build`). -/
structure Evaluation.Stages (cfg : Config) (r : Recording) (resolved : Resolve.FunctionSection)
    (e : Evaluation) : Prop where
  ready : (FunctionSectionReadiness.check resolved r.runtime).isSome = true
  emit_eq : resolved.emit r.runtime = .ok e.unit
  callable : (PartialApplicationCallableReadiness.check resolved r.runtime e.unit).isOk = true
  lowers : (ToClight.lowerTranslationUnit cfg.context e.unit).isOk = true
  initialization_eq :
    Initialization.initializationAndMainText r.moduleName r.emitEnvironment
        r.localDeclarations =
      .ok r.initializationText
  build_eq :
    _root_.LeanCodegenTest.InitializerBase.LeanCodegen.EmitC.Clight.build r.moduleName
        r.emitEnvironment r.localDeclarations =
      .ok e.sections
  fileCallable :
    (PartialApplicationCallableReadiness.check resolved r.runtime
      (e.fileUnit cfg)).isOk = true
  lower_eq : ToClight.lowerTranslationUnit cfg.context (e.fileUnit cfg) = .ok e.lowered
  definitions_emitted :
    ∀ f ∈ e.definitions, f.declaration ∈ r.internalized.declarations.toList ∧
      Direct.emitFunctionDefinition (resolved.context r.runtime) f.declaration =
        .ok (some f.definition) ∧
      ToClight.lowerFunction cfg.context f.definition f.stringTable = .ok f.lowered

/-- The base `Evaluation.Valid`, word for word (over the base `Evaluation.Stages`). -/
structure Evaluation.Valid (cfg : Config) (r : Recording) (e : Evaluation) : Prop where
  functions_eq :
    Resolve.resolveFunctionTable r.emitEnvironment r.internalized.declarations
        r.otherModuleDeclarations =
      .ok e.functions
  stages :
    _root_.LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.Evaluation.Stages cfg r
      (r.functionSection e.functions functions_eq) e

end LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd

namespace LeanCodegenTest.EndToEnd.ErasedInitializer

open LeanCodegen.EndToEnd

/-- A base-valid evaluation is valid when every declaration passes the base
`initializerTypesCheck`: the two `Clight.build` agree there (`clightBuild_base`). -/
theorem valid_base {cfg : Config} {r : Recording} {e : Evaluation}
    (agrees : ∀ declaration ∈ r.localDeclarations.toList,
      InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initializerTypesCheck r.emitEnvironment
        declaration = true)
    (valid : InitializerBase.LeanCodegen.EndToEnd.Evaluation.Valid cfg r e) : e.Valid cfg r :=
  let stages := valid.stages
  ⟨valid.functions_eq, ⟨stages.ready, stages.emit_eq, stages.callable, stages.lowers,
    stages.initialization_eq, (clightBuild_base agrees).symm.trans stages.build_eq,
    stages.fileCallable, stages.lower_eq, stages.definitions_emitted⟩⟩

end LeanCodegenTest.EndToEnd.ErasedInitializer

namespace LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render

/-- The base `render_eq_of_valid`: the current one, which has no premise `initializersCheck`, at
the base `Evaluation.Valid` (`valid_base`). -/
theorem render_eq_of_valid {cfg : _root_.LeanCodegen.EndToEnd.Config}
    {r : _root_.LeanCodegen.EndToEnd.Recording} {e : _root_.LeanCodegen.EndToEnd.Evaluation}
    (valid : _root_.LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.Evaluation.Valid cfg r e)
    (agrees : initializersCheck r.emitEnvironment r.localDeclarations = true) :
    e.sections.render = r.initializationText :=
  _root_.LeanCodegen.EndToEnd.EntryCheck.Render.render_eq_of_valid
    (_root_.LeanCodegenTest.EndToEnd.ErasedInitializer.valid_base
      (of_initializersCheck agrees) valid)

end LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render
