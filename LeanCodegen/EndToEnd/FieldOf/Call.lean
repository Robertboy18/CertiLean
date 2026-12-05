/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.FieldOf.Field

/-!
# `fieldOf` calls `field`: the module closed by the general theorem

`fieldOfFunction.declaration`, the internalized declaration of `fieldOf` that the pipeline run
`evaluation` records, has the body `fieldOfCode`: `let _x.5 := field p.4; return _x.5`
(`fieldOfValue_eq`, checked by the kernel). `fieldOfPlacement` places that body in its lowered C
function `fieldOfLowered`.

`fieldDeclarations` is the module `[fieldDeclaration, fieldOfDeclaration]`, and `functions` sends
`field` and `fieldOf` to their lowered C functions.

`fieldOfReady` certifies the body of `fieldOf` (`CalleeBodyReady`) with `body_ready`: one kernel
evaluation of the body validator `BodyModule.validate` over the call target `field`
(`CallTarget.ofLookup` at the identifier `fieldIdentifier` under which `checked` defines
`fieldLowered.function`), and `BodyModule.validate_sound`.
`closedPrimitives_callsRefine` closes the module: with `fieldModuleCallee` and
`fieldOfModuleCallee`, `bodiesRefine_of_moduleCallees` and `callsRefine_closeCalls` give
`CallsRefine` for the calls of `closedPrimitives`, the primitives of `Source.Model.prims` with the
calls answered by the closed call relation of `fieldDeclarations`.

Kept while `lake exe certify` does not certify `field` (the body validator leaves
the hole `let fst.2 := proj[0] p.1`) or `fieldOf`: this module is the sole
evidence for a module call of a function with a projection.
-/

namespace LeanCodegen.EndToEnd.FieldOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

noncomputable section

/-! ## The body of `fieldOf` -/

/-- The internalized declaration of `fieldOf`. -/
abbrev fieldOfDeclaration : Decl .impure :=
  fieldOfFunction.declaration

/-- The internalized parameter `p.4 : obj` of `fieldOf`, borrowed. -/
abbrev fieldOfParameter : Param .impure where
  fvarId := uniqFVarId 4
  binderName := .num `p 4
  type := obj
  borrow := true

/-- The internalized call `let _x.5 := field p.4` of `fieldOf`. -/
abbrev fieldCallLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := uint32
  value := .fap `LeanCodegen.EndToEnd.FieldOf.field #[.fvar (uniqFVarId 4)]

/-- The impure LCNF body of `fieldOf`. -/
abbrev fieldOfCode : Code .impure :=
  .let fieldCallLet (.return fieldCallLet.fvarId)

theorem fieldOfValue_eq : fieldOfDeclaration.value = .code fieldOfCode := by
  kernel_rfl

theorem fieldOfParams_eq : fieldOfDeclaration.params = #[fieldOfParameter] := by
  kernel_rfl

codegen_certificate declaration_mem (name := fieldOfDeclaration_mem)
    (declaration := fieldOfDeclaration) (function := fieldOfFunction)

/-- The emitter context inside `fieldOf`. -/
abbrev fieldOfContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) fieldOfDeclaration

/-- The C names and modes the emitter resolves for `fieldOf`. -/
def fieldOfInformation : Direct.FunctionInfo :=
  okValue (Direct.requireFunction (resolved.context runtime) fieldOfDeclaration.name)
    (by decide +kernel)

theorem fieldOfRequireFunction_eq :
    Direct.requireFunction (resolved.context runtime) fieldOfDeclaration.name =
      .ok fieldOfInformation :=
  eq_okValue _ _

theorem fieldOfDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) fieldOfDeclaration =
      .ok (some fieldOfFunction.definition) := by
  kernel_rfl

codegen_certificate lowered_eq (name := fieldOfLowered_eq) (function := fieldOfFunction)
    (lowered := fieldOfLowered)

/-! ## The emitted placement -/

/-- The lowering of `fieldOf`'s parameter list from the string table it is lowered with. -/
def fieldOfParameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((fieldOfFunction.definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := fieldOfFunction.stringTable })
    (by decide +kernel)

/-- The lowering state at `_start` of `fieldOf`. -/
abbrev fieldOfStartState : ToClight.State :=
  fieldOfParameterLowering.2

/-- The Surface-C body the emitter produces for `fieldOf`. -/
def fieldOfSurfaceBody : Surface.Statement :=
  okValue (Direct.emitCode fieldOfContext fieldOfCode) (by decide +kernel)

/-- The checked Clight lowering of `fieldOf`'s body at `_start`. -/
def fieldOfBodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [fieldOfSurfaceBody]).run fieldOfStartState)
    (by decide +kernel)

/-- The emitted placement of `fieldOf`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
def fieldOfPlacement
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement fieldOfContext fieldOfCode clightContext fieldOfLowered
      continuation where
  definition := fieldOfFunction.definition
  stringTable := fieldOfFunction.stringTable
  parameters := fieldOfParameterLowering.1
  parameterState := fieldOfStartState
  bodyInitialLoweringState := fieldOfStartState
  bodyFinalLoweringState := fieldOfBodyLowering.2
  surfaceOuterBefore := []
  body := fieldOfSurfaceBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := fieldOfBodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := fieldOfLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-! ## Facts about the lowered function and the emitter context -/

/-- The parameter of `fieldOf`'s C function: `lean_object *v_p_4_`. -/
theorem fieldOfLowered_parameters :
    fieldOfLowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_p_4_", objectType)] := by
  kernel_rfl

/-- The local of `fieldOf`'s C function: the word `field` returns. -/
theorem fieldOfLowered_variables :
    fieldOfLowered.function.variables =
      [(LP64ClightContext.sourceIdentifier "v___x_5_", .int .i32 .unsigned Clight.noAttr)] := by
  kernel_rfl

codegen_certificate emitJoinPoints_eq (name := fieldOfEmitJoinPoints_eq)
    (context := fieldOfContext) (code := fieldOfCode)

codegen_certificate localType (name := fieldOfContext_localType)
    (context := fieldOfContext) (fvar := uniqFVarId 4) (type := obj)

/-! ## The module -/

/-- The name of the internalized declaration of `field`. -/
theorem fieldDeclaration_name : fieldDeclaration.name = `LeanCodegen.EndToEnd.FieldOf.field := by
  kernel_rfl

/-- The name of the internalized declaration of `fieldOf`. -/
theorem fieldOfDeclaration_name :
    fieldOfDeclaration.name = `LeanCodegen.EndToEnd.FieldOf.fieldOf := by
  kernel_rfl

/-- The declarations of the module: `field` and `fieldOf`, which calls `field`. -/
abbrev fieldDeclarations : List (Decl .impure) :=
  [fieldDeclaration, fieldOfDeclaration]

/-- The Clight functions of the module's declarations: the lowered functions of `field` and
`fieldOf`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = `LeanCodegen.EndToEnd.FieldOf.field then some fieldLowered.function
  else if name = `LeanCodegen.EndToEnd.FieldOf.fieldOf then some fieldOfLowered.function
  else none

/-! ## The compiler readiness of `fieldOf` -/

/-- The C local of the parameter of `fieldOf`: `lean_object *v_p_4_`. -/
def fieldOfParameterBinding : ToClight.LocalBinding where
  sourceName := "v_p_4_"
  identifier := LP64ClightContext.sourceIdentifier "v_p_4_"
  type := objectType
  kind := .variable

theorem fieldOfStartState_locals : fieldOfStartState.locals = [fieldOfParameterBinding] := by
  kernel_rfl

/-- `fieldOf` calls `field`, of arity one, and matches on no constructor. -/
def fieldOfGlobals : GlobalInfo where
  functionArity name := if name = `LeanCodegen.EndToEnd.FieldOf.field then some 1 else none
  constructorTags _ := []

theorem fieldOfGlobalsCovered : Readiness.ContextCoversGlobals fieldOfContext fieldOfGlobals :=
  .ofSingleFunction (fun _ => rfl) fieldInformation (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    ⟨⟨.uint32, by kernel_rfl⟩, ⟨.object, by kernel_rfl⟩, trivial⟩

theorem fieldOfParameterLookup :
    ToClight.findLocal? fieldOfParameterBinding.sourceName fieldOfStartState.locals =
      some fieldOfParameterBinding := by
  rw [fieldOfStartState_locals]
  simp [ToClight.findLocal?, fieldOfParameterBinding]

theorem fieldOfParameterTypeTranslation :
    ToClight.ofType LP64ClightContext.context (.pointer .leanObject) =
      .ok fieldOfParameterBinding.type := by
  kernel_rfl

/-- The checked binding of `fieldOf`'s parameter at `_start`. -/
def fieldOfParameterOrigin :
    LocalBindingOrigin fieldOfContext LP64ClightContext.context fieldOfStartState
      (uniqFVarId 4) where
  sourceName := fieldOfParameterBinding.sourceName
  sourceSurfaceType := .pointer .leanObject
  binding := fieldOfParameterBinding
  localEmission := by kernel_rfl
  bindingLookup := fieldOfParameterLookup
  typeTranslation := fieldOfParameterTypeTranslation
  variableKind := rfl

/-- The compiler readiness of `fieldOf`'s body: the call of `field` on the parameter, returned. -/
theorem fieldOfCodeReady :
    CodeReady fieldOfGlobals RuntimeLimits.lean64
      (Scope.empty.addParams fieldOfDeclaration.params.toList) fieldOfCode := by
  have members : fieldOfDeclaration.params.toList = [fieldOfParameter] := by
    rw [fieldOfParams_eq]
  rw [members]
  exact
    .letDecl
      ⟨rfl, by
        simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
          Scope.addVariable, Scope.empty]⟩
      (by
        simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
          Scope.empty])
      (.return (Or.inl rfl))

/-- The lowering identifiers of `fieldOf`'s locals at `_start` are their source identifiers. -/
theorem fieldOfLoweringIdentifiers :
    fieldOfStartState.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [fieldOfStartState_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

/-- `fieldOf`'s body calls `field`, not `fieldOf`. -/
theorem fieldOfSelfCallsReady :
    Readiness.CodeSelfCallsReady fieldOfContext.currentFunction
      fieldOfContext.currentParameters.toList fieldOfCode :=
  .letDecl (fun same => absurd same (by decide +kernel)) .return

/-- `fieldOf`'s body creates no partial application. -/
def fieldOfPartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) fieldOfContext LP64ClightContext.context fieldOfCode :=
  .letDecl () .return

/-- `fieldOf`'s body creates no partial application in its generated function. -/
def fieldOfPartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady fieldOfContext
      LP64ClightContext.context fieldOfLowered.function fieldOfCode :=
  .letDecl () .return

/-! ## The callee -/

/-- `fieldOf` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
def fieldOfCallee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context FieldOf.runtime
  directContext := fieldOfContext
  declaration := fieldOfDeclaration
  code := fieldOfCode
  info := fieldOfInformation
  lowered := fieldOfLowered
  placement := fieldOfPlacement runtime .stop
  outerEmpty := rfl
  joinPoints := fieldOfEmitJoinPoints_eq
  context_eq := rfl
  functionInfo := fieldOfRequireFunction_eq
  active := by decide +kernel
  value := fieldOfValue_eq
  functionEmission := fieldOfDefinition_eq
  parametersReady :=
    functionSectionCertificate.functionParametersCNamesReady fieldOfDeclaration_mem
  boxedParametersReady :=
    functionSectionCertificate.boxedEntryParametersReady fieldOfDeclaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique fieldOfDeclaration_mem fieldOfValue_eq
  cNamesReady :=
    functionSectionCertificate.codeCNamesReady fieldOfDeclaration_mem fieldOfValue_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady fieldOfDeclaration_mem fieldOfValue_eq
  jumpTypesReady :=
    functionSectionCertificate.codeJumpTypesReady fieldOfDeclaration_mem fieldOfValue_eq
  selfCallsReady := fieldOfSelfCallsReady
  partialApplicationsReady := ⟨fieldOfPartialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady fieldOfDeclaration_mem
      fieldOfValue_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady fieldOfDeclaration_mem fieldOfValue_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady fieldOfDeclaration_mem fieldOfValue_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty
      ⟨fieldOfPartialApplicationLocalsReady⟩
  globals := fieldOfGlobals
  globalsCovered := fieldOfGlobalsCovered
  ready := fieldOfCodeReady
  origins := .cons fieldOfParameterOrigin .nil
  parameters_eq := fieldOfLowered_parameters
  namesNodup := by
    rw [fieldOfLowered_parameters, fieldOfLowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [fieldOfLowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .pointer _ _
  loweringIdentifiers := fieldOfLoweringIdentifiers
  localNamesInjective :=
    localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel)
  parameterTypes := by
    intro parameter member
    have members : fieldOfDeclaration.params.toList = [fieldOfParameter] := by
      rw [fieldOfParams_eq]
    rw [members, List.mem_singleton] at member
    subst member
    exact fieldOfContext_localType

/-! ## `fieldOf` as a declaration of its module -/

/--
**The body of `fieldOf` is certified.**

For every runtime interface, projection-helper identifiers and primitive set, the body of
`fieldOf` is certified for its generated callee `fieldOfCallee runtime` in the module
`fieldDeclarations` (`CalleeBodyReady`): the call let of `field`, whose argument is a variable
with the parameter type of `field` and whose type is the result type of `field`, then the
`return`. `body_ready` checks this by one kernel evaluation of `BodyModule.validate` and concludes
by `BodyModule.validate_sound`.
-/
theorem fieldOfReady
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : LeanCodegen.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds fieldDeclarations primitives functions
      (fieldOfCallee runtime) fieldOfCode := by
  body_ready {} using
    { targets := [CallTarget.ofLookup `LeanCodegen.EndToEnd.FieldOf.field fieldIdentifier
        fieldLowered.function (by simp [functions]) lookup_field
        (definitionNamesNodup_of programCertificate checked_input)] }

/--
`fieldOf` as a declaration of the module `fieldDeclarations`, for every runtime interface,
projection-helper identifiers and primitive set: `ModuleCallee.ofReady` of its generated callee
`fieldOfCallee runtime` and the certificate `fieldOfReady` of its body.
-/
def fieldOfModuleCallee
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : LeanCodegen.Runtime.Primitives} :
    ModuleCallee checked runtime projectionIds fieldDeclarations primitives functions
      fieldOfDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (fieldOfCallee runtime) checked_input rfl
    (by
      show functions fieldOfDeclaration.name = some fieldOfLowered.function
      rw [fieldOfDeclaration_name]
      simp [functions])
    fieldOfReady

/-! ## The module closed -/

/-- The boxes and unboxes of `Source.Model.prims` with the partial applications at the arities of
`fieldDeclarations` are the concrete box and unbox relations. -/
theorem prims_withPartialApply_boxingRefinement :
    LeanCodegen.Runtime.BoxingRefinement
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls fieldDeclarations)) where
  box _ _ _ _ _ evaluation := evaluation
  unbox _ _ _ _ _ evaluation := evaluation

/-- The primitives `Source.Model.prims` (the concrete box relation, no primitive calls) with the
calls answered by the closed call relation of the module `fieldDeclarations`. -/
def closedPrimitives : LeanCodegen.Runtime.Primitives :=
  Source.Model.prims.closeCalls fieldDeclarations

/-- **The call knot for `field` and `fieldOf`.** For every runtime interface, with the projection
helpers of the generated-main inline header, the calls of `closedPrimitives` refine: each runs
the generated function of its callee, the one of `fieldOf` running the one of `field`
(`callsRefine_closeCalls` and `bodiesRefine_of_moduleCallees` with `fieldModuleCallee` and
`fieldOfModuleCallee`). -/
theorem closedPrimitives_callsRefine {runtime : Concrete.Runtime.Interface} :
    CallsRefine checked runtime Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      fieldDeclarations functions closedPrimitives.call :=
  callsRefine_closeCalls
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (bodiesRefine_of_moduleCallees fun d member => by
      by_cases isField : d = fieldDeclaration
      · subst isField
        exact fieldModuleCallee prims_withPartialApply_boxingRefinement
          (by rw [fieldDeclaration_name]; simp [functions])
      · have isFieldOf : d = fieldOfDeclaration := by
          simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
          exact member.resolve_left isField
        subst isFieldOf
        exact fieldOfModuleCallee)

end

end LeanCodegen.EndToEnd.FieldOf
