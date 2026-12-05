/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ParameterEntry
import LeanCodegen.EndToEnd.FieldOf.Certificate
import LeanCodegen.Simulation.Concrete.Body.Callee
import LeanCodegen.Tactic.Body.Search
import LeanCodegen.Tactic.CodeReady

/-!
# `field` as a framed callee

`fieldFunction.declaration`, the internalized declaration of `field` that the pipeline run
`evaluation` records, has the body `fieldCode`:
`let fst.2 := oproj[0] p.1; let _x.3 := unbox fst.2; return _x.3` (`fieldValue_eq`, checked by
the kernel). `fieldPlacement` places that body in its lowered C function `fieldLowered`, and
`fieldFunctionNames` is the emitted-name certificate of that function, both computed by the
kernel from the recorded module.

In the emitter context of each declaration of the module, the C locals of the module (the
parameters and `let`-bound locals of `field` and `fieldOf`) have pairwise different names:
`localNamesInjective_of_nodup` (EndToEnd/ParameterEntry.lean) proves it from a kernel check of the
local table where `fieldCallee` and `fieldOfCallee` need it.

`fieldCallee` is the `GeneratedCallee` of `field` in the checked program `checked`: that
placement, the readiness facts of the function-section certificate, and the compiler facts of the
body (`fieldCodeReady`, `fieldSelfCallsReady`, the parameter origin of `p.1`), each computed by
the kernel; the field `parameterTypes` is `fieldContext_localType`, the emitter context types
`p.1` as `obj`.

`fieldReady` certifies the body (`CalleeBodyReady`), for every runtime interface, with the
projection helpers of the generated-main inline header and every primitive set whose unboxes are
concrete unboxes: the object projection `oproj[0]` (`lean_ctor_get`, run from `emittedProgram`),
then the `UInt32` unbox (`lean_unbox_uint32`), then a `return`.

`fieldModuleCallee` is `field` as a declaration of every module that
contains it: its generated callee with that certificate (`ModuleCallee.ofReady`), so that
`bodiesRefine_of_moduleCallees` refines the body of `field`.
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

/-! ## The body of `field` -/

/-- The internalized declaration of `field`. -/
abbrev fieldDeclaration : Decl .impure :=
  fieldFunction.declaration

/-- The internalized `let` of `oproj[0] p.1`. -/
abbrev projectionLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `fst 2
  type := tobj
  value := .oproj 0 (uniqFVarId 1)

/-- The internalized `let` of `unbox fst.2`. -/
abbrev unboxLet : LetDecl .impure where
  fvarId := uniqFVarId 3
  binderName := .num `_x 3
  type := uint32
  value := .unbox (uniqFVarId 2)

/-- The impure LCNF body of `field`. -/
abbrev fieldCode : Code .impure :=
  .let projectionLet (.let unboxLet (.return (uniqFVarId 3)))

theorem fieldValue_eq : fieldDeclaration.value = .code fieldCode := by
  kernel_rfl

/-- The emitter context inside `field`. -/
abbrev fieldContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) fieldDeclaration

/-- The C names and modes the emitter resolves for `field`. -/
def fieldInformation : Direct.FunctionInfo :=
  okValue (Direct.requireFunction (resolved.context runtime) fieldDeclaration.name)
    (by decide +kernel)

theorem fieldRequireFunction_eq :
    Direct.requireFunction (resolved.context runtime) fieldDeclaration.name =
      .ok fieldInformation :=
  eq_okValue _ _

theorem fieldDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) fieldDeclaration =
      .ok (some fieldFunction.definition) := by
  kernel_rfl

codegen_certificate lowered_eq (name := fieldLowered_eq) (function := fieldFunction)
    (lowered := fieldLowered)

/-! ## The emitted placement -/

/-- The lowering of `field`'s parameter list from the string table it is lowered with. -/
def fieldParameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((fieldFunction.definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := fieldFunction.stringTable })
    (by decide +kernel)

/-- The lowering state at `_start` of `field`. -/
abbrev fieldStartState : ToClight.State :=
  fieldParameterLowering.2

/-- The Surface-C body the emitter produces for `field`. -/
def fieldSurfaceBody : Surface.Statement :=
  okValue (Direct.emitCode fieldContext fieldCode) (by decide +kernel)

/-- The checked Clight lowering of `field`'s body at `_start`. -/
def fieldBodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [fieldSurfaceBody]).run fieldStartState)
    (by decide +kernel)

/-- The emitted placement of `field`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
def fieldPlacement
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement fieldContext fieldCode clightContext fieldLowered
      continuation where
  definition := fieldFunction.definition
  stringTable := fieldFunction.stringTable
  parameters := fieldParameterLowering.1
  parameterState := fieldStartState
  bodyInitialLoweringState := fieldStartState
  bodyFinalLoweringState := fieldBodyLowering.2
  surfaceOuterBefore := []
  body := fieldSurfaceBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := fieldBodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := fieldLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-- The emitted function of `field`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
def fieldFunctionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      fieldContext fieldLowered.function where
  code := fieldCode
  lowered := fieldLowered
  continuation := continuation
  placement := fieldPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context FieldOf.runtime
  declaration := fieldDeclaration
  info := fieldInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := fieldRequireFunction_eq
  active := by decide +kernel
  value_eq := fieldValue_eq
  emission := fieldDefinition_eq

/-! ## The C locals of the module -/

/-- The function section of `output`, its emission, and its lowering. -/
def functionSectionCertificate :
    Pipeline.FunctionSectionCertificate resolved runtime clightContext output :=
  translationUnit.envelope.functionSection

codegen_certificate declaration_mem (name := fieldDeclaration_mem)
    (declaration := fieldDeclaration) (function := fieldFunction)

/-! ## The generated function of `field` -/

codegen_certificate emitJoinPoints_eq (name := fieldEmitJoinPoints_eq)
    (context := fieldContext) (code := fieldCode)

/-- The parameter of `field`'s C function: `lean_object *v_p_1_`. -/
theorem fieldLowered_parameters :
    fieldLowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_p_1_", objectType)] := by
  kernel_rfl

/-- The locals of `field`'s C function: the projected field and the unboxed word. -/
theorem fieldLowered_variables :
    fieldLowered.function.variables =
      [(LP64ClightContext.sourceIdentifier "v_fst_2_", objectType),
        (LP64ClightContext.sourceIdentifier "v___x_3_", .int .i32 .unsigned Clight.noAttr)] := by
  kernel_rfl

/-- The internalized parameter `p.1 : obj` of `field`, borrowed. -/
abbrev fieldParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `p 1
  type := obj
  borrow := true

theorem fieldParams_eq : fieldDeclaration.params = #[fieldParameter] := by
  kernel_rfl

/-- The checked lowering binding of `field`'s parameter. -/
def fieldParameterBinding : ToClight.LocalBinding where
  sourceName := "v_p_1_"
  identifier := LP64ClightContext.sourceIdentifier "v_p_1_"
  type := objectType
  kind := .variable

theorem fieldStartState_locals : fieldStartState.locals = [fieldParameterBinding] := by
  kernel_rfl

/-! ## The compiler readiness of `field` -/

/-- The compiler readiness of `field`'s body: the projected object and the unboxed field are in
scope and fresh, and `UInt32` is a boxing scalar type. -/
theorem fieldCodeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams fieldDeclaration.params.toList) fieldCode := by
  rw [fieldParams_eq]
  two_lets_code_ready []

/-- `field`'s body contains no self call. -/
theorem fieldSelfCallsReady :
    Readiness.CodeSelfCallsReady fieldContext.currentFunction
      fieldContext.currentParameters.toList fieldCode :=
  .letDecl trivial (.letDecl trivial .return)

/-- `field`'s body creates no partial application. -/
def fieldPartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) fieldContext LP64ClightContext.context fieldCode :=
  .letDecl () (.letDecl () .return)

/-- `field`'s body creates no partial application in its generated function. -/
def fieldPartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady fieldContext
      LP64ClightContext.context fieldLowered.function fieldCode :=
  .letDecl () (.letDecl () .return)

/-- The lowering identifiers of `field`'s locals at `_start` are their source identifiers. -/
theorem fieldLoweringIdentifiers :
    fieldStartState.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [fieldStartState_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

theorem fieldParameterLookup :
    ToClight.findLocal? "v_p_1_" fieldStartState.locals =
      some fieldParameterBinding := by
  rw [fieldStartState_locals]
  simp [ToClight.findLocal?, fieldParameterBinding]

theorem fieldParameterTypeTranslation :
    ToClight.ofType LP64ClightContext.context (.pointer .leanObject) =
      .ok fieldParameterBinding.type := by
  kernel_rfl

/-- The checked binding of `field`'s parameter at `_start`. -/
def fieldParameterOrigin :
    LocalBindingOrigin fieldContext LP64ClightContext.context fieldStartState
      (uniqFVarId 1) where
  sourceName := "v_p_1_"
  sourceSurfaceType := .pointer .leanObject
  binding := fieldParameterBinding
  localEmission := by kernel_rfl
  bindingLookup := fieldParameterLookup
  typeTranslation := fieldParameterTypeTranslation
  variableKind := rfl

/-! ## The callee -/

/-- The emitter context of `field` types its parameter `p.1` as `obj`. -/
codegen_certificate localType (name := fieldContext_localType)
    (context := fieldContext) (fvar := uniqFVarId 1) (type := obj)

/-- `field` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
def fieldCallee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context FieldOf.runtime
  directContext := fieldContext
  declaration := fieldDeclaration
  code := fieldCode
  info := fieldInformation
  lowered := fieldLowered
  placement := fieldPlacement runtime .stop
  outerEmpty := rfl
  joinPoints := fieldEmitJoinPoints_eq
  context_eq := rfl
  functionInfo := fieldRequireFunction_eq
  active := by decide +kernel
  value := fieldValue_eq
  functionEmission := fieldDefinition_eq
  parametersReady :=
    functionSectionCertificate.functionParametersCNamesReady fieldDeclaration_mem
  boxedParametersReady :=
    functionSectionCertificate.boxedEntryParametersReady fieldDeclaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique fieldDeclaration_mem fieldValue_eq
  cNamesReady := functionSectionCertificate.codeCNamesReady fieldDeclaration_mem fieldValue_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady fieldDeclaration_mem fieldValue_eq
  jumpTypesReady :=
    functionSectionCertificate.codeJumpTypesReady fieldDeclaration_mem fieldValue_eq
  selfCallsReady := fieldSelfCallsReady
  partialApplicationsReady := ⟨fieldPartialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady fieldDeclaration_mem
      fieldValue_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady fieldDeclaration_mem fieldValue_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady fieldDeclaration_mem fieldValue_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty
      ⟨fieldPartialApplicationLocalsReady⟩
  globals := GlobalInfo.empty
  globalsCovered := Readiness.ContextCoversGlobals.empty fieldContext
  ready := fieldCodeReady
  origins := .cons fieldParameterOrigin .nil
  parameters_eq := fieldLowered_parameters
  namesNodup := by
    rw [fieldLowered_parameters, fieldLowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [fieldLowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .pointer _ _
  loweringIdentifiers := fieldLoweringIdentifiers
  localNamesInjective :=
    localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel)
  parameterTypes := by
    intro parameter member
    have members : fieldDeclaration.params.toList = [fieldParameter] := by
      rw [fieldParams_eq]
    rw [members, List.mem_singleton] at member
    subst member
    exact fieldContext_localType

/-! ## The certificate of the body -/

/--
**The body of `field` is certified.**

For every runtime interface, module `P`, primitive set whose unbox steps are concrete unbox steps,
and map `functions`, the body of `field` is certified for its generated callee
`fieldCallee runtime` with the projection helpers of the generated-main inline header
(`CalleeBodyReady`): the object projection `oproj[0]` of the parameter, run by the
`lean_ctor_get` that `checked` keeps (`emittedProgram`) over the generated-main composites
(`checked_composites`), then the `UInt32` unbox of the field, run by `lean_unbox_uint32`, then the
`return`. `body_ready` checks this by one kernel evaluation of `BodyModule.validate` and concludes
by `BodyModule.validate_sound`.
-/
theorem fieldReady
    {runtime : Concrete.Runtime.Interface}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions
      (fieldCallee runtime) fieldCode := by
  body_ready
    { projectionHeader := some ⟨rfl⟩, emittedProgram := some ⟨emittedProgram⟩,
      composites := some ⟨checked_composites⟩, boxing := some ⟨boxingRefinement⟩ }

/-! ## The source runs of the body -/

/-! ## `field` as a declaration of its module -/

/--
`field` as a declaration of every module `P`, for every runtime interface, primitive set whose
unbox steps are concrete unbox steps, and map `functions` that sends `field` to
`fieldLowered.function`, with the projection helpers of the generated-main inline header:
`ModuleCallee.ofReady` of its generated callee `fieldCallee runtime` and the certificate
`fieldReady` of its body, which calls nothing.
-/
def fieldModuleCallee
    {runtime : Concrete.Runtime.Interface}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    {functions : Name → Option Clight.Function}
    (mapped : functions fieldDeclaration.name = some fieldLowered.function) :
    ModuleCallee checked runtime Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      P primitives functions fieldDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (fieldCallee runtime) checked_input rfl mapped
    (fieldReady boxingRefinement)

end

end LeanCodegen.EndToEnd.FieldOf
