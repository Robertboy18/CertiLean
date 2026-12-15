/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.OwnedCall.Field
import CertiLean.EndToEnd.Closing.Object

/-!
# `fieldOfOwned` calls `field` and releases its owned argument

`fieldOfOwnedFunction.declaration`, the internalized declaration of `fieldOfOwned` that the
pipeline run `evaluation` records, has the body `fieldOfOwnedCode`:
`let _x.5 := field p.4; dec[ref] p.4; return _x.5` (`fieldOfOwnedValue_eq`, checked by the
kernel), with the parameter `p.4` owned (`fieldOfOwnedParams_eq`). `fieldOfOwnedPlacement` places
that body in its lowered C function `fieldOfOwnedLowered`.

`fieldDeclarations` is the module `[fieldDeclaration, fieldOfOwnedDeclaration]`, and `functions`
sends `field` and `fieldOfOwned` to their lowered C functions. `fieldOfOwnedCallee` is the
`GeneratedCallee` of `fieldOfOwned` in the checked program `checked`.
-/

namespace CertiLeanTest.Heap.OwnedCall

open Lean
open CertiLean CertiLean.EndToEnd
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-! ## The body of `fieldOfOwned` -/

/-- The internalized declaration of `fieldOfOwned`. -/
abbrev fieldOfOwnedDeclaration : Decl .impure :=
  fieldOfOwnedFunction.declaration

/-- The internalized parameter `p.4 : obj` of `fieldOfOwned`, owned. -/
abbrev fieldOfOwnedParameter : Param .impure where
  fvarId := uniqFVarId 4
  binderName := .num `p 4
  type := obj
  borrow := false

/-- The internalized call `let _x.5 := field p.4` of `fieldOfOwned`. -/
abbrev fieldCallLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := uint32
  value := .fap `CertiLeanTest.Heap.OwnedCall.field #[.fvar (uniqFVarId 4)]

/-- The impure LCNF body of `fieldOfOwned`: the call of `field`, the release of `p.4`, and the
return of the call's result. -/
abbrev fieldOfOwnedCode : Code .impure :=
  .let fieldCallLet (.dec (uniqFVarId 4) 1 false false none (.return fieldCallLet.fvarId))

theorem fieldOfOwnedValue_eq : fieldOfOwnedDeclaration.value = .code fieldOfOwnedCode := by
  kernel_rfl

theorem fieldOfOwnedParams_eq : fieldOfOwnedDeclaration.params = #[fieldOfOwnedParameter] := by
  kernel_rfl

certilean_certificate declaration_mem (name := fieldOfOwnedDeclaration_mem)
    (declaration := fieldOfOwnedDeclaration) (function := fieldOfOwnedFunction)

/-- The emitter context inside `fieldOfOwned`. -/
abbrev fieldOfOwnedContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) fieldOfOwnedDeclaration

/-- The C names and modes the emitter resolves for `fieldOfOwned`. -/
def fieldOfOwnedInformation : Direct.FunctionInfo :=
  okValue (Direct.requireFunction (resolved.context runtime) fieldOfOwnedDeclaration.name)
    (by decide +kernel)

theorem fieldOfOwnedRequireFunction_eq :
    Direct.requireFunction (resolved.context runtime) fieldOfOwnedDeclaration.name =
      .ok fieldOfOwnedInformation :=
  eq_okValue _ _

theorem fieldOfOwnedDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) fieldOfOwnedDeclaration =
      .ok (some fieldOfOwnedFunction.definition) := by
  kernel_rfl

certilean_certificate lowered_eq (name := fieldOfOwnedLowered_eq) (function := fieldOfOwnedFunction)
    (lowered := fieldOfOwnedLowered)

/-! ## The emitted placement -/

/-- The lowering of `fieldOfOwned`'s parameter list from the string table it is lowered with. -/
def fieldOfOwnedParameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((fieldOfOwnedFunction.definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := fieldOfOwnedFunction.stringTable })
    (by decide +kernel)

/-- The lowering state at `_start` of `fieldOfOwned`. -/
abbrev fieldOfOwnedStartState : ToClight.State :=
  fieldOfOwnedParameterLowering.2

/-- The Surface-C body the emitter produces for `fieldOfOwned`. -/
def fieldOfOwnedSurfaceBody : Surface.Statement :=
  okValue (Direct.emitCode fieldOfOwnedContext fieldOfOwnedCode) (by decide +kernel)

/-- The checked Clight lowering of `fieldOfOwned`'s body at `_start`. -/
def fieldOfOwnedBodyLowering : List Clight.Statement × ToClight.State :=
  okValue
    ((ToClight.lowerStatements clightContext [fieldOfOwnedSurfaceBody]).run fieldOfOwnedStartState)
    (by decide +kernel)

/-- The emitted placement of `fieldOfOwned`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
def fieldOfOwnedPlacement
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement fieldOfOwnedContext fieldOfOwnedCode clightContext
      fieldOfOwnedLowered continuation where
  definition := fieldOfOwnedFunction.definition
  stringTable := fieldOfOwnedFunction.stringTable
  parameters := fieldOfOwnedParameterLowering.1
  parameterState := fieldOfOwnedStartState
  bodyInitialLoweringState := fieldOfOwnedStartState
  bodyFinalLoweringState := fieldOfOwnedBodyLowering.2
  surfaceOuterBefore := []
  body := fieldOfOwnedSurfaceBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := fieldOfOwnedBodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := fieldOfOwnedLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-! ## Facts about the lowered function and the emitter context -/

/-- The parameter of `fieldOfOwned`'s C function: `lean_object *v_p_4_`. -/
theorem fieldOfOwnedLowered_parameters :
    fieldOfOwnedLowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_p_4_", objectType)] := by
  kernel_rfl

/-- The local of `fieldOfOwned`'s C function: the word `field` returns. -/
theorem fieldOfOwnedLowered_variables :
    fieldOfOwnedLowered.function.variables =
      [(LP64ClightContext.sourceIdentifier "v___x_5_", .int .i32 .unsigned Clight.noAttr)] := by
  kernel_rfl

certilean_certificate emitJoinPoints_eq (name := fieldOfOwnedEmitJoinPoints_eq)
    (context := fieldOfOwnedContext) (code := fieldOfOwnedCode)

certilean_certificate localType (name := fieldOfOwnedContext_localType)
    (context := fieldOfOwnedContext) (fvar := uniqFVarId 4) (type := obj)

/-! ## The module -/

/-- The name of the internalized declaration of `field`. -/
theorem fieldDeclaration_name : fieldDeclaration.name = `CertiLeanTest.Heap.OwnedCall.field := by
  kernel_rfl

/-- The name of the internalized declaration of `fieldOfOwned`. -/
theorem fieldOfOwnedDeclaration_name :
    fieldOfOwnedDeclaration.name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned := by
  kernel_rfl

/-- The declarations of the module: `field` and `fieldOfOwned`, which calls `field`. -/
abbrev fieldDeclarations : List (Decl .impure) :=
  [fieldDeclaration, fieldOfOwnedDeclaration]

/-- The Clight functions of the module's declarations: the lowered functions of `field` and
`fieldOfOwned`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = `CertiLeanTest.Heap.OwnedCall.field then some fieldLowered.function
  else if name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned then some fieldOfOwnedLowered.function
  else none

/-! ## The compiler readiness of `fieldOfOwned` -/

/-- The C local of the parameter of `fieldOfOwned`: `lean_object *v_p_4_`. -/
def fieldOfOwnedParameterBinding : ToClight.LocalBinding where
  sourceName := "v_p_4_"
  identifier := LP64ClightContext.sourceIdentifier "v_p_4_"
  type := objectType
  kind := .variable

theorem fieldOfOwnedStartState_locals :
    fieldOfOwnedStartState.locals = [fieldOfOwnedParameterBinding] := by
  kernel_rfl

/-- `fieldOfOwned` calls `field`, of arity one, and matches on no constructor. -/
def fieldOfOwnedGlobals : GlobalInfo where
  functionArity name := if name = `CertiLeanTest.Heap.OwnedCall.field then some 1 else none
  constructorTags _ := []

certilean_certificate globalsCovered (name := fieldOfOwnedGlobalsCovered)
    (context := fieldOfOwnedContext) (globals := fieldOfOwnedGlobals)
    (information := fieldInformation)

theorem fieldOfOwnedParameterLookup :
    ToClight.findLocal? fieldOfOwnedParameterBinding.sourceName fieldOfOwnedStartState.locals =
      some fieldOfOwnedParameterBinding := by
  rw [fieldOfOwnedStartState_locals]
  simp [ToClight.findLocal?, fieldOfOwnedParameterBinding]

theorem fieldOfOwnedParameterTypeTranslation :
    ToClight.ofType LP64ClightContext.context (.pointer .leanObject) =
      .ok fieldOfOwnedParameterBinding.type := by
  kernel_rfl

/-- The checked binding of `fieldOfOwned`'s parameter at `_start`. -/
def fieldOfOwnedParameterOrigin :
    LocalBindingOrigin fieldOfOwnedContext LP64ClightContext.context fieldOfOwnedStartState
      (uniqFVarId 4) where
  sourceName := fieldOfOwnedParameterBinding.sourceName
  sourceSurfaceType := .pointer .leanObject
  binding := fieldOfOwnedParameterBinding
  localEmission := by kernel_rfl
  bindingLookup := fieldOfOwnedParameterLookup
  typeTranslation := fieldOfOwnedParameterTypeTranslation
  variableKind := rfl

/-- The compiler readiness of `fieldOfOwned`'s body: the call of `field` on the parameter, the
release of the parameter, and the return of the result. -/
theorem fieldOfOwnedCodeReady :
    CodeReady fieldOfOwnedGlobals RuntimeLimits.lean64
      (Scope.empty.addParams fieldOfOwnedDeclaration.params.toList) fieldOfOwnedCode := by
  have members : fieldOfOwnedDeclaration.params.toList = [fieldOfOwnedParameter] := by
    rw [fieldOfOwnedParams_eq]
  rw [members]
  exact
    .letDecl
      ⟨rfl, by
        simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
          Scope.addVariable, Scope.empty]⟩
      (by
        simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
          Scope.empty])
      (.decrement (Or.inr (Or.inl rfl)) rfl (.return (Or.inl rfl)))

/-- The lowering identifiers of `fieldOfOwned`'s locals at `_start` are their source identifiers. -/
theorem fieldOfOwnedLoweringIdentifiers :
    fieldOfOwnedStartState.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [fieldOfOwnedStartState_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

/-- `fieldOfOwned`'s body calls `field`, not `fieldOfOwned`. -/
theorem fieldOfOwnedSelfCallsReady :
    Readiness.CodeSelfCallsReady fieldOfOwnedContext.currentFunction
      fieldOfOwnedContext.currentParameters.toList fieldOfOwnedCode :=
  .letDecl (fun same => absurd same (by decide +kernel)) (.decrement .return)

/-- `fieldOfOwned`'s body creates no partial application. -/
def fieldOfOwnedPartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) fieldOfOwnedContext LP64ClightContext.context
      fieldOfOwnedCode :=
  .letDecl () (.decrement .return)

/-- `fieldOfOwned`'s body creates no partial application in its generated function. -/
def fieldOfOwnedPartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady fieldOfOwnedContext
      LP64ClightContext.context fieldOfOwnedLowered.function fieldOfOwnedCode :=
  .letDecl () (.decrement .return)

/-! ## The callee -/

/-- `fieldOfOwned` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
def fieldOfOwnedCallee (runtime : Concrete.Runtime.Interface) :
    GeneratedCallee checked runtime where
  baseContext := resolved.context OwnedCall.runtime
  directContext := fieldOfOwnedContext
  declaration := fieldOfOwnedDeclaration
  code := fieldOfOwnedCode
  info := fieldOfOwnedInformation
  lowered := fieldOfOwnedLowered
  placement := fieldOfOwnedPlacement runtime .stop
  outerEmpty := rfl
  joinPoints := fieldOfOwnedEmitJoinPoints_eq
  context_eq := rfl
  functionInfo := fieldOfOwnedRequireFunction_eq
  active := by decide +kernel
  value := fieldOfOwnedValue_eq
  functionEmission := fieldOfOwnedDefinition_eq
  parametersReady :=
    functionSectionCertificate.functionParametersCNamesReady fieldOfOwnedDeclaration_mem
  boxedParametersReady :=
    functionSectionCertificate.boxedEntryParametersReady fieldOfOwnedDeclaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique fieldOfOwnedDeclaration_mem
      fieldOfOwnedValue_eq
  cNamesReady :=
    functionSectionCertificate.codeCNamesReady fieldOfOwnedDeclaration_mem fieldOfOwnedValue_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady fieldOfOwnedDeclaration_mem
      fieldOfOwnedValue_eq
  jumpTypesReady :=
    functionSectionCertificate.codeJumpTypesReady fieldOfOwnedDeclaration_mem fieldOfOwnedValue_eq
  selfCallsReady := fieldOfOwnedSelfCallsReady
  partialApplicationsReady := ⟨fieldOfOwnedPartialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady fieldOfOwnedDeclaration_mem
      fieldOfOwnedValue_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady fieldOfOwnedDeclaration_mem
      fieldOfOwnedValue_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady fieldOfOwnedDeclaration_mem fieldOfOwnedValue_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty
      ⟨fieldOfOwnedPartialApplicationLocalsReady⟩
  globals := fieldOfOwnedGlobals
  globalsCovered := fieldOfOwnedGlobalsCovered
  ready := fieldOfOwnedCodeReady
  origins := .cons fieldOfOwnedParameterOrigin .nil
  parameters_eq := fieldOfOwnedLowered_parameters
  namesNodup := by
    rw [fieldOfOwnedLowered_parameters, fieldOfOwnedLowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [fieldOfOwnedLowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .pointer _ _
  loweringIdentifiers := fieldOfOwnedLoweringIdentifiers
  localNamesInjective :=
    localNamesInjective_forDeclaration
      (by decide +kernel)
  parametersNodup := by decide +kernel
  parameterTypes := by
    intro parameter member
    have members : fieldOfOwnedDeclaration.params.toList = [fieldOfOwnedParameter] := by
      rw [fieldOfOwnedParams_eq]
    rw [members, List.mem_singleton] at member
    subst member
    exact fieldOfOwnedContext_localType

/-- The boxes and unboxes of `Source.Model.prims` with the partial applications at the arities of
`fieldDeclarations` are the concrete box and unbox relations. -/
theorem prims_withPartialApply_boxingRefinement :
    CertiLean.Runtime.BoxingRefinement
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls fieldDeclarations)) where
  box _ _ _ _ _ evaluation := evaluation
  unbox _ _ _ _ _ evaluation := evaluation

end

end CertiLeanTest.Heap.OwnedCall
