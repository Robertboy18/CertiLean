/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ParameterEntry
import LeanCodegen.EndToEnd.CallChain.Certificate
import LeanCodegen.Tactic.Body.Profile
import LeanCodegen.Tactic.CodeReady
import LeanCodegen.EndToEnd.Target

/-!
# `leaf` as a framed callee

`leafFunction.declaration`, the internalized declaration of `leaf` that the pipeline run
`evaluation` records, has the body `leafCode`:
`let _x.2 := box x.1; let _x.3 := Option.some _x.2; return _x.3` (`leafValue_eq`, checked by the
kernel). `leafPlacement` places that body in its lowered C function `leafLowered`, and
`leafFunctionNames` is the emitted-name certificate of that function, both computed by the
kernel from the recorded module.

In the emitter context of each declaration of the module, the C locals of the module (the
parameters and `let`-bound locals of `leaf`, `mid` and `top`) have pairwise different names:
`localNamesInjective_of_nodup` (EndToEnd/ParameterEntry.lean) proves it from a kernel check of the
local table where `leafCallee` and `midCallee` need it.

`leafCallee` is the `GeneratedCallee` of `leaf` in the checked program `checked`: that
placement, the readiness facts of the function-section certificate, and the compiler facts of the
body (`leafCodeReady`, `leafSelfCallsReady`, the parameter origin of `x.1`), each computed by the
kernel; the field `parameterTypes` is `leafContext_localType`, the emitter context types `x.1`
as `UInt8`.

`leafReady` certifies the body (`CalleeBodyReady`), for every runtime that includes the
specialized-boxing and constructor layers: a `box`, then a constructor with a field, then a
`return`.

`lake exe certify` proves `leaf`, `mid` and `top` at claim level (3) in `GeneratedRuntime base
program EndToEnd.dispatcherIds` for every `base` with `GeneratedRuntime.ExcludesOn base` (`mid`
and `top` on the module route, `Tactic.Codegen.moduleGeneratedTotal?`, `leaf` on the callee
route, `Tactic.Codegen.calleeGeneratedTotal?`); this module stays as the fixture of the tests of the body validator and of `lower_refines` on a module
with calls (`tests/LeanCodegenTest/Body/Module.lean`, `ShapedCall.lean`, `Validate.lean`,
`Setters.lean`, `RefCount.lean`).
-/

namespace LeanCodegen.EndToEnd.CallChain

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

/-! ## The body of `leaf` -/

/-- The internalized declaration of `leaf`. -/
abbrev leafDeclaration : Decl .impure :=
  leafFunction.declaration

/-- The internalized `let` of `box x.1`. -/
abbrev boxLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 2
  type := tobj
  value := .box uint8 (uniqFVarId 1)

/-- The impure LCNF body of `leaf`. -/
abbrev leafCode : Code .impure :=
  .let boxLet (.let someLet (.return (uniqFVarId 3)))

/-- The value of `leafDeclaration` is the impure code `leafCode`. -/
theorem leafValue_eq : leafDeclaration.value = .code leafCode := by
  kernel_rfl

/-- The emitter context inside `leaf`. -/
abbrev leafContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) leafDeclaration

/-- The C names and modes the emitter resolves for `leaf`. -/
def leafInformation : Direct.FunctionInfo :=
  okValue (Direct.requireFunction (resolved.context runtime) leafDeclaration.name)
    (by decide +kernel)

/-- `Direct.requireFunction` resolves the name of `leafDeclaration` in the emitter context `resolved.context runtime` to
`leafInformation`. -/
theorem leafRequireFunction_eq :
    Direct.requireFunction (resolved.context runtime) leafDeclaration.name =
      .ok leafInformation :=
  eq_okValue _ _

/-- `Direct.emitFunctionDefinition` emits `leafFunction.definition` for `leafDeclaration` in the emitter context
`resolved.context runtime`. -/
theorem leafDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) leafDeclaration =
      .ok (some leafFunction.definition) := by
  kernel_rfl

/-- `ToClight.lowerFunction` lowers `leafFunction.definition` with its string table to `leafLowered`. -/
codegen_certificate lowered_eq (name := leafLowered_eq) (function := leafFunction)
    (lowered := leafLowered)

/-! ## The emitted placement -/

/-- The lowering of `leaf`'s parameter list from the string table it is lowered with. -/
def leafParameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((leafFunction.definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := leafFunction.stringTable })
    (by decide +kernel)

/-- The lowering state at `_start` of `leaf`. -/
abbrev leafStartState : ToClight.State :=
  leafParameterLowering.2

/-- The Surface-C body the emitter produces for `leaf`. -/
def leafSurfaceBody : Surface.Statement :=
  okValue (Direct.emitCode leafContext leafCode) (by decide +kernel)

/-- The checked Clight lowering of `leaf`'s body at `_start`. -/
def leafBodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [leafSurfaceBody]).run leafStartState)
    (by decide +kernel)

/-- The emitted placement of `leaf`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
def leafPlacement
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement leafContext leafCode clightContext leafLowered
      continuation where
  definition := leafFunction.definition
  stringTable := leafFunction.stringTable
  parameters := leafParameterLowering.1
  parameterState := leafStartState
  bodyInitialLoweringState := leafStartState
  bodyFinalLoweringState := leafBodyLowering.2
  surfaceOuterBefore := []
  body := leafSurfaceBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := leafBodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := leafLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-- The emitted function of `leaf`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
def leafFunctionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      leafContext leafLowered.function where
  code := leafCode
  lowered := leafLowered
  continuation := continuation
  placement := leafPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context CallChain.runtime
  declaration := leafDeclaration
  info := leafInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := leafRequireFunction_eq
  active := by decide +kernel
  value_eq := leafValue_eq
  emission := leafDefinition_eq

/-! ## The C locals of the module -/

/-- The function section of `output`, its emission, and its lowering. -/
def functionSectionCertificate :
    Pipeline.FunctionSectionCertificate resolved runtime clightContext output :=
  translationUnit.envelope.functionSection

/-- `leafDeclaration` is one of the internalized declarations of `resolved`. -/
codegen_certificate declaration_mem (name := leafDeclaration_mem)
    (declaration := leafDeclaration) (function := leafFunction)

/-! ## The generated function of `leaf` -/

/-- `Direct.emitJoinPoints` emits no join points for `leafCode` in `leafContext`. -/
codegen_certificate emitJoinPoints_eq (name := leafEmitJoinPoints_eq)
    (context := leafContext) (code := leafCode)

/-- The parameter of `leaf`'s C function: `uint8_t v_x_1_`. -/
theorem leafLowered_parameters :
    leafLowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_x_1_", ScalarClight.uint8Type)] := by
  kernel_rfl

/-- The locals of `leaf`'s C function: the boxed parameter and the `Option.some` object. -/
theorem leafLowered_variables :
    leafLowered.function.variables =
      [(LP64ClightContext.sourceIdentifier "v___x_2_", objectType),
        (LP64ClightContext.sourceIdentifier "v___x_3_", objectType)] := by
  kernel_rfl

/-- The internalized parameter `x.1 : UInt8` of `leaf`. -/
abbrev leafParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `x 1
  type := uint8
  borrow := false

/-- The parameters of `leafDeclaration` are exactly `leafParameter`. -/
theorem leafParams_eq : leafDeclaration.params = #[leafParameter] := by
  kernel_rfl

/-- The checked lowering binding of `leaf`'s parameter. -/
def leafParameterBinding : ToClight.LocalBinding where
  sourceName := "v_x_1_"
  identifier := LP64ClightContext.sourceIdentifier "v_x_1_"
  type := ScalarClight.uint8Type
  kind := .variable

/-- The locals of `leafStartState` are exactly `leafParameterBinding`. -/
theorem leafStartState_locals : leafStartState.locals = [leafParameterBinding] := by
  kernel_rfl

/-! ## The compiler readiness of `leaf` -/

/-- The compiler readiness of `leaf`'s body: the boxed parameter is in scope and fresh, and
`Option.some` fits the runtime limits. -/
theorem leafCodeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams leafDeclaration.params.toList) leafCode := by
  rw [leafParams_eq]
  two_lets_code_ready [someInfo]

/-- `leaf`'s body contains no self call. -/
theorem leafSelfCallsReady :
    Readiness.CodeSelfCallsReady leafContext.currentFunction
      leafContext.currentParameters.toList leafCode :=
  .letDecl trivial (.letDecl trivial .return)

/-- `leaf`'s body creates no partial application. -/
def leafPartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) leafContext LP64ClightContext.context leafCode :=
  .letDecl () (.letDecl () .return)

/-- `leaf`'s body creates no partial application in its generated function. -/
def leafPartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady leafContext
      LP64ClightContext.context leafLowered.function leafCode :=
  .letDecl () (.letDecl () .return)

/-- The lowering identifiers of `leaf`'s locals at `_start` are their source identifiers. -/
theorem leafLoweringIdentifiers :
    leafStartState.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [leafStartState_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

/-- `ToClight.findLocal?` finds `leafParameterBinding` under the name `v_x_1_` among the locals of `leafStartState`. -/
theorem leafParameterLookup :
    ToClight.findLocal? "v_x_1_" leafStartState.locals =
      some leafParameterBinding := by
  rw [leafStartState_locals]
  simp [ToClight.findLocal?, leafParameterBinding]

/-- `ToClight.ofType` translates the Surface-C type `uint8` in `LP64ClightContext.context` to the type of
`leafParameterBinding`. -/
theorem leafParameterTypeTranslation :
    ToClight.ofType LP64ClightContext.context .uint8 = .ok leafParameterBinding.type := by
  kernel_rfl

/-- The checked binding of `leaf`'s parameter at `_start`. -/
def leafParameterOrigin :
    LocalBindingOrigin leafContext LP64ClightContext.context leafStartState
      (uniqFVarId 1) where
  sourceName := "v_x_1_"
  sourceSurfaceType := .uint8
  binding := leafParameterBinding
  localEmission := by kernel_rfl
  bindingLookup := leafParameterLookup
  typeTranslation := leafParameterTypeTranslation
  variableKind := rfl

/-! ## The callee -/

/-- The emitter context of `leaf` types its parameter `x.1` as `UInt8`. -/
codegen_certificate localType (name := leafContext_localType)
    (context := leafContext) (fvar := uniqFVarId 1) (type := uint8)

/-- `leaf` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
def leafCallee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context CallChain.runtime
  directContext := leafContext
  declaration := leafDeclaration
  code := leafCode
  info := leafInformation
  lowered := leafLowered
  placement := leafPlacement runtime .stop
  outerEmpty := rfl
  joinPoints := leafEmitJoinPoints_eq
  context_eq := rfl
  functionInfo := leafRequireFunction_eq
  active := by decide +kernel
  value := leafValue_eq
  functionEmission := leafDefinition_eq
  parametersReady :=
    functionSectionCertificate.functionParametersCNamesReady leafDeclaration_mem
  boxedParametersReady :=
    functionSectionCertificate.boxedEntryParametersReady leafDeclaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique leafDeclaration_mem leafValue_eq
  cNamesReady := functionSectionCertificate.codeCNamesReady leafDeclaration_mem leafValue_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady leafDeclaration_mem leafValue_eq
  jumpTypesReady :=
    functionSectionCertificate.codeJumpTypesReady leafDeclaration_mem leafValue_eq
  selfCallsReady := leafSelfCallsReady
  partialApplicationsReady := ⟨leafPartialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady leafDeclaration_mem leafValue_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady leafDeclaration_mem leafValue_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady leafDeclaration_mem leafValue_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty
      ⟨leafPartialApplicationLocalsReady⟩
  globals := GlobalInfo.empty
  globalsCovered := Readiness.ContextCoversGlobals.empty leafContext
  ready := leafCodeReady
  origins := .cons leafParameterOrigin .nil
  parameters_eq := leafLowered_parameters
  namesNodup := by
    rw [leafLowered_parameters, leafLowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [leafLowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .int _ _ _
  loweringIdentifiers := leafLoweringIdentifiers
  localNamesInjective :=
    localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel)
  parameterTypes := by
    intro parameter member
    have members : leafDeclaration.params.toList = [leafParameter] := by
      rw [leafParams_eq]
    rw [members, List.mem_singleton] at member
    subst member
    exact leafContext_localType

/-! ## The certificate of the body -/

/--
**The body of `leaf` is certified.**

For every runtime interface that includes the specialized-boxing and constructor layers, module `P`,
primitive set whose box steps are concrete box steps and whose byte order is little-endian, and map
`functions`, the body of `leaf` is certified for its generated callee `leafCallee runtime`
(`CalleeBodyReady`, stated as `BoxConstructorReady`): the `box` of the `UInt8` parameter, with the
header certificates of the boxing helpers of the LP64 header, then the constructor `Option.some`
with one field, with the header certificate of `lean_ctor_set`, then the `return`. `body_ready`
checks this by one kernel evaluation of `BodyModule.validate` and concludes by
`BodyModule.validate_sound` (`box_constructor_ready`).
-/
theorem leafReady : BoxConstructorReady programCertificate checked leafCallee leafCode := by
  box_constructor_ready

end

end LeanCodegen.EndToEnd.CallChain
