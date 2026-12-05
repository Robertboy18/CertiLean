/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ParameterEntry
import LeanCodegen.EndToEnd.Target
import LeanCodegen.EndToEnd.WrapOf.Certificate
import LeanCodegen.Simulation.Concrete.Body.Callee
import LeanCodegen.Tactic.Body.Profile
import LeanCodegen.Tactic.CodeReady

/-!
# `wrap` as a framed callee

`wrapFunction.declaration`, the internalized declaration of `wrap` that the pipeline run
`evaluation` records, has the body `wrapCode`:
`let _x.2 := box x.1; let _x.3 := Option.some _x.2; return _x.3` (`wrapValue_eq`, checked by the
kernel). `wrapPlacement` places that body in its lowered C function `wrapLowered`, and
`wrapFunctionNames` is the emitted-name certificate of that function, both computed by the
kernel from the recorded module.

`wrapCallee` is the `GeneratedCallee` of `wrap` in the checked program `checked`: that placement,
the readiness facts of the function-section certificate, and the compiler facts of the body
(`wrapCodeReady`, `wrapSelfCallsReady`, the parameter origin of `x.1`), each computed by the
kernel. In the emitter context of each declaration of the module, the C locals of the module have
pairwise different names: `localNamesInjective_of_nodup` (EndToEnd/ParameterEntry.lean) proves it
from a kernel check of the local table where `wrapCallee` and `wrapOfRootInvariant` need it.

`wrapReady` certifies the body (`CalleeBodyReady`), for every runtime that includes the
specialized-boxing and constructor layers: a `box`, then a constructor with a field, then a
`return`.
`wrapContext_localType`: the emitter context types the parameter `x.1` as `UInt32`, which is the
field `parameterTypes` of `wrapCallee`.

On the source side, with boxes evaluated by the concrete box relation of `Source.Model.prims`,
the body on the `UInt32` scalar `.scalar (.uint32 w)` has a run that ends in `wrapOutcome state w`
(`wrapBody_run`).

`wrapModuleCallee` is `wrap` as a declaration of the module `[wrapDeclaration]`: its generated
callee with that certificate (`ModuleCallee.ofReady`), so that `bodiesRefine_of_moduleCallees`
refines the body of `wrap`.
-/

namespace LeanCodegen.EndToEnd.WrapOf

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

/-! ## The body of `wrap` -/

/-- The internalized declaration of `wrap`. -/
abbrev wrapDeclaration : Decl .impure :=
  wrapFunction.declaration

/-- The internalized `let` of `box x.1`. -/
abbrev boxLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 2
  type := tobj
  value := .box uint32 (uniqFVarId 1)

/-- The impure LCNF body of `wrap`. -/
abbrev wrapCode : Code .impure :=
  .let boxLet (.let someLet (.return (uniqFVarId 3)))

/-- The value of `wrapDeclaration` is the impure code `wrapCode`. -/
theorem wrapValue_eq : wrapDeclaration.value = .code wrapCode := by
  kernel_rfl

/-- The emitter context inside `wrap`. -/
abbrev wrapContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) wrapDeclaration

/-- The C names and modes the emitter resolves for `wrap`. -/
def wrapInformation : Direct.FunctionInfo :=
  okValue (Direct.requireFunction (resolved.context runtime) wrapDeclaration.name)
    (by decide +kernel)

/-- `Direct.requireFunction` resolves the name of `wrapDeclaration` in the emitter context `resolved.context runtime` to
`wrapInformation`. -/
theorem wrapRequireFunction_eq :
    Direct.requireFunction (resolved.context runtime) wrapDeclaration.name =
      .ok wrapInformation :=
  eq_okValue _ _

/-- `Direct.emitFunctionDefinition` emits `wrapFunction.definition` for `wrapDeclaration` in the emitter context
`resolved.context runtime`. -/
theorem wrapDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) wrapDeclaration =
      .ok (some wrapFunction.definition) := by
  kernel_rfl

/-- `ToClight.lowerFunction` lowers `wrapFunction.definition` with its string table to `wrapLowered`. -/
theorem wrapLowered_eq :
    ToClight.lowerFunction clightContext wrapFunction.definition wrapFunction.stringTable =
      .ok wrapLowered :=
  (valid.stages.definitions_emitted wrapFunction (by
    unfold wrapFunction
    exact List.getElem_mem _)).2.2

/-! ## The emitted placement -/

/-- The lowering of `wrap`'s parameter list from the string table it is lowered with. -/
def wrapParameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((wrapFunction.definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := wrapFunction.stringTable })
    (by decide +kernel)

/-- The lowering state at `_start` of `wrap`. -/
abbrev wrapStartState : ToClight.State :=
  wrapParameterLowering.2

/-- The Surface-C body the emitter produces for `wrap`. -/
def wrapSurfaceBody : Surface.Statement :=
  okValue (Direct.emitCode wrapContext wrapCode) (by decide +kernel)

/-- The checked Clight lowering of `wrap`'s body at `_start`. -/
def wrapBodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [wrapSurfaceBody]).run wrapStartState)
    (by decide +kernel)

/-- The emitted placement of `wrap`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
def wrapPlacement
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement wrapContext wrapCode clightContext wrapLowered
      continuation where
  definition := wrapFunction.definition
  stringTable := wrapFunction.stringTable
  parameters := wrapParameterLowering.1
  parameterState := wrapStartState
  bodyInitialLoweringState := wrapStartState
  bodyFinalLoweringState := wrapBodyLowering.2
  surfaceOuterBefore := []
  body := wrapSurfaceBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := wrapBodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := wrapLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-- The emitted function of `wrap`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
def wrapFunctionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      wrapContext wrapLowered.function where
  code := wrapCode
  lowered := wrapLowered
  continuation := continuation
  placement := wrapPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context WrapOf.runtime
  declaration := wrapDeclaration
  info := wrapInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := wrapRequireFunction_eq
  active := by decide +kernel
  value_eq := wrapValue_eq
  emission := wrapDefinition_eq

/-! ## The C locals of the module -/

/-- The function section of `output`, its emission, and its lowering. -/
def functionSectionCertificate :
    Pipeline.FunctionSectionCertificate resolved runtime clightContext output :=
  translationUnit.envelope.functionSection

/-- `wrapDeclaration` is one of the internalized declarations of `resolved`. -/
theorem wrapDeclaration_mem :
    wrapDeclaration ∈ resolved.internalized.declarations.toList :=
  (valid.stages.definitions_emitted wrapFunction (by
    unfold wrapFunction
    exact List.getElem_mem _)).1

/-! ## The generated function of `wrap` -/

/-- `Direct.emitJoinPoints` emits no join points for `wrapCode` in `wrapContext`. -/
theorem wrapEmitJoinPoints_eq : Direct.emitJoinPoints wrapContext wrapCode = .ok [] := by
  kernel_rfl

-- The Clight type `uint32_t`.
export LeanCodegen.EmitC.ScalarClight (uint32Type)

/-- The parameter of `wrap`'s C function: `uint32_t v_x_1_`. -/
theorem wrapLowered_parameters :
    wrapLowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_x_1_", uint32Type)] := by
  kernel_rfl

/-- The locals of `wrap`'s C function: the boxed parameter and the `Option.some` object. -/
theorem wrapLowered_variables :
    wrapLowered.function.variables =
      [(LP64ClightContext.sourceIdentifier "v___x_2_", objectType),
        (LP64ClightContext.sourceIdentifier "v___x_3_", objectType)] := by
  kernel_rfl

/-- The internalized parameter `x.1 : UInt32` of `wrap`. -/
abbrev wrapParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `x 1
  type := uint32
  borrow := false

/-- The parameters of `wrapDeclaration` are exactly `wrapParameter`. -/
theorem wrapParams_eq : wrapDeclaration.params = #[wrapParameter] := by
  kernel_rfl

/-- The locals of `wrapStartState` are exactly `uint32ParameterBinding`. -/
theorem wrapStartState_locals : wrapStartState.locals = [uint32ParameterBinding] := by
  kernel_rfl

/-! ## The compiler readiness of `wrap` -/

/-- The compiler readiness of `wrap`'s body: the boxed parameter is in scope and fresh, and
`Option.some` fits the runtime limits. -/
theorem wrapCodeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams wrapDeclaration.params.toList) wrapCode := by
  rw [wrapParams_eq]
  two_lets_code_ready [someInfo]

/-- `wrap`'s body contains no self call. -/
theorem wrapSelfCallsReady :
    Readiness.CodeSelfCallsReady wrapContext.currentFunction
      wrapContext.currentParameters.toList wrapCode :=
  .letDecl trivial (.letDecl trivial .return)

/-- `wrap`'s body creates no partial application. -/
def wrapPartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) wrapContext LP64ClightContext.context wrapCode :=
  .letDecl () (.letDecl () .return)

/-- `wrap`'s body creates no partial application in its generated function. -/
def wrapPartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady wrapContext
      LP64ClightContext.context wrapLowered.function wrapCode :=
  .letDecl () (.letDecl () .return)

/-- The lowering identifiers of `wrap`'s locals at `_start` are their source identifiers. -/
theorem wrapLoweringIdentifiers :
    wrapStartState.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [wrapStartState_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

/-- `ToClight.findLocal?` finds `uint32ParameterBinding` under the name `v_x_1_` among the locals of `wrapStartState`.
-/
theorem wrapParameterLookup :
    ToClight.findLocal? "v_x_1_" wrapStartState.locals =
      some uint32ParameterBinding := by
  rw [wrapStartState_locals]
  simp [ToClight.findLocal?, uint32ParameterBinding]

/-- The checked binding of `wrap`'s parameter at `_start`. -/
def wrapParameterOrigin :
    LocalBindingOrigin wrapContext LP64ClightContext.context wrapStartState
      (uniqFVarId 1) where
  sourceName := "v_x_1_"
  sourceSurfaceType := .uint32
  binding := uint32ParameterBinding
  localEmission := by kernel_rfl
  bindingLookup := wrapParameterLookup
  typeTranslation := uint32ParameterBinding_typeTranslation
  variableKind := rfl

/-! ## The callee -/

/-- The emitter context of `wrap` types its parameter `x.1` as `UInt32`. -/
theorem wrapContext_localType :
    wrapContext.localType (uniqFVarId 1) = some uint32 := by
  kernel_rfl

/-- `wrap` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
def wrapCallee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context WrapOf.runtime
  directContext := wrapContext
  declaration := wrapDeclaration
  code := wrapCode
  info := wrapInformation
  lowered := wrapLowered
  placement := wrapPlacement runtime .stop
  outerEmpty := rfl
  joinPoints := wrapEmitJoinPoints_eq
  context_eq := rfl
  functionInfo := wrapRequireFunction_eq
  active := by decide +kernel
  value := wrapValue_eq
  functionEmission := wrapDefinition_eq
  parametersReady :=
    functionSectionCertificate.functionParametersCNamesReady wrapDeclaration_mem
  boxedParametersReady :=
    functionSectionCertificate.boxedEntryParametersReady wrapDeclaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique wrapDeclaration_mem wrapValue_eq
  cNamesReady := functionSectionCertificate.codeCNamesReady wrapDeclaration_mem wrapValue_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady wrapDeclaration_mem wrapValue_eq
  jumpTypesReady :=
    functionSectionCertificate.codeJumpTypesReady wrapDeclaration_mem wrapValue_eq
  selfCallsReady := wrapSelfCallsReady
  partialApplicationsReady := ⟨wrapPartialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady wrapDeclaration_mem wrapValue_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady wrapDeclaration_mem wrapValue_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady wrapDeclaration_mem wrapValue_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty
      ⟨wrapPartialApplicationLocalsReady⟩
  globals := GlobalInfo.empty
  globalsCovered := Readiness.ContextCoversGlobals.empty wrapContext
  ready := wrapCodeReady
  origins := .cons wrapParameterOrigin .nil
  parameters_eq := wrapLowered_parameters
  namesNodup := by
    rw [wrapLowered_parameters, wrapLowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [wrapLowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .int _ _ _
  loweringIdentifiers := wrapLoweringIdentifiers
  localNamesInjective :=
    localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel)
  parameterTypes := by
    intro parameter member
    have members : wrapDeclaration.params.toList = [wrapParameter] := by
      rw [wrapParams_eq]
    rw [members, List.mem_singleton] at member
    subst member
    exact wrapContext_localType

/-! ## The framed simulation of the body -/

/--
**The body of `wrap` is certified.**

For every runtime interface that includes the specialized-boxing and constructor layers, module `P`,
primitive set whose box steps are concrete box steps and whose byte order is little-endian, and map
`functions`, the body of `wrap` is certified for its generated callee `wrapCallee runtime`
(`CalleeBodyReady`, stated as `BoxConstructorReady`): the `box` of the `UInt32` parameter, with the
header certificates of the boxing helpers of the LP64 header, then the constructor `Option.some`
with one field, with the header certificate of `lean_ctor_set`, then the `return`. `body_ready`
checks this by one kernel evaluation of `BodyModule.validate` and concludes by
`BodyModule.validate_sound` (`box_constructor_ready`).
-/
theorem wrapReady : BoxConstructorReady programCertificate checked wrapCallee wrapCode := by
  box_constructor_ready

/-! ## The source runs of the body -/

/-- The result and final state of a run of `wrap`'s body on the word `w`, from the caller state
`state` with the parameter bound: the box `lean_box(w)` is the tagged scalar of `w`, and
`Option.some` allocates a constructor object with that field. -/
def wrapOutcome (state : LeanCodegen.Runtime.State) (w : UInt32) :
    LeanCodegen.Runtime.Value × LeanCodegen.Runtime.State :=
  let boxed :=
    (state.write (uniqFVarId 1) (.scalar (.uint32 w))).write (uniqFVarId 2) (.tagged w.toNat)
  let allocated := boxed.allocateConstructor someInfo [.tagged w.toNat]
  (allocated.2, allocated.1.write (uniqFVarId 3) allocated.2)

/-- With boxes evaluated by the concrete box relation of `Source.Model.prims`, `wrap`'s
internalized body on the word `w` returns the outcome `wrapOutcome state w`. -/
theorem wrapBody_run
    {R : Source.CallRel (LeanCodegen.Runtime.model Source.Model.prims)}
    (state : LeanCodegen.Runtime.State) (w : UInt32) :
    Exec (Source.withCall (LeanCodegen.Runtime.model Source.Model.prims) R) .empty
      (state.write (uniqFVarId 1) (.scalar (.uint32 w))) wrapCode
      (.returned (wrapOutcome state w).1 (wrapOutcome state w).2) := by
  refine .letStep (state' := state.write (uniqFVarId 1) (.scalar (.uint32 w)))
    (value := LeanCodegen.Runtime.Value.tagged w.toNat)
    (.box (value := LeanCodegen.Runtime.Value.scalar (.uint32 w))
      (by simp [Source.withCall, LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
        LeanCodegen.Runtime.State.read])
      (by exact LeanCodegen.Runtime.BoxEvaluation.uint32)) ?_
  refine .letStep
    (state' :=
      (((state.write (uniqFVarId 1) (.scalar (.uint32 w))).write (uniqFVarId 2)
        (.tagged w.toNat)).allocateConstructor someInfo [.tagged w.toNat]).1)
    (value :=
      (((state.write (uniqFVarId 1) (.scalar (.uint32 w))).write (uniqFVarId 2)
        (.tagged w.toNat)).allocateConstructor someInfo [.tagged w.toNat]).2)
    (.constructor
      (values := [LeanCodegen.Runtime.Value.tagged w.toNat])
      (.cons (.fvar ?_) .nil) (by exact rfl)) ?_
  · simp [Source.withCall, LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
      LeanCodegen.Runtime.State.read]
  · exact
      .return
        (by
          simp [Source.withCall, LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
            LeanCodegen.Runtime.State.read, wrapOutcome])

/-! ## `wrap` as a declaration of its module -/

/--
`wrap` as a declaration of the module `[wrapDeclaration]`, for every runtime interface that
includes the specialized-boxing and constructor layers, primitive set whose box steps are concrete
box steps and whose byte order is little-endian, and map `functions` that sends `wrap` to
`wrapLowered.function`: `ModuleCallee.ofReady` of its generated callee `wrapCallee runtime` and
the certificate `wrapReady` of its body.
-/
def wrapModuleCallee
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function}
    (mapped : functions wrapDeclaration.name = some wrapLowered.function) :
    ModuleCallee checked runtime projectionIds [wrapDeclaration] primitives functions
      wrapDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (wrapCallee runtime) checked_input rfl mapped
    (wrapReady boxing constructor boxingRefinement littleEndian)

end

end LeanCodegen.EndToEnd.WrapOf
