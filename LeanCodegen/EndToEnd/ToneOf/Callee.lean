/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ToneOf.Tone
import LeanCodegen.EndToEnd.ParameterEntry
import LeanCodegen.Simulation.Concrete.Body.Callee
import LeanCodegen.Tactic.Body.Search

/-!
# `tone` as a generated callee

`toneCallee` is the `GeneratedCallee` of `tone` in the checked program `checked`: the emitted
placement of its body `cases c | red => … | green => … | blue => …` in its lowered C function
`toneLowered`, the readiness facts of the function-section certificate, and the compiler facts of
the body, each computed by the kernel. `toneReady` certifies the body (`CalleeBodyReady`): a
`switch` on the `uint8_t` parameter whose alternatives each assign a `UInt32` literal to a local
and return it.

`toneModuleCallee` is `tone` as a `ModuleCallee` of the module `[internalToneDeclaration]`
(`ModuleCallee.ofReady` of `toneCallee` and `toneReady`), from which the module theorem
`bodiesRefine_of_moduleCallees` gives the body simulations of the module.

In the emitter context of each declaration of the module, the C locals of the module have
pairwise different names: `localNamesInjective_of_nodup` (EndToEnd/ParameterEntry.lean) proves it
from a kernel check of the local table where `toneCallee` and `ToneOf.rootInvariant` need it.
-/

namespace LeanCodegen.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-! ## The runtime header -/

/-- `header` is the runtime header built for `clightContext`; its literal boundary
(`Clight1.LiteralRuntimeHeader.certificate_of_build` at `header_eq`) is an example in
`LeanCodegenTest.EndToEnd.HeaderForms`. -/
theorem header_eq : Clight1.RuntimeHeader.build clightContext [] = .ok header :=
  eq_okValue _ _

/-! ## The C locals of the module -/

theorem context_local_toneParameter :
    (resolved.context runtime).local internalToneParameter.fvarId =
      .ok (.local "v_c_1_" .uint8) := by
  kernel_rfl

theorem context_local_toneOfParameter :
    (resolved.context runtime).local internalToneOfParameter.fvarId =
      .ok (.local "v_c_5_" .uint8) := by
  kernel_rfl

/-! ## The generated function of `tone` -/

/-- The emitter context inside `tone`. -/
abbrev toneContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) internalToneDeclaration

/-- The impure LCNF body of `tone`: a `cases` on its `UInt8` parameter. -/
abbrev toneCode : Code .impure :=
  .cases internalCaseInfo

theorem toneValue_eq : internalToneDeclaration.value = .code toneCode := rfl

theorem toneDeclaration_mem :
    internalToneDeclaration ∈ resolved.internalized.declarations.toList := by
  simp [resolved]

theorem toneDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) internalToneDeclaration =
      .ok (some toneDefinition) := by
  rw [eq_okValue
    (Direct.emitFunctionDefinition (resolved.context runtime)
      internalToneDeclaration) (by decide +kernel)]
  simp [toneDefinition]

theorem toneLowered_eq :
    ToClight.lowerFunction clightContext toneDefinition {} = .ok toneLowered :=
  eq_okValue _ _

theorem toneRequireFunction_eq :
    Direct.requireFunction (resolved.context runtime) internalToneDeclaration.name =
      .ok toneInformation := by
  kernel_rfl

/-- The C name of `tone`'s parameter. -/
def toneParameterName : String := "v_c_1_"

/-- The checked lowering binding of `tone`'s parameter. -/
def toneParameterBinding : ToClight.LocalBinding where
  sourceName := toneParameterName
  identifier := LP64ClightContext.sourceIdentifier toneParameterName
  type := uint8Type
  kind := .variable

/-- The lowering of `tone`'s parameter list from an empty string table. -/
def toneParameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((toneDefinition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := {} })
    (by decide +kernel)

/-- The lowering state at `_start` of `tone`: the parameter is the only local. -/
abbrev toneStartState : ToClight.State := toneParameterLowering.2

theorem toneStartState_locals : toneStartState.locals = [toneParameterBinding] := by
  kernel_rfl

/-- The Surface-C body the emitter produces for `tone`. -/
def toneSurfaceBody : Surface.Statement :=
  okValue (Direct.emitCode toneContext toneCode) (by decide +kernel)

/-- The checked Clight lowering of `tone`'s body at `_start`. -/
def toneBodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [toneSurfaceBody]).run toneStartState)
    (by decide +kernel)

/-- The emitted placement of `tone`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
def tonePlacement
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement toneContext toneCode clightContext toneLowered
      continuation where
  definition := toneDefinition
  stringTable := {}
  parameters := toneParameterLowering.1
  parameterState := toneStartState
  bodyInitialLoweringState := toneStartState
  bodyFinalLoweringState := toneBodyLowering.2
  surfaceOuterBefore := []
  body := toneSurfaceBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := toneBodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := toneLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

theorem toneEmitJoinPoints_eq : Direct.emitJoinPoints toneContext toneCode = .ok [] := by
  kernel_rfl

theorem toneContext_localType :
    toneContext.localType internalToneParameter.fvarId = some uint8 := by
  kernel_rfl

theorem toneContext_local :
    toneContext.local internalToneParameter.fvarId =
      .ok (.local toneParameterName .uint8) :=
  context_local_toneParameter

/-! ## The compiler readiness of `tone` -/

/--
`tone` calls no function; the constructors `red`, `green` and `blue` of `Color` have the tags
`0`, `1` and `2`.
-/
def toneGlobals : GlobalInfo where
  functionArity _ := none
  constructorTags name :=
    if name = ``Color.red ∨ name = ``Color.green ∨ name = ``Color.blue then
      [0, 1, 2]
    else []

theorem toneGlobalsCovered : Readiness.ContextCoversGlobals toneContext toneGlobals where
  function _ _ found := by simp [toneGlobals] at found

/-- The `cases` of `tone` has one alternative for each constructor of `Color`. -/
theorem toneCasesReady : CasesReady toneGlobals internalCaseInfo := by
  simp [internalCaseInfo, CasesReady, Cases.alts, TagsUnique, TagsLegal, Tags,
    caseTags, explicitConstructors, AltConstructor, explicitTags, defaultCount, AltTag,
    toneGlobals, internalAlternatives, constructor, Every]

/-- The compiler readiness of `tone`'s body: a `cases` on the parameter whose alternatives each
bind a fresh `UInt32` literal and return it. -/
theorem toneCodeReady :
    CodeReady toneGlobals RuntimeLimits.lean64
      (Scope.empty.addParams [internalToneParameter]) toneCode := by
  refine .cases (Or.inl rfl) toneCasesReady ?_
  intro alternative member
  change alternative ∈ internalAlternatives at member
  simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;>
    exact
      .constructor
        (by simp [CtorReady, constructor, RuntimeLimits.lean64])
        (.letDecl rfl
          (by
            simp [Scope.Fresh, Scope.addParams, Scope.addParam,
              Scope.addVariable, Scope.empty, EndToEnd.redLet, EndToEnd.greenLet,
              EndToEnd.blueLet, internalToneParameter])
          (.return (Or.inl rfl)))

/-- `tone`'s body contains no self call. -/
theorem toneSelfCallsReady :
    Readiness.CodeSelfCallsReady toneContext.currentFunction
      toneContext.currentParameters.toList toneCode := by
  refine .cases ?_
  intro alternative member
  change alternative ∈ internalAlternatives at member
  simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;>
    exact .constructor (.letDecl trivial .return)

/-- `tone`'s body creates no partial application. -/
def tonePartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) toneContext LP64ClightContext.context toneCode :=
  .cases
    (.cons (.constructor (.letDecl () .return))
      (.cons (.constructor (.letDecl () .return))
        (.cons (.constructor (.letDecl () .return)) .nil)))

/-- `tone`'s body creates no partial application in its generated function. -/
def tonePartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady toneContext
      LP64ClightContext.context toneLowered.function toneCode :=
  .cases
    (.cons (.constructor (.letDecl () .return))
      (.cons (.constructor (.letDecl () .return))
        (.cons (.constructor (.letDecl () .return)) .nil)))

/-- The lowering identifiers of `tone`'s locals at `_start` are their source identifiers. -/
theorem toneLoweringIdentifiers :
    toneStartState.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [toneStartState_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

theorem toneParameterLookup :
    ToClight.findLocal? toneParameterName toneStartState.locals =
      some toneParameterBinding := by
  rw [toneStartState_locals]
  simp [ToClight.findLocal?, toneParameterBinding]

theorem toneParameterTypeTranslation :
    ToClight.ofType LP64ClightContext.context .uint8 = .ok toneParameterBinding.type := by
  kernel_rfl

/-- The checked binding of `tone`'s parameter at `_start`. -/
def toneParameterOrigin :
    LocalBindingOrigin toneContext LP64ClightContext.context toneStartState
      internalToneParameter.fvarId where
  sourceName := toneParameterName
  sourceSurfaceType := .uint8
  binding := toneParameterBinding
  localEmission := toneContext_local
  bindingLookup := toneParameterLookup
  typeTranslation := toneParameterTypeTranslation
  variableKind := rfl

/-! ## The callee -/

/-- `tone` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
def toneCallee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context ToneOf.runtime
  directContext := toneContext
  declaration := internalToneDeclaration
  code := toneCode
  info := toneInformation
  lowered := toneLowered
  placement := tonePlacement runtime .stop
  outerEmpty := rfl
  joinPoints := toneEmitJoinPoints_eq
  context_eq := rfl
  functionInfo := toneRequireFunction_eq
  active := by decide
  value := toneValue_eq
  functionEmission := toneDefinition_eq
  parametersReady :=
    functionSectionCertificate.functionParametersCNamesReady toneDeclaration_mem
  boxedParametersReady :=
    functionSectionCertificate.boxedEntryParametersReady toneDeclaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique toneDeclaration_mem toneValue_eq
  cNamesReady := functionSectionCertificate.codeCNamesReady toneDeclaration_mem toneValue_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady toneDeclaration_mem toneValue_eq
  jumpTypesReady :=
    functionSectionCertificate.codeJumpTypesReady toneDeclaration_mem toneValue_eq
  selfCallsReady := toneSelfCallsReady
  partialApplicationsReady := ⟨tonePartialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady toneDeclaration_mem toneValue_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady toneDeclaration_mem toneValue_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady toneDeclaration_mem toneValue_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty
      ⟨tonePartialApplicationLocalsReady⟩
  globals := toneGlobals
  globalsCovered := toneGlobalsCovered
  ready := toneCodeReady
  origins := .cons toneParameterOrigin .nil
  parameters_eq := toneLowered_parameters
  namesNodup := by
    rw [toneLowered_parameters, toneLowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [toneLowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .int _ _ _
  loweringIdentifiers := toneLoweringIdentifiers
  localNamesInjective :=
    localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel)
  parameterTypes := by
    intro parameter member
    have members : internalToneDeclaration.params.toList = [internalToneParameter] := rfl
    rw [members, List.mem_singleton] at member
    subst member
    exact toneContext_localType

/--
**The body of `tone` is certified.**

For every runtime interface, primitive set whose literal steps are steps of the concrete literal
relation, projection-helper identifiers, module `P` and map `functions`, the body of `tone` is
certified for its generated callee `toneCallee runtime` (`CalleeBodyReady`): a `cases` on the
`uint8_t` parameter that the emitter lowers to a `switch`, whose three alternatives each bind an
unboxed `UInt32` literal and return it. `body_ready` checks this by one kernel evaluation of
`BodyModule.validate` and concludes by `BodyModule.validate_sound`.
-/
theorem toneReady
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (toneCallee runtime) toneCode := by
  body_ready { literal := some ⟨literalRefinement⟩ }

/--
`tone` as a `ModuleCallee` of the module `[internalToneDeclaration]`, for every runtime interface,
primitive set whose literal steps are steps of the concrete literal relation, projection-helper
identifiers and map `functions` that sends `tone` to `toneLowered.function`: `ModuleCallee.ofReady`
of the generated callee `toneCallee` and the certificate `toneReady` of its body, which makes no
call.
-/
def toneModuleCallee
    (runtime : Concrete.Runtime.Interface)
    {primitives : LeanCodegen.Runtime.Primitives}
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functions : Name → Option Clight.Function}
    (mapped : functions ``tone = some toneLowered.function) :
    ModuleCallee checked runtime projectionIds [internalToneDeclaration] primitives functions
      internalToneDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (toneCallee runtime) checked_input rfl mapped
    (toneReady literalRefinement projectionIds)

end LeanCodegen.EndToEnd.ToneOf
