/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.ToneOf.Tone
import CertiLean.EndToEnd.ParameterEntry
import CertiLean.Simulation.Concrete.Body.Callee
import CertiLean.EndToEnd.Body.Search
import CertiLean.EndToEnd.Closing.CalleeParameters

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

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-! ## The runtime header -/

/-- `header` is the runtime header built for `clightContext`; its literal boundary
(`Clight1.LiteralRuntimeHeader.certificate_of_build` at `header_eq`) is an example in
`CertiLeanTest.EndToEnd.HeaderClaims`. -/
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
certilean_certificate directContext (name := toneContext) (declaration := internalToneDeclaration)

/-- The impure LCNF body of `tone`: a `cases` on its `UInt8` parameter. -/
abbrev toneCode : Code .impure :=
  .cases internalCaseInfo

certilean_certificate value_eq (name := toneValue_eq) (declaration := internalToneDeclaration)
    (code := toneCode)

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

/-- The lowering of `tone`'s parameter list from an empty string table. -/
certilean_certificate parameterLowering (name := toneParameterLowering) (definition := toneDefinition)

/-- The lowering state at `_start` of `tone`: the parameter is the only local. -/
certilean_certificate startState (name := toneStartState) (lowering := toneParameterLowering)

/-- The Surface-C body the emitter produces for `tone`. -/
certilean_certificate body (name := toneSurfaceBody) (context := toneContext) (code := toneCode)

/-- The checked Clight lowering of `tone`'s body at `_start`. -/
certilean_certificate bodyLowering (name := toneBodyLowering) (body := toneSurfaceBody)
    (state := toneStartState)

/-- The emitted placement of `tone`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := tonePlacement) (model := clightModel checked)
    (definition := toneDefinition) (body := toneSurfaceBody) (code := toneCode)
    (context := toneContext) (lowered := toneLowered) (lowering := toneParameterLowering)
    (state := toneStartState) (statements := toneBodyLowering) (lowered_eq := toneLowered_eq)

theorem toneEmitJoinPoints_eq : Direct.emitJoinPoints toneContext toneCode = .ok [] := by
  kernel_rfl

certilean_certificate localType (name := toneContext_localType) (context := toneContext)
    (fvar := internalToneParameter.fvarId) (type := uint8)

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
    caseTags, GlobalInfo.tagsAt, explicitConstructors, AltConstructor, explicitTags, defaultCount, AltTag,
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

/-- The lowering identifiers of `tone`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := toneLoweringIdentifiers)
    (state := toneStartState)

/-! ## The callee -/

/-- `tone` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
certilean_certificate callee (name := toneCallee) (code := toneCode)
    (context := toneContext) (declaration := internalToneDeclaration)
    (information := toneInformation) (lowered := toneLowered)
    (placement := tonePlacement runtime) (state := toneStartState)
    (joinPoints := toneEmitJoinPoints_eq) (requireFunction_eq := toneRequireFunction_eq)
    (value_eq := toneValue_eq) (definition_eq := toneDefinition_eq)
    (functionSection := functionSectionCertificate) (declaration_mem := toneDeclaration_mem)
    (selfCallsReady := toneSelfCallsReady) (globals := toneGlobals)
    (globalsCovered := toneGlobalsCovered) (ready := toneCodeReady)
    (loweringIdentifiers := toneLoweringIdentifiers)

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
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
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
noncomputable def toneModuleCallee
    (runtime : Concrete.Runtime.Interface)
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functions : Name → Option Clight.Function}
    (mapped : functions ``tone = some toneLowered.function) :
    ModuleCallee checked runtime projectionIds [internalToneDeclaration] primitives functions
      internalToneDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (toneCallee runtime) checked_input rfl mapped
    (toneReady literalRefinement projectionIds) (fun _ _ => by decide +kernel)

end CertiLean.EndToEnd.ToneOf
