/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all Lean.Compiler.LCNF.Types
import all CertiLeanExamples.WrapOf.Certificate
public import CertiLean.EndToEnd.ParameterEntry
public import CertiLean.EndToEnd.Target
public import CertiLeanExamples.WrapOf.Certificate
public import CertiLean.Simulation.Concrete.Body.Callee
public import CertiLean.EndToEnd.Body.Profile
public import CertiLean.Tactic.CodeReady
public import CertiLean.EndToEnd.Closing.CalleeParameters

/-!
# `wrap` as a framed callee

`wrapFunction.declaration`, the internalized declaration of `wrap` that the pipeline run
`evaluation` records, has the body `boxSomeCode boxLet`:
`let _x.2 := box x.1; let _x.3 := Option.some _x.2; return _x.3` (`wrapValue_eq`, checked by the
kernel). `wrapPlacement`, computed by the kernel from the recorded module, places that body in its
lowered C function `wrapLowered`.

`wrapCallee` is the `GeneratedCallee` of `wrap` in the checked program `checked`: that placement,
the readiness facts of the function-section certificate, and the compiler facts of the body
(`wrapCodeReady`, `wrapSelfCallsReady`), each computed by the kernel, and the parameter origin
and parameter facts of `x.1` from one kernel evaluation of `Closing.calleeParametersCheck`. In the
emitter context of each declaration of the module, the C locals of the module have
pairwise different names: `localNamesInjective_of_nodup` (EndToEnd/ParameterEntry.lean) proves it
from a kernel check of the local table where `wrapCallee` and `wrapOfRootInvariant` need it.

`wrapReady` certifies the body (`CalleeBodyReady`), for every runtime that includes the
specialized-boxing and constructor layers: a `box`, then a constructor with a field, then a
`return`.

On the source side, with boxes evaluated by the concrete box relation of `Source.Model.prims`,
the body on the `UInt32` scalar `.scalar (.uint32 w)` has a run that ends in `wrapOutcome state w`
(`wrapBody_run`).

`wrapModuleCallee` is `wrap` as a declaration of the module `[wrapDeclaration]`: its generated
callee with that certificate (`ModuleCallee.ofReady`), so that `bodiesRefine_of_moduleCallees`
refines the body of `wrap`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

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

certilean_certificate value_eq (name := wrapValue_eq) (declaration := wrapDeclaration)
    (code := boxSomeCode boxLet)

/-- The emitter context inside `wrap`. -/
certilean_certificate directContext (name := wrapContext) (declaration := wrapDeclaration)

/-- The C names and modes the emitter resolves for `wrap`. -/
certilean_certificate information (name := wrapInformation) (declaration := wrapDeclaration)

/-- `Direct.requireFunction` resolves the name of `wrapDeclaration` in the emitter context `resolved.context runtime` to
`wrapInformation`. -/
certilean_certificate requireFunction_eq (name := wrapRequireFunction_eq)
    (declaration := wrapDeclaration) (information := wrapInformation)

/-- `Direct.emitFunctionDefinition` emits `wrapFunction.definition` for `wrapDeclaration` in the emitter context
`resolved.context runtime`. -/
certilean_certificate definition_eq (name := wrapDefinition_eq) (declaration := wrapDeclaration)
    (definition := wrapFunction.definition)

/-- `ToClight.lowerFunction` lowers `wrapFunction.definition` with its string table to `wrapLowered`. -/
certilean_certificate lowered_eq (name := wrapLowered_eq) (function := wrapFunction)
    (lowered := wrapLowered)

/-! ## The emitted placement -/

/-- The lowering of `wrap`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (name := wrapParameterLowering)
    (definition := wrapFunction.definition) (stringTable := wrapFunction.stringTable)

/-- The lowering state at `_start` of `wrap`. -/
certilean_certificate startState (name := wrapStartState) (lowering := wrapParameterLowering)

/-- The Surface-C body the emitter produces for `wrap`. -/
certilean_certificate body (name := wrapSurfaceBody) (context := wrapContext)
    (code := boxSomeCode boxLet)

/-- The checked Clight lowering of `wrap`'s body at `_start`. -/
certilean_certificate bodyLowering (name := wrapBodyLowering) (body := wrapSurfaceBody)
    (state := wrapStartState)

/-- The emitted placement of `wrap`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := wrapPlacement) (model := clightModel checked)
    (definition := wrapFunction.definition) (stringTable := wrapFunction.stringTable)
    (body := wrapSurfaceBody) (code := boxSomeCode boxLet) (context := wrapContext)
    (lowered := wrapLowered) (lowering := wrapParameterLowering) (state := wrapStartState)
    (statements := wrapBodyLowering) (lowered_eq := wrapLowered_eq)

/-! ## The C locals of the module -/

certilean_certificate functionSectionCertificate

/-- `wrapDeclaration` is one of the internalized declarations of `resolved`. -/
certilean_certificate declaration_mem (name := wrapDeclaration_mem) (declaration := wrapDeclaration)
    (function := wrapFunction)

/-! ## The generated function of `wrap` -/

/-- `Direct.emitJoinPoints` emits no join points for `boxSomeCode boxLet` in `wrapContext`. -/
certilean_certificate emitJoinPoints_eq (name := wrapEmitJoinPoints_eq) (context := wrapContext)
    (code := boxSomeCode boxLet)

-- The Clight type `uint32_t`.
export CertiLean.EmitC.ScalarClight (uint32Type)

/-- The parameter of `wrap`'s C function: `uint32_t v_x_1_`. -/
certilean_certificate lowered_parameters (name := wrapLowered_parameters) (lowered := wrapLowered)
    (parameters := [(LP64ClightContext.sourceIdentifier "v_x_1_", uint32Type)])

/-- The internalized parameter `x.1 : UInt32` of `wrap`. -/
abbrev wrapParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `x 1
  type := uint32
  borrow := false

/-- The parameters of `wrapDeclaration` are exactly `wrapParameter`. -/
certilean_certificate params_eq (name := wrapParams_eq) (declaration := wrapDeclaration)
    (parameters := #[wrapParameter])

/-! ## The compiler readiness of `wrap` -/

/-- The compiler readiness of `wrap`'s body: the boxed parameter is in scope and fresh, and
`Option.some` fits the runtime limits. -/
theorem wrapCodeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams wrapDeclaration.params.toList) (boxSomeCode boxLet) := by
  rw [wrapParams_eq]
  two_lets_code_ready [someInfo]

/-- `wrap`'s body contains no self call. -/
certilean_certificate selfCallsReady (name := wrapSelfCallsReady) (context := wrapContext)
    (code := boxSomeCode boxLet)

/-- The lowering identifiers of `wrap`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := wrapLoweringIdentifiers)
    (state := wrapStartState)

/-! ## The callee -/

/-- `wrap` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
certilean_certificate callee (name := wrapCallee) (code := boxSomeCode boxLet)
    (context := wrapContext) (declaration := wrapDeclaration) (information := wrapInformation)
    (lowered := wrapLowered) (placement := wrapPlacement runtime) (state := wrapStartState)
    (joinPoints := wrapEmitJoinPoints_eq) (requireFunction_eq := wrapRequireFunction_eq)
    (value_eq := wrapValue_eq) (definition_eq := wrapDefinition_eq)
    (functionSection := functionSectionCertificate) (declaration_mem := wrapDeclaration_mem)
    (selfCallsReady := wrapSelfCallsReady) (globals := GlobalInfo.empty)
    (globalsCovered := Readiness.ContextCoversGlobals.empty wrapContext)
    (ready := wrapCodeReady) (loweringIdentifiers := wrapLoweringIdentifiers)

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
theorem wrapReady :
    BoxConstructorReady programCertificate checked wrapCallee (boxSomeCode boxLet) := by
  box_constructor_ready

/-! ## The source runs of the body -/

/-- The result and final state of a run of `wrap`'s body on the word `w`, from the caller state
`state` with the parameter bound: the box `lean_box(w)` is the tagged scalar of `w`, and
`Option.some` allocates a constructor object with that field. -/
def wrapOutcome (state : CertiLean.Runtime.State) (w : UInt32) :
    CertiLean.Runtime.Value × CertiLean.Runtime.State :=
  let boxed :=
    (state.write (uniqFVarId 1) (.scalar (.uint32 w))).write (uniqFVarId 2) (.tagged w.toNat)
  let allocated := boxed.allocateConstructor someInfo [.tagged w.toNat]
  (allocated.2, allocated.1.write (uniqFVarId 3) allocated.2)

/-- With boxes evaluated by the concrete box relation of `Source.Model.prims`, `wrap`'s
internalized body on the word `w` returns the outcome `wrapOutcome state w`. -/
theorem wrapBody_run
    {R : Source.CallRel (CertiLean.Runtime.model Source.Model.prims)}
    (state : CertiLean.Runtime.State) (w : UInt32) :
    Exec (Source.withCall (CertiLean.Runtime.model Source.Model.prims) R) .empty
      (state.write (uniqFVarId 1) (.scalar (.uint32 w))) (boxSomeCode boxLet)
      (.returned (wrapOutcome state w).1 (wrapOutcome state w).2) := by
  refine .letStep (state' := state.write (uniqFVarId 1) (.scalar (.uint32 w)))
    (value := CertiLean.Runtime.Value.tagged w.toNat)
    (.box (value := CertiLean.Runtime.Value.scalar (.uint32 w))
      (by simp [Source.withCall, CertiLean.Runtime.model, CertiLean.Runtime.State.write,
        CertiLean.Runtime.State.read])
      (by exact CertiLean.Runtime.BoxEvaluation.uint32)) ?_
  refine .letStep
    (state' :=
      (((state.write (uniqFVarId 1) (.scalar (.uint32 w))).write (uniqFVarId 2)
        (.tagged w.toNat)).allocateConstructor someInfo [.tagged w.toNat]).1)
    (value :=
      (((state.write (uniqFVarId 1) (.scalar (.uint32 w))).write (uniqFVarId 2)
        (.tagged w.toNat)).allocateConstructor someInfo [.tagged w.toNat]).2)
    (.constructor
      (values := [CertiLean.Runtime.Value.tagged w.toNat])
      (.cons (.fvar ?_) .nil) (by exact rfl)) ?_
  · simp [Source.withCall, CertiLean.Runtime.model, CertiLean.Runtime.State.write,
      CertiLean.Runtime.State.read]
  · exact
      .return
        (by
          simp [Source.withCall, CertiLean.Runtime.model, CertiLean.Runtime.State.write,
            CertiLean.Runtime.State.read, wrapOutcome])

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
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function}
    (mapped : functions wrapDeclaration.name = some wrapLowered.function) :
    ModuleCallee checked runtime projectionIds [wrapDeclaration] primitives functions
      wrapDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (wrapCallee runtime) checked_input rfl mapped
    (wrapReady boxing constructor boxingRefinement littleEndian) (fun _ _ => by decide +kernel)

end

end CertiLean.EndToEnd.WrapOf
