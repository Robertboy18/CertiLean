/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Dispatcher

/-!
# Release calls in generated runtimes

`GeneratedRuntime.Payload` leaves out `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known`, the release calls of the
reference-count layer (`RefCountRuntimeLayer.Call.taggedDec`, `RefCountRuntimeLayer.Call.heapDec`;
`RefCountRuntimeLayer.Payload` says why). No other layer answers them in a generated runtime
over the empty interface. This holds for all projection identifiers, including the standalone
dispatcher and the actual C header. We use the following results.

* `ReleaseExternal`: `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` of the LP64 context;
* `refCountCall_of_dispatcher_release`: a call of the dispatcher at a release external is a call
  of its reference-count layer, since every call of the closure, constructor, scalar boxing,
  `lean_is_scalar` and scalar setter layers is at a `NonReleaseName` (the per-layer name lemmas of
  `Simulation.Dispatcher`, such as `closure_nonReleaseName`);
* `externalsFunctional_dispatcher_release`: the release calls of the dispatcher are functional
  (`RefCountRuntimeLayer.Call.functional`);
* `externalsFunctional_dispatcher_payloadRelease`: the payload and release calls of the dispatcher
  are functional, the `ExternalsFunctional` premise of total correctness for a body that calls `lean_dec`
  (`Tactic.Header.totalCorrect_of_computes_calledExternalsCheck`).

`GeneratedRuntime.Payload` and `RefCountRuntimeLayer.Payload` are unchanged: the release calls
enter only here, at the dispatcher, whose base `Runtime.Interface.empty` has no transition.

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` of the LP64 context, the release calls of
`RefCountRuntimeLayer` outside its `Payload` (a definition of the runtime model, no claim
level). -/
def ReleaseExternal (external : Clight.ExternalFunction) : Prop :=
  external = RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec" ∨
    external = RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec_ref" ∨
    external = RefCountRuntimeLayer.knownExternal LP64ClightContext.context

/-- A release external is an `EF_external` function whose C name is `lean_dec`,
`lean_dec_ref` or `lean_dec_ref_known`, so not a `NonReleaseName`. -/
theorem ReleaseExternal.named {external : Clight.ExternalFunction}
    (release : ReleaseExternal external) :
    ∃ name signature, external = .external name signature ∧ ¬ NonReleaseName name := by
  rcases release with rfl | rfl | rfl <;>
    exact ⟨_, _, (by
      simp [RefCountRuntimeLayer.unaryExternal, RefCountRuntimeLayer.knownExternal,
        ToClight.externalFunction_eq]
      exact ⟨rfl, rfl⟩), fun nonRelease => by simp [NonReleaseName] at nonRelease⟩

/-- No layer below the reference-count layer handles a release call.
This holds for every choice of projection identifiers. -/
theorem refCountCall_of_generated_release {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value}
    (release : ReleaseExternal external)
    (h : (GeneratedRuntime Concrete.Runtime.Interface.empty program ids).externalCall
      external arguments memory trace result finalMemory) :
    RefCountRuntimeLayer.Call
      (ScalarSetRuntimeLayer.extend
        (IsScalarRuntimeLayer.extend
          (ScalarBoxingRuntimeLayer.extend
            (ConstructorRuntimeLayer.extend dispatcherBase program ids)))
        program)
      external arguments memory trace result finalMemory := by
  obtain ⟨_, _, named, released⟩ := release.named
  change (((((False ∨ _) ∨ _) ∨ _) ∨ _) ∨ _) ∨ _ at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact h.elim
  · exact absurd (closure_nonReleaseName named h) released
  · exact absurd (constructor_nonReleaseName named h) released
  · exact absurd (scalarBoxing_nonReleaseName named h) released
  · exact absurd (isScalar_nonReleaseName named h) released
  · exact absurd (scalarSet_nonReleaseName named h) released
  · exact h

/-- A call of the dispatcher at `lean_dec`, `lean_dec_ref` or `lean_dec_ref_known` is a call of its reference-count
layer: the calls of the other five layers are at a `NonReleaseName`
(`externalCall_dispatcher_iff` and the per-layer name lemmas). -/
theorem refCountCall_of_dispatcher_release {program : CheckedProgram}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value}
    (release : ReleaseExternal external)
    (h : (dispatcher program).externalCall external arguments memory trace result finalMemory) :
    RefCountRuntimeLayer.Call
      (ScalarSetRuntimeLayer.extend
        (IsScalarRuntimeLayer.extend
          (ScalarBoxingRuntimeLayer.extend
            (ConstructorRuntimeLayer.extend dispatcherBase program dispatcherIds)))
        program)
      external arguments memory trace result finalMemory :=
  refCountCall_of_generated_release (ids := dispatcherIds) release h

/-- For arbitrary projection identifiers, two releases of the same reference
in the same memory agree on the trace, result and final memory. -/
theorem externalsFunctional_generated_release (program' program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    ClightSemantics.ExternalsFunctional (clightModel program' (GeneratedRuntime Concrete.Runtime.Interface.empty program ids))
      ReleaseExternal := fun release h h' =>
  RefCountRuntimeLayer.Call.functional
    (base := ScalarSetRuntimeLayer.extend
      (IsScalarRuntimeLayer.extend
        (ScalarBoxingRuntimeLayer.extend
          (ConstructorRuntimeLayer.extend dispatcherBase program ids)))
      program)
    (refCountCall_of_generated_release release h) (refCountCall_of_generated_release release h')

/-- **The release calls of the dispatcher are functional.** In `clightModel program'
(dispatcher program)`, two calls of `lean_dec`, `lean_dec_ref` or `lean_dec_ref_known` on the same arguments and memory
have the same trace, result and final memory (`RefCountRuntimeLayer.Call.functional`; a
runtime-model fact, no compilation claim). -/
theorem externalsFunctional_dispatcher_release (program' program : CheckedProgram) :
    ClightSemantics.ExternalsFunctional (clightModel program' (dispatcher program))
      ReleaseExternal :=
  externalsFunctional_generated_release program' program dispatcherIds

/-- Combining an allocation, a field update or retain with the release
of a reference still leaves just one possible result at every external call. -/
theorem externalsFunctional_generated_payloadRelease (program' program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    ClightSemantics.ExternalsFunctional (clightModel program'
        (GeneratedRuntime Concrete.Runtime.Interface.empty program ids))
      fun external => GeneratedRuntime.Payload external ∨ ReleaseExternal external := by
  intro _ _ _ _ _ _ _ _ _ external h h'
  rcases external with payload | release
  · exact GeneratedRuntime.externalsFunctional (ids := ids) (program' := program')
      (program := program) excludesOn_empty payload h h'
  · exact externalsFunctional_generated_release program' program ids release h h'

/-- **The payload and release calls of the dispatcher are functional.** In `clightModel program'
(dispatcher program)`, two calls of an external function of `GeneratedRuntime.Payload` or of
`lean_dec`, `lean_dec_ref` or `lean_dec_ref_known` (`ReleaseExternal`) on the same arguments and memory have the same
trace, result and final memory: the `ExternalsFunctional` premise of total correctness for a body that
releases objects (a runtime-model fact, no compilation claim). -/
theorem externalsFunctional_dispatcher_payloadRelease (program' program : CheckedProgram) :
    ClightSemantics.ExternalsFunctional (clightModel program' (dispatcher program))
      fun external => GeneratedRuntime.Payload external ∨ ReleaseExternal external :=
  externalsFunctional_generated_payloadRelease program' program dispatcherIds

end CertiLean.EndToEnd
