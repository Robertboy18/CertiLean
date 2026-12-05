/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeCompose
import LeanCodegen.EndToEnd.EmptyByte

/-!
# The statement of `EndToEnd.EmptyByte.reachesPanic` for the Rocq composition

`audit/bridge/compose/run.sh` compiles this file outside the Lake build after
`compose/Statement.lean` and exports `emptyByteInput`, `emptyByteFunction` and
`EmptyByteReachesPanic` with the roots of the step export, into the one import
universe of `rocq/ImportStep.v`. As for `BridgeCompose.ToneOfReturns`, only the
statement is exported.

* `emptyByteInput`, `emptyByteFunction`: the input of `EndToEnd.EmptyByte.checked`
  and the lowering `EndToEnd.EmptyByte.lowered.function` as literals, with
  `emptyByteInput_checked` and `emptyByteFunction_lowered` (Lean's kernel).
* `EmptyByteReachesPanic`: the conclusion of `EndToEnd.EmptyByte.reachesPanic`,
  for every checked program whose input is `emptyByteInput`, with
  `emptyByteFunction` in place of `lowered.function`, and with the external
  function written `.external "lean_internal_panic_unreachable" signature` in
  place of `RuntimeRefinement.NamedExternal LP64ClightContext.context
  "lean_internal_panic_unreachable" external`: the closure of the latter holds
  `ToClight.externalFunction` and Lean's string functions down to
  `UInt32.ofNatLT`, whose import does not end (`lean/Emitted.lean`).
  `namedExternal_panic_iff` proves the two forms equal.
* `emptyByteReachesPanic`: Lean's kernel proves `EmptyByteReachesPanic` from
  `EndToEnd.EmptyByte.reachesPanic`; `reachesPanic_of_emptyByteReachesPanic`
  proves the statement of `reachesPanic` back from it.
-/

namespace BridgeCompose

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws

/--
The input of `EndToEnd.EmptyByte.checked` as a literal (`emptyByteInput_checked`), computed
from the computable forms of the LP64 helpers, the LP64 header and the evaluation of
`EndToEnd.EmptyByte.recording`: `checked`, `EmptyByte.evaluation`, `lp64Helpers` and
`lp64Header` have no compiled code (as for `BridgeEmitted.keepOptInput`).
-/
kernel_eval emptyByteInput : Clight.ProgramInput :=
  match EmitC.Program.helperDefinitions EndToEnd.Config.lp64.context, EndToEnd.Config.lp64.header,
      EndToEnd.evaluate EndToEnd.Config.lp64 EndToEnd.EmptyByte.recording with
  | .ok helpers, .ok header, .ok evaluation =>
      EmitC.Program.assembled helpers header evaluation.lowered
        (EndToEnd.Evaluation.Valid.strings evaluation) EndToEnd.Config.lp64.main
  | _, _, _ =>
      { compositeTypes := [], definitions := [], publicNames := [], main := EndToEnd.Config.lp64.main }

/-- `emptyByteInput` is the input of `EndToEnd.EmptyByte.checked`. -/
theorem emptyByteInput_checked : EndToEnd.EmptyByte.checked.input = emptyByteInput := by
  rw [← emptyByteInput_eq, EndToEnd.lp64Helpers_eq, EndToEnd.lp64Header_eq,
    EndToEnd.EmptyByte.evaluation_eq]
  rfl

/-- The lowering `EndToEnd.EmptyByte.lowered.function` of `emptyByte` as a literal. -/
kernel_eval emptyByteFunction : Clight.Function :=
  match EndToEnd.evaluate EndToEnd.Config.lp64 EndToEnd.EmptyByte.recording with
  | .ok evaluation => evaluation.definitions.head?.map fun f : EndToEnd.FunctionEvaluation => f.lowered.function
  | .error _ => none

/-- `emptyByteFunction` is `EndToEnd.EmptyByte.lowered.function`. -/
theorem emptyByteFunction_lowered : EndToEnd.EmptyByte.lowered.function = emptyByteFunction := by
  have h := emptyByteFunction_eq
  rw [EndToEnd.EmptyByte.evaluation_eq] at h
  exact Option.some.inj (Eq.trans (by rfl) h)

/-- The name of the runtime's panic function for unreachable code. -/
def panicName : String := "lean_internal_panic_unreachable"

/-- `NamedExternal` at the panic function is the `.external` constructor at its name. -/
theorem namedExternal_panic_iff (external : Clight.ExternalFunction) :
    EmitC.RuntimeRefinement.NamedExternal EmitC.LP64ClightContext.context panicName external ↔
      ∃ signature, external = .external panicName signature := by
  constructor
  · rintro ⟨signature, rfl⟩
    exact ⟨signature, by simp [EmitC.ToClight.externalFunction_eq, panicName]⟩
  · rintro ⟨signature, rfl⟩
    exact ⟨signature, by simp [EmitC.ToClight.externalFunction_eq, panicName]⟩

/--
`EndToEnd.EmptyByte.reachesPanic` at the literals: from the call of
`emptyByteFunction` on `[.int v.toUInt32]`, the Clight steps of the concrete
model of every checked program with input `emptyByteInput` reach the call of the
external function `lean_internal_panic_unreachable` with no arguments.
-/
def EmptyByteReachesPanic : Prop :=
  ∀ (program : CheckedProgram), program.input = emptyByteInput →
    ∀ (runtime : Concrete.Runtime.Interface) (v : UInt8) (initialMemory : Memory.State)
      (continuation : ClightSemantics.Continuation (clightModel program runtime)),
      ∃ traces signature argumentTypes resultType convention callContinuation callMemory,
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal emptyByteFunction) [.int v.toUInt32] continuation initialMemory)
          traces
          (.calling (.external (.external panicName signature) argumentTypes resultType convention)
            [] callContinuation callMemory)

theorem emptyByteReachesPanic : EmptyByteReachesPanic := by
  intro program input runtime v initialMemory continuation
  obtain rfl : program = EndToEnd.EmptyByte.checked :=
    EndToEnd.CheckedProgram.eq_of_input (input.trans emptyByteInput_checked.symm)
  rw [← emptyByteFunction_lowered]
  obtain ⟨traces, external, argumentTypes, resultType, convention, callContinuation, callMemory,
    steps, named⟩ := EndToEnd.EmptyByte.reachesPanic runtime v initialMemory continuation
  obtain ⟨signature, rfl⟩ := (namedExternal_panic_iff external).1 named
  exact ⟨traces, signature, argumentTypes, resultType, convention, callContinuation, callMemory,
    steps⟩

theorem reachesPanic_of_emptyByteReachesPanic (reaches : EmptyByteReachesPanic) :
    type_of% @EndToEnd.EmptyByte.reachesPanic := by
  intro runtime v initialMemory continuation
  rw [emptyByteFunction_lowered]
  obtain ⟨traces, signature, argumentTypes, resultType, convention, callContinuation, callMemory,
    steps⟩ := reaches _ emptyByteInput_checked runtime v initialMemory continuation
  exact ⟨traces, _, argumentTypes, resultType, convention, callContinuation, callMemory, steps,
    (namedExternal_panic_iff _).2 ⟨signature, rfl⟩⟩

end BridgeCompose

#print axioms BridgeCompose.emptyByteReachesPanic
#print axioms BridgeCompose.reachesPanic_of_emptyByteReachesPanic
