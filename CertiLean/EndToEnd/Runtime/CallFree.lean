/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Runtime.Events
public import CertiLean.Simulation.Runtime.ReturnsAt

/-!
# A call-free run at every runtime interface

`Model.withEvents model events` is `model` with its trace type, its empty trace and its external
calls replaced by those of `events` (`Model.Events`). States and continuations carry over
unchanged (`State.withEvents`), and so do the evaluation and function-entry relations
(`EvalExpr.withEvents`, `FunctionEntry1.withEvents`): they do not read the traces or the external
calls. A step from a state that calls no external function (`State.CallsExternal`) has the
empty trace and is a step of the new model (`Step.withEvents`), so a run of a call of a function
with a call-free body, which calls no external function before it returns, is a run of the new
model (`Steps.withEvents_of_callFree`).

In the concrete model, `clightModel program runtime'` is `clightModel program runtime` with the
events of `runtime'`, so the return of such a call at one runtime interface is its return at
every runtime interface (`ReturnsAtCalls.returns_of_callFree`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

variable {model : Model} {events : model.Events}

/-- **A call of a function with a call-free body, from `stop`, runs in `model.withEvents events`**:
each step of the run before the return calls no external function (`CallFreeState.step`), so it
is a step of the new model (`Step.withEvents`), and the return to `stop` is the last state. -/
theorem Steps.withEvents_of_callFree {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withEvents events)}
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory')
    {function : Clight.Function} (callFree : function.body.callFree)
    {source target : State model} {traces : List model.Trace}
    (state : CallFreeState function .stop source)
    (steps : Steps model functionEntry source traces target) :
    ∃ traces' : List (model.withEvents events).Trace,
      Steps (model.withEvents events) functionEntry' (source.withEvents events) traces'
        (target.withEvents events) := by
  induction steps with
  | refl => exact ⟨[], .refl _⟩
  | cons step tail ih =>
      have moved := step.withEvents (events := events) entry state.not_callsExternal
      have call : (Continuation.stop : Continuation model).IsCall := trivial
      rcases state.step callFree call step with middle | ⟨value, memory, rfl⟩
      · obtain ⟨traces', rest⟩ := ih middle
        exact ⟨_ :: traces', .cons moved rest⟩
      · cases tail with
        | refl => exact ⟨[_], .single moved⟩
        | cons step' _ => exact (Step.not_returning_stop step').elim

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws

/-- **A call-free return at one runtime interface is a return at any other.** When the body of
`function` is call-free, the run of its call from `stop` at `runtime` calls no external function,
so it is a run at `runtime'` (`ClightSemantics.Steps.withEvents_of_callFree`), and rebased onto
any continuation it is `ReturnsAt` at `runtime'` (`ClightSemantics.Steps.rebase_returning`). -/
theorem ReturnsAt.of_callFree {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (runtime' : Concrete.Runtime.Interface) {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (callFree : function.body.callFree = true)
    (returns : ReturnsAtCalls program runtime function arguments result) :
    ReturnsAt program runtime' function arguments result := by
  intro initialMemory continuation
  obtain ⟨traces, finalMemory, steps⟩ := returns initialMemory .stop trivial
  obtain ⟨traces', moved⟩ := ClightSemantics.Steps.withEvents_of_callFree
    (events := runtimeEvents program runtime runtime')
    (functionEntry := Clight1FunctionEntry program runtime)
    (functionEntry' := Clight1FunctionEntry program runtime')
    (fun entered => ClightSemantics.FunctionEntry1.withEvents
      (events := runtimeEvents program runtime runtime') (allocator := allocator program runtime)
      entered) callFree .calling steps
  have moved' : ClightSemantics.Steps (clightModel program runtime')
      (Clight1FunctionEntry program runtime')
      (.calling (.internal function) (arguments.map scalarValue) .stop initialMemory) traces'
      (.returning (scalarValue result) .stop finalMemory) := moved
  exact ⟨traces', finalMemory, ClightSemantics.Steps.rebase_returning continuation
    (source := .calling (.internal function) (arguments.map scalarValue) .stop initialMemory)
    trivial (scalarValue_ne_undefined result) moved'⟩

/-- **A call-free return at one runtime interface is `Returns`**: `ReturnsAt.of_callFree` at
every runtime interface. A certified function whose body is call-free, such as a self tail call
emitted as a jump, returns at every runtime interface from its return at `dispatcher`. -/
theorem ReturnsAtCalls.returns_of_callFree {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (callFree : function.body.callFree = true)
    (returns : ReturnsAtCalls program runtime function arguments result) :
    Returns program function arguments result :=
  returns_iff_forall_returnsAt.2 fun runtime' => ReturnsAt.of_callFree runtime' callFree returns

end CertiLean.EndToEnd
