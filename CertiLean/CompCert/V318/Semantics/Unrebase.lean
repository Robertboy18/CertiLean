/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Deterministic
public import CertiLean.CompCert.V318.Semantics.Rebase

/-!
# Executions from a rebased state

`Step.rebase` moves a Clight step onto a call continuation `base`. This module proves the converse:
a step from a state rebased onto a call continuation `base`, other than the return of a state that
returns to `stop`, is the rebase of a step from the state itself (`Step.unrebase`). An execution
from a rebased state is therefore the rebase of an execution from the state, or an execution from
the state that returns to `stop` followed by an execution from its return to `base`
(`Steps.unrebase`).

`Steps.returning_of_callReturn` uses this for a caller frame over `stop`: a call that runs from the
caller frame `.call (some temporary) caller locals temps .stop` to that caller executing `skip`
with a value in `temporary` is a call with the continuation `stop` that returns that value in the
same memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

variable {model : Model}

/-- A continuation whose rebase is a call continuation is a call continuation. -/
theorem Continuation.isCall_of_rebase {continuation base : Continuation model}
    (call : (continuation.rebase base).IsCall) : continuation.IsCall := by
  cases continuation <;> first | exact trivial | exact (call : False).elim

/-- **A step from a rebased state is a rebased step.** For a call continuation `base`, a step from
`source.rebase base`, where `source` does not return to `stop`, is the rebase of a step from
`source` with the same trace. -/
theorem Step.unrebase {functionEntry : FunctionEntry model} {base : Continuation model}
    (call : base.IsCall) {source target : State model} {trace : model.Trace}
    (notReturned : ∀ value memory, source ≠ .returning value .stop memory)
    (step : Step model functionEntry (source.rebase base) trace target) :
    ∃ target', Step model functionEntry source trace target' ∧ target = target'.rebase base := by
  cases source with
  | executing function statement continuation locals temps memory =>
    change Step model functionEntry
      (.executing function statement (continuation.rebase base) locals temps memory) trace
      target at step
    generalize hc : continuation.rebase base = rebased at step
    cases step with
    | assign hlvalue hrvalue hcast hassign =>
      subst hc; exact ⟨_, .assign hlvalue hrvalue hcast hassign, rfl⟩
    | setTemp heval => subst hc; exact ⟨_, .setTemp heval, rfl⟩
    | call hclassify hfunction harguments hfind htype =>
      subst hc; exact ⟨_, .call hclassify hfunction harguments hfind htype, rfl⟩
    | builtin harguments hexternal => subst hc; exact ⟨_, .builtin harguments hexternal, rfl⟩
    | sequence => subst hc; exact ⟨_, .sequence, rfl⟩
    | ifThenElse heval hbool => subst hc; exact ⟨_, .ifThenElse heval hbool, rfl⟩
    | loop => subst hc; exact ⟨_, .loop, rfl⟩
    | switch heval hargument => subst hc; exact ⟨_, .switch heval hargument, rfl⟩
    | label => subst hc; exact ⟨_, .label, rfl⟩
    | returnNone hfree =>
      subst hc
      exact ⟨_, .returnNone hfree, by
        simp only [State.rebase, Continuation.callContinuation_rebase (fun _ => call)]⟩
    | returnSome heval hcast hfree =>
      subst hc
      exact ⟨_, .returnSome heval hcast hfree, by
        simp only [State.rebase, Continuation.callContinuation_rebase (fun _ => call)]⟩
    | skipCall hcall hfree =>
      subst hc
      exact ⟨_, .skipCall (Continuation.isCall_of_rebase hcall) hfree, rfl⟩
    | goto hfind =>
      subst hc
      rw [Continuation.callContinuation_rebase (fun _ => call), findLabel_rebase] at hfind
      cases hfound : findLabel _ function.body continuation.callContinuation with
      | none => rw [hfound] at hfind; cases hfind
      | some found =>
        obtain ⟨found, rest⟩ := found
        rw [hfound] at hfind
        simp only [rebaseFound, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
        obtain ⟨rfl, rfl⟩ := hfind
        exact ⟨_, .goto hfound, rfl⟩
    | skipSequence | continueSequence | breakSequence =>
      cases continuation <;>
        simp only [Continuation.rebase, reduceCtorEq, Continuation.sequence.injEq] at hc
      · subst hc; exact (call : False).elim
      all_goals
        obtain ⟨rfl, rfl⟩ := hc
        first
          | exact ⟨_, .skipSequence, rfl⟩
          | exact ⟨_, .continueSequence, rfl⟩
          | exact ⟨_, .breakSequence, rfl⟩
    | skipLoopBody | continueLoopBody | breakLoopBody =>
      cases continuation <;>
        simp only [Continuation.rebase, reduceCtorEq, Continuation.loopBody.injEq] at hc
      · subst hc; exact (call : False).elim
      all_goals
        obtain ⟨rfl, rfl, rfl⟩ := hc
        first
          | exact ⟨_, .skipLoopBody, rfl⟩
          | exact ⟨_, .continueLoopBody, rfl⟩
          | exact ⟨_, .breakLoopBody, rfl⟩
    | skipLoopIncrement | breakLoopIncrement =>
      cases continuation <;>
        simp only [Continuation.rebase, reduceCtorEq, Continuation.loopIncrement.injEq] at hc
      · subst hc; exact (call : False).elim
      all_goals
        obtain ⟨rfl, rfl, rfl⟩ := hc
        first
          | exact ⟨_, .skipLoopIncrement, rfl⟩
          | exact ⟨_, .breakLoopIncrement, rfl⟩
    | skipSwitch | breakSwitch | continueSwitch =>
      cases continuation <;>
        simp only [Continuation.rebase, reduceCtorEq, Continuation.switch.injEq] at hc
      · subst hc; exact (call : False).elim
      all_goals
        subst hc
        first
          | exact ⟨_, .skipSwitch, rfl⟩
          | exact ⟨_, .breakSwitch, rfl⟩
          | exact ⟨_, .continueSwitch, rfl⟩
  | calling function arguments continuation memory =>
    change Step model functionEntry
      (.calling function arguments (continuation.rebase base) memory) trace target at step
    generalize hc : continuation.rebase base = rebased at step
    cases step with
    | internalFunction hentry => subst hc; exact ⟨_, .internalFunction hentry, rfl⟩
    | externalFunction hexternal => subst hc; exact ⟨_, .externalFunction hexternal, rfl⟩
  | returning value continuation memory =>
    change Step model functionEntry
      (.returning value (continuation.rebase base) memory) trace target at step
    generalize hc : continuation.rebase base = rebased at step
    cases step with
    | returnState =>
      cases continuation <;>
        simp only [Continuation.rebase, reduceCtorEq, Continuation.call.injEq] at hc
      · exact absurd rfl (notReturned value memory)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
        exact ⟨_, .returnState, rfl⟩

/-- **An execution from a rebased state.** For a call continuation `base`, an execution from
`source.rebase base` is the rebase of an execution from `source` with the same traces, or it
splits into an execution from `source` that returns a value to `stop` and an execution from the
return of that value to `base` in the same memory. -/
theorem Steps.unrebase {functionEntry : FunctionEntry model} {base : Continuation model}
    (call : base.IsCall) {source target : State model} {traces : List model.Trace}
    (steps : Steps model functionEntry (source.rebase base) traces target) :
    (∃ target', Steps model functionEntry source traces target' ∧ target = target'.rebase base) ∨
      ∃ value memory before after, traces = before ++ after ∧
        Steps model functionEntry source before (.returning value .stop memory) ∧
        Steps model functionEntry (.returning value base memory) after target := by
  suffices ∀ rebased traces target, Steps model functionEntry rebased traces target →
      ∀ source : State model, rebased = source.rebase base →
      (∃ target', Steps model functionEntry source traces target' ∧
          target = target'.rebase base) ∨
        ∃ value memory before after, traces = before ++ after ∧
          Steps model functionEntry source before (.returning value .stop memory) ∧
          Steps model functionEntry (.returning value base memory) after target from
    this _ _ _ steps source rfl
  intro rebased traces target steps
  induction steps with
  | refl => exact fun source h => .inl ⟨source, .refl _, h⟩
  | @cons _ trace _ traces _ hstep rest ih =>
    intro source h
    subst h
    by_cases returned : ∃ value memory, source = .returning value .stop memory
    · obtain ⟨value, memory, rfl⟩ := returned
      exact .inr ⟨value, memory, [], trace :: traces, rfl, .refl _, .cons hstep rest⟩
    · obtain ⟨target', hstep', rfl⟩ := Step.unrebase call
        (fun value memory h => returned ⟨value, memory, h⟩) hstep
      rcases ih target' rfl with ⟨final, steps, rfl⟩ | ⟨value, memory, before, after, rfl, first,
        second⟩
      · exact .inl ⟨final, .cons hstep' steps, rfl⟩
      · exact .inr ⟨value, memory, trace :: before, after, rfl, .cons hstep' first, second⟩

/-- **A call to a caller frame over `stop` is a call to `stop`.** A call of `function` from the
caller frame `.call (some temporary) caller locals temps .stop` that runs to the caller executing
`skip` with `value` in `temporary` and the memory `finalMemory` is, with the continuation `stop`, a
call that returns `value` to `stop` in `finalMemory`. -/
theorem Steps.returning_of_callReturn {functionEntry : FunctionEntry model}
    {function : Clight.Fundef} {arguments : List model.Value} {memory finalMemory : model.Memory}
    {temporary : Clight.Ident} {caller : Clight.Function} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {traces : List model.Trace} {value : model.Value}
    (steps :
      Steps model functionEntry
        (.calling function arguments (.call (some temporary) caller locals temps .stop) memory)
        traces (.executing caller .skip .stop locals (temps.set temporary value) finalMemory)) :
    ∃ before, Steps model functionEntry (.calling function arguments .stop memory) before
      (.returning value .stop finalMemory) := by
  rcases Steps.unrebase (base := .call (some temporary) caller locals temps .stop) trivial
      (source := .calling function arguments .stop memory) steps with
    ⟨target', -, htarget⟩ | ⟨returned, returnedMemory, before, after, -, first, second⟩
  · cases target' with
    | executing _ _ continuation =>
      cases continuation <;> simp [State.rebase, Continuation.rebase] at htarget
    | calling => simp [State.rebase] at htarget
    | returning => simp [State.rebase] at htarget
  · refine ⟨before, ?_⟩
    cases second with
    | cons hstep rest =>
      cases hstep with
      | returnState =>
        generalize htarget :
          State.executing caller .skip .stop locals (temps.set temporary value) finalMemory =
            target at rest
        cases rest with
        | refl =>
          obtain ⟨-, -, -, -, htemps, rfl⟩ := State.executing.inj htarget
          have hvalue := congrFun htemps temporary
          simp only [TempEnvironment.set, setOptionalTemp, ↓reduceIte, Option.some.injEq] at hvalue
          subst hvalue
          exact first
        | cons hstep' rest' =>
          cases hstep' with
          | skipCall _ _ =>
            cases rest' with
            | refl => cases htarget
            | cons hstep'' _ => exact absurd hstep'' Step.not_returning_stop

end CertiLean.CompCert.V318.ClightSemantics
