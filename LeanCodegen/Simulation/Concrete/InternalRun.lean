/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.RuntimeExtension
import LeanCodegen.CompCert.V318.Semantics.DeterministicCalls

/-!
# Clight executions that call no external function

* `InternalSteps model functionEntry source traces target`: a finite execution whose every
  source state is not `State.CallsExternal` (no call of an external function and no builtin is
  executed on it).
* `Steps.internal_of_silent`: in a model whose external-call relation is empty, every finite
  execution is internal, since the steps from `CallsExternal` states are external calls
  (`Step.not_callsExternal`). `InternalSteps.traces_empty`: the traces of an internal execution
  are empty (`Step.trace_eq_emptyTrace`).
* `InternalSteps.rebase`: rebasing onto a call continuation keeps an execution internal.
* `InternalSteps.follows`: when the steps from the states that are not `CallsExternal` are
  deterministic (`StepFunctional`), every finite execution from the source of an internal
  execution either stops on it or passes through its target.
* `Continuation.eq_stop_of_rebase_eq`: only `stop` rebases onto `base` as `base` itself.
* `Concrete.Runtime.Interface.silent runtime`: `runtime` with no external call.
  `Concrete.InternalSteps.ofSilent`: a finite execution of `clightModel program runtime.silent`
  is an internal execution of `clightModel program runtime` for every runtime interface
  `runtime` (`Steps.ofRuntimeExtension`): the runs of the silent runtime are the runs of every
  runtime that reach no external function.
-/

namespace LeanCodegen.CompCert.V318.ClightSemantics

open LeanCodegen.CompCert.V318

variable {model : Model} {functionEntry : FunctionEntry model}

/-- A finite Clight execution whose every source state calls no external function and executes
no builtin (`State.CallsExternal`). -/
inductive InternalSteps (model : Model) (functionEntry : FunctionEntry model) :
    State model → List model.Trace → State model → Prop where
  | refl (state : State model) : InternalSteps model functionEntry state [] state
  | cons {source middle target : State model} {trace : model.Trace}
      {traces : List model.Trace}
      (internal : ¬ source.CallsExternal)
      (hstep : Step model functionEntry source trace middle)
      (htail : InternalSteps model functionEntry middle traces target) :
      InternalSteps model functionEntry source (trace :: traces) target

/-- In a model whose external-call relation is empty, no step leaves a state that calls an
external function or executes a builtin: both steps are external calls of the model. -/
theorem Step.not_callsExternal
    (silent : ∀ external arguments memory trace result memory',
      ¬ model.externalCall external arguments memory trace result memory')
    {source target : State model} {trace : model.Trace}
    (step : Step model functionEntry source trace target) : ¬ source.CallsExternal := by
  intro h
  cases step
  all_goals first
    | exact False.elim h
    | (rename_i hexternal; exact silent _ _ _ _ _ _ hexternal)

/-- In a model whose external-call relation is empty, every finite execution is internal. -/
theorem Steps.internal_of_silent
    (silent : ∀ external arguments memory trace result memory',
      ¬ model.externalCall external arguments memory trace result memory')
    {source target : State model} {traces : List model.Trace}
    (steps : Steps model functionEntry source traces target) :
    InternalSteps model functionEntry source traces target := by
  induction steps with
  | refl => exact .refl _
  | cons hstep _ ih => exact .cons (hstep.not_callsExternal silent) hstep ih

/-- A step from a state that calls no external function and executes no builtin has the empty
trace. -/
theorem Step.trace_eq_emptyTrace {source target : State model} {trace : model.Trace}
    (internal : ¬ source.CallsExternal) (step : Step model functionEntry source trace target) :
    trace = model.emptyTrace := by
  cases step
  all_goals first
    | rfl
    | exact absurd trivial internal

/-- Every trace of an internal execution is the empty trace. -/
theorem InternalSteps.traces_empty {source target : State model} {traces : List model.Trace}
    (steps : InternalSteps model functionEntry source traces target) :
    ∀ trace ∈ traces, trace = model.emptyTrace := by
  induction steps with
  | refl => exact fun _ h => nomatch h
  | cons internal hstep _ ih =>
    intro trace h
    rcases List.mem_cons.1 h with rfl | h
    · exact hstep.trace_eq_emptyTrace internal
    · exact ih trace h

/-- Rebasing keeps whether a state calls an external function. -/
theorem State.callsExternal_rebase (state : State model) (base : Continuation model) :
    (state.rebase base).CallsExternal ↔ state.CallsExternal := by
  cases state with
  | executing _ statement => cases statement <;> exact Iff.rfl
  | calling function => cases function <;> exact Iff.rfl
  | returning => exact Iff.rfl

/-- Moving a state to `model.withGlobals globals` keeps whether it calls an external function. -/
theorem State.callsExternal_withGlobals {globals : model.Globals} (state : State model) :
    (state.withGlobals globals).CallsExternal ↔ state.CallsExternal := by
  cases state with
  | executing _ statement => cases statement <;> exact Iff.rfl
  | calling function => cases function <;> exact Iff.rfl
  | returning => exact Iff.rfl

/-- `Steps.rebase` for internal executions. -/
theorem InternalSteps.rebase {base : Continuation model} (call : base.IsCall)
    {source target : State model} {traces : List model.Trace}
    (steps : InternalSteps model functionEntry source traces target) :
    InternalSteps model functionEntry (source.rebase base) traces (target.rebase base) := by
  induction steps with
  | refl => exact .refl _
  | cons internal hstep _ ih =>
    exact .cons (fun h => internal ((State.callsExternal_rebase _ _).1 h)) (hstep.rebase call) ih

/-- **Internal executions are the only executions.** When the steps from the states that are not
`CallsExternal` are deterministic (`StepFunctional`, `Step.unique`), every finite execution from
the source of an internal execution to `target` ends at a state from which the internal execution
continues to `target`, or passes through `target`. -/
theorem InternalSteps.follows (hmodel : StepFunctional model functionEntry)
    {source target : State model} {traces : List model.Trace}
    (run : InternalSteps model functionEntry source traces target)
    {other : State model} {traces' : List model.Trace}
    (steps : Steps model functionEntry source traces' other) :
    (∃ rest, InternalSteps model functionEntry other rest target) ∨
      ∃ rest, Steps model functionEntry target rest other := by
  induction steps generalizing traces with
  | refl => exact .inl ⟨traces, run⟩
  | cons hstep htail ih =>
    cases run with
    | refl => exact .inr ⟨_, .cons hstep htail⟩
    | cons internal hstep' tail =>
      obtain ⟨-, rfl⟩ := Step.unique hmodel internal hstep' hstep
      exact ih tail

/-- Only `stop` rebases onto `base` as `base` itself. -/
theorem Continuation.eq_stop_of_rebase_eq {continuation base : Continuation model}
    (h : continuation.rebase base = base) : continuation = .stop := by
  cases continuation
  · rfl
  all_goals
    exfalso
    rename_i rest
    have hsize := congrArg sizeOf h
    have hle := Continuation.sizeOf_le_rebase rest base
    simp only [Continuation.rebase] at hsize
    simp at hsize
    omega

end LeanCodegen.CompCert.V318.ClightSemantics

namespace LeanCodegen.CompCert.V318.Concrete

open LeanCodegen.CompCert.V318

/-- `runtime` with no external call: the traces of `runtime` and the empty external-call
relation. -/
def Runtime.Interface.silent (runtime : Runtime.Interface) : Runtime.Interface :=
  runtime.withExternalCall fun _ _ _ _ _ _ => False

/-- **The runs of the silent runtime are internal runs of every runtime.** A finite execution of
`clightModel program runtime.silent` is, with the global environment of the program and the
external calls of `runtime`, an internal execution (`InternalSteps`) of
`clightModel program runtime`: `Steps.ofRuntimeExtension` moves it, and no state on it calls an
external function or executes a builtin, since the silent runtime has no external call
(`Steps.internal_of_silent`). -/
theorem InternalSteps.ofSilent {program : CheckedProgram} {runtime : Runtime.Interface}
    {source target : ClightSemantics.State (clightModel program runtime.silent)}
    {traces : List runtime.Trace}
    (steps :
      ClightSemantics.Steps (clightModel program runtime.silent)
        (Laws.Clight1FunctionEntry program runtime.silent) source traces target) :
    ClightSemantics.InternalSteps (clightModel program runtime)
      (Laws.Clight1FunctionEntry program runtime)
      (source.withGlobals (clightGlobals program runtime.silent program.input runtime.externalCall))
      traces
      (target.withGlobals
        (clightGlobals program runtime.silent program.input runtime.externalCall)) := by
  let globals := clightGlobals program runtime.silent program.input runtime.externalCall
  have internal := steps.internal_of_silent fun _ _ _ _ _ _ h => h
  clear steps
  induction internal with
  | refl => exact .refl _
  | cons internal hstep _ ih =>
    exact .cons (fun h => internal ((ClightSemantics.State.callsExternal_withGlobals _).1 h))
      (ClightSemantics.Step.withGlobals (globals := globals) (fun found => found)
        (fun found => found) (fun h => h.elim)
        (fun entry => ClightSemantics.FunctionEntry1.withGlobals (globals := globals) entry)
        hstep)
      ih

end LeanCodegen.CompCert.V318.Concrete
