/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Deterministic
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication
public import CertiLean.Simulation.Dispatcher

import all Init.Data.Repr

/-!
# The closure calls of the generated runtime are functional

`GeneratedRuntime base program ids` stacks the five data layers over the closure layer
(`ClosureRuntimeLayer.extend base`). `GeneratedRuntime.externalsFunctional` covers the payloads of
the data layers (`GeneratedRuntime.Payload`); this module adds the two calls of the closure layer,
`lean_alloc_closure` (`lean.h:985`) and `lean_closure_set` (`lean.h:999`), the external calls that a
partial application emits (`EmitC.Direct.emitPartialApplication`):

* `ClosureRuntimeLayer.Call.functional`: two closure calls on the same external function,
  arguments and memory have the same trace, result and final memory (the allocation is the
  function `closureAllocationMemory` at `memory.nextBlock`, its arity and fixed count are read from
  `UInt32` arguments below `UInt32.size`; the setter is the function `Memory.State.store`, its index
  is below `2 ^ 16`);
* `GeneratedRuntime.ClosurePayload`: the two external functions of the closure layer;
* `GeneratedRuntime.ExcludesClosuresOn base`: `base` has no transition for them;
* `GeneratedRuntime.externalsFunctional_closures`: under `ExcludesOn base` and
  `ExcludesClosuresOn base`, the calls of `Payload` and of `ClosurePayload` in
  `clightModel program' (GeneratedRuntime base program ids)` are functional
  (`ClightSemantics.ExternalsFunctional`), the premise of total correctness
  (`totalCorrect_of_externalCallsClosed_values`) for a body that allocates closures;
* `EndToEnd.excludesClosuresOn_empty`, `EndToEnd.externalsFunctional_dispatcher_closures`: the
  instance of `ExcludesClosuresOn` at `Runtime.Interface.empty`, the base of
  `EndToEnd.dispatcher`, and the functional calls of the dispatcher (the dispatcher's
  `EndToEnd.closureRuntimeIncludes_dispatcher` makes both closure calls executable there).

`GeneratedRuntime.externalsFunctional` keeps its statement (under `ExcludesOn base` only, at
`Payload`): the theorem here takes the extra premise only for the extra functions.

The saturating cases of `lean_apply_n` at every fixed arity (`src/runtime/apply.cpp`, the rules
`exclusive` and `shared` of `ClosureApplicationRuntimeLayer.Call`), whose callee runs inside the
program:

* `ClightSemantics.ExternalCallsState.steps_returning_unique`: two runs that return to `stop`
  from a state of `ExternalCallsState` with the bottom `stop` have the same traces, value and
  memory, when the functions and externals are closed under calls and the externals are
  functional (a fact of the Clight semantics, every model);
* `ClosureApplicationRuntimeLayer.FixedIncrements.functional`: the increments of the fixed
  arguments in the shared case are a function of the memory;
* `ClosureApplicationRuntimeLayer.Call.functional`: two calls of the rules on the same arguments
  and memory have the same trace, result and final memory, when the internal functions of
  `program` of the callee type are in a set `S` closed under calls in `clightModel program base`
  (the count read at byte 0 of the closure block is 1 in the exclusive rule and not 1 in the
  shared one, so the two rules never both apply);
* `ClosureApplicationRuntimeLayer.externalsFunctional_extend`: `ExternalsFunctional` over `base`
  extends to `ClosureApplicationRuntimeLayer.extend program base` at every `lean_apply_n`
  (`ClosureApplicationRuntimeLayer.ApplyPayload`), when `base` has no rule for them;
* `GeneratedRuntime.apply_not_call`, `GeneratedRuntime.externalsFunctional_application`: no
  layer of the generated runtime answers `lean_apply_n`, so the payload, closure and application
  calls are functional over `ClosureApplicationRuntimeLayer.extend program (GeneratedRuntime base
  program ids)`;
* `EndToEnd.externalsFunctional_applyDispatcher`: the same over the dispatcher.

The rules are stratified (a callee runs in `clightModel program base`, which has no rule for
`lean_apply_n`).

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

variable {model : Model} {functionEntry : FunctionEntry model} {S : Clight.Function → Prop}
  {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}

/-- **Runs that return to `stop` are functional.** When `S` and `E` are closed under calls
(`ExternalCallsClosed`) and the calls of `E` are functional, two runs from a state of
`ExternalCallsState` with the bottom `stop` that both return to `stop` have the same traces,
returned value and final memory: each step is unique (`ExternalCallsState.step_unique`), the
states stay in `ExternalCallsState` (`ExternalCallsState.step`), and a state that returns to
`stop` has no step (a fact of the Clight semantics, no compilation claim). -/
theorem ExternalCallsState.steps_returning_unique (hmodel : StepFunctional model functionEntry)
    (closed : ExternalCallsClosed model functionEntry S E callee)
    (functional : ExternalsFunctional model E) {state : State model}
    {traces traces' : List model.Trace} {value value' : model.Value}
    {memory memory' : model.Memory}
    (h : ExternalCallsState functionEntry S E callee .stop state)
    (steps : Steps model functionEntry state traces (.returning value .stop memory))
    (steps' : Steps model functionEntry state traces' (.returning value' .stop memory')) :
    traces = traces' ∧ value = value' ∧ memory = memory' := by
  suffices ∀ {state traces target}, Steps model functionEntry state traces target →
      ExternalCallsState functionEntry S E callee .stop state →
      target = .returning value .stop memory →
      ∀ {traces'}, Steps model functionEntry state traces' (.returning value' .stop memory') →
        traces = traces' ∧ value = value' ∧ memory = memory' from
    this steps h rfl steps'
  intro state traces target steps
  induction steps with
  | refl =>
    intro _ htarget traces' steps'
    subst htarget
    cases steps' with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | cons hstep _ => exact absurd hstep Step.not_returning_stop
  | @cons source _ _ _ _ hstep _ ih =>
    intro h htarget traces' steps'
    cases steps' with
    | refl => exact absurd hstep Step.not_returning_stop
    | cons hstep' rest' =>
      obtain ⟨rfl, rfl⟩ := h.step_unique hmodel functional hstep hstep'
      have hne : ∀ value memory, source ≠ .returning value .stop memory := by
        rintro value memory rfl
        exact Step.not_returning_stop hstep
      obtain ⟨rfl, hvalue, hmemory⟩ :=
        ih (h.step (bottom := .stop) closed trivial hne hstep) htarget rest'
      exact ⟨rfl, hvalue, hmemory⟩

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- `lean_apply_n` at the literal arity `value` (`n = value`), the arity bounds by `decide`. -/
private abbrev applyAt (value : Nat) (positive : 0 < value := by decide)
    (bounded : value ≤ RuntimeHeaderClight.closureMaxArgs := by decide) :
    Clight.ExternalFunction :=
  ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context
    ⟨value, positive, bounded⟩

/-- The externals `lean_apply_n` at the fixed arities are those at the literal arities 1 to 16
(`ClosureApplicationRuntimeLayer.arity_cases`), whose emitted names `decide` compares. -/
private theorem applyPayload_cases {external : Clight.ExternalFunction}
    (payload : ClosureApplicationRuntimeLayer.ApplyPayload external) :
    external = applyAt 1 ∨ external = applyAt 2 ∨ external = applyAt 3 ∨ external = applyAt 4 ∨
      external = applyAt 5 ∨ external = applyAt 6 ∨ external = applyAt 7 ∨ external = applyAt 8 ∨
      external = applyAt 9 ∨ external = applyAt 10 ∨ external = applyAt 11 ∨ external = applyAt 12 ∨
      external = applyAt 13 ∨ external = applyAt 14 ∨ external = applyAt 15 ∨
      external = applyAt 16 := by
  obtain ⟨⟨value, positive, bounded⟩, rfl⟩ := payload
  have cases := ClosureApplicationRuntimeLayer.arity_cases ⟨value, positive, bounded⟩
  dsimp only at cases
  rcases cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr <| .inl rfl
  · exact .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inr <| .inr <| .inl rfl
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inr <| .inr <| .inr <| rfl

/-- Split an `ApplyPayload` premise into the sixteen literal arities (`applyPayload_cases`). -/
local macro "apply_payload_cases " payload:term : tactic =>
  `(tactic| rcases applyPayload_cases $payload with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)

/-- Close a goal that equates a closure external with another runtime external of a different
emitted name (for `lean_apply_n` at a literal arity, `decide` compares the names). -/
local macro "distinct_closure_externals" : tactic =>
  `(tactic| simp_all (config := { decide := true }) [ToClight.externalFunction_eq,
      ConstructorAllocation.external,
      ObjectSet.setterExternal, ScalarBoxing.boxExternal,
      AdaptedHeader.isScalar, ScalarSetRuntimeLayer.scalarExternal,
      ScalarSetRuntimeLayer.usizeExternal, ScalarSetRuntimeLayer.setTagExternal,
      RefCountRuntimeLayer.unaryExternal, RefCountRuntimeLayer.countedExternal,
      RefCountRuntimeLayer.knownExternal,
      ObjectSetHeaderClight.setterName, Correspondence.ScalarFieldType.update,
      Correspondence.ScalarBoxingType.boxOperation,
      Correspondence.ScalarBoxingType.supported,
      Correspondence.SupportedType.boxOperation,
      AllocatingBoxedScalar.boxingType,
      ClosureRuntimeLayer.allocationExternal, ClosureRuntimeLayer.setterExternal,
      PartialApplicationHeaderClight.allocationName, PartialApplicationHeaderClight.setterName,
      ClosureApplicationRuntimeLayer.applyExternal, ClosureApplicationRuntimeLayer.applyOneArity,
      applyAt,
      ClosureApplicationHeaderClight.fixedSpec, RuntimeHeaderClight.closureApplySmallSpec,
      show Nat.repr 1 = "1" from rfl])

/-- **The closure calls are functional.** Two transitions of `lean_alloc_closure` or
`lean_closure_set` on the same external function, arguments and memory have the same trace,
result and final memory: the allocation returns `memory.nextBlock` and its memory is the function
`closureAllocationMemory` of the function pointer, the arity and the fixed count, which it reads
from `UInt32` arguments below `UInt32.size` (`arity < UInt32.size`, `numFixed < arity`); the setter
stores at the block and index of its arguments, the index below `numFixed < 2 ^ 16` (a
runtime-model fact, no compilation claim). -/
theorem ClosureRuntimeLayer.Call.functional {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace trace' : base.Trace} {result result' : Value} {finalMemory finalMemory' : Memory.State}
    (h : ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory)
    (h' : ClosureRuntimeLayer.Call base external arguments memory trace' result' finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  cases h with
  | allocation _ numFixedFit arityFit external_eq arguments_eq trace_eq result_eq transition =>
    cases h' with
    | allocation _ numFixedFit' arityFit' _ arguments_eq' trace_eq' result_eq' transition' =>
      subst arguments_eq trace_eq trace_eq' result_eq result_eq'
      simp only [constructorNaturalValue, List.cons.injEq, Value.int.injEq, and_true]
        at arguments_eq'
      obtain ⟨rfl, harity, hfixed⟩ := arguments_eq'
      cases RefCountRuntimeLayer.ofNat_inj_of_lt arityFit arityFit' harity
      cases RefCountRuntimeLayer.ofNat_inj_of_lt (Nat.lt_trans numFixedFit arityFit)
        (Nat.lt_trans numFixedFit' arityFit') hfixed
      exact ⟨rfl, rfl, Option.some.inj (transition.symm.trans transition')⟩
    | setter _ _ external_eq' => subst external_eq; distinct_closure_externals
  | setter indexFit numFixedFit external_eq arguments_eq trace_eq result_eq =>
    cases h' with
    | allocation _ _ _ external_eq' => subst external_eq; distinct_closure_externals
    | setter indexFit' numFixedFit' _ arguments_eq' trace_eq' result_eq' _ _ _ store' =>
      subst arguments_eq trace_eq trace_eq' result_eq result_eq'
      simp only [constructorNaturalValue, List.cons.injEq, Value.pointer.injEq,
        Value.int.injEq, and_true] at arguments_eq'
      obtain ⟨rfl, hindex, rfl⟩ := arguments_eq'
      have bound : ∀ {i n : Nat}, i < n → n < 2 ^ 16 → i < UInt32.size :=
        fun hi hn => Nat.lt_trans (Nat.lt_trans hi hn) (by decide)
      cases RefCountRuntimeLayer.ofNat_inj_of_lt (bound indexFit numFixedFit)
        (bound indexFit' numFixedFit') hindex
      exact ⟨rfl, rfl, Option.some.inj (‹_ = some _›.symm.trans store')⟩

section Application

variable {program : CheckedProgram} {base : Runtime.Interface} {S : Clight.Function → Prop}
  {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}

/-- The increments of the fixed arguments of a shared closure are a function of the memory
(`RefCountRuntimeLayer.IncrementMemory.functional` for each object; a runtime-model fact, no claim
level). -/
theorem ClosureApplicationRuntimeLayer.FixedIncrements.functional {memory : Memory.State}
    {fixed : List Value} {finalMemory finalMemory' : Memory.State}
    (h : ClosureApplicationRuntimeLayer.FixedIncrements memory fixed finalMemory)
    (h' : ClosureApplicationRuntimeLayer.FixedIncrements memory fixed finalMemory') :
    finalMemory = finalMemory' := by
  induction h generalizing finalMemory' with
  | nil => cases h'; rfl
  | scalar _ _ ih => cases h' with | scalar _ tail' => exact ih tail'
  | object increment _ ih =>
    cases h' with
    | object increment' tail' =>
      cases RefCountRuntimeLayer.IncrementMemory.functional increment increment'
      exact ih tail'

/-- The fixed count of a callee is determined by its function type (`calleeFunctionType`). -/
theorem fixedCount_eq_of_calleeType {fixedCount fixedCount' applied : Nat}
    {function : Clight.Function}
    (type : ClightSemantics.functionType function =
      ClosureApplicationRuntimeLayer.calleeFunctionType (fixedCount + applied))
    (type' : ClightSemantics.functionType function =
      ClosureApplicationRuntimeLayer.calleeFunctionType (fixedCount' + applied)) :
    fixedCount = fixedCount' := by
  have count := congrArg (fun type : Clight.CType => match type with
    | .function parameters _ _ => parameters.length
    | _ => 0) (type.symm.trans type')
  simpa only [ClosureApplicationRuntimeLayer.calleeFunctionType, List.length_replicate,
    Nat.add_right_cancel_iff] using count

/-- **The calls of `lean_apply_n` are functional.** Two calls of the rules of
`ClosureApplicationRuntimeLayer.Call program base` on the same external function, arguments and
memory have the same trace, result and final memory, at every fixed arity, when the internal
functions of `program` of the callee type (`calleeFunctionType`) are in `S`, `S` and `E` are closed
under calls in `clightModel program base` and the calls of `E` there are functional: the arguments
give the applied values, hence the arity of both calls, the count of the closure block selects one
rule (1 for `exclusive`, any other count for `shared`), both calls read the same
callee and arguments from the closure block, the increments of the shared rule are a function
(`FixedIncrements.functional`), the free of the closure block and `lean_dec_ref`
(`DecRefRuntimeLayer.Release.functional`) are functions, and the callee's runs from its calling
state to `stop` agree (`ClightSemantics.ExternalCallsState.steps_returning_unique`; a runtime-model
fact, no compilation claim). -/
theorem ClosureApplicationRuntimeLayer.Call.functional
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program base)
      (Laws.Clight1FunctionEntry program base) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program base) E)
    (callees : ∀ {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program base).findFunction value = some (.internal function) →
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arity → S function)
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace trace' : base.Trace} {result result' : Value} {finalMemory finalMemory' : Memory.State}
    (h : ClosureApplicationRuntimeLayer.Call program base external arguments memory trace result
      finalMemory)
    (h' : ClosureApplicationRuntimeLayer.Call program base external arguments memory trace'
      result' finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  cases h with
  | exclusive _ arguments_eq length_eq call release lookup type run _ trace_eq =>
    obtain ⟨_, block, fixed, rfl, countRead, -, -, -, read, loads, rfl⟩ := call
    cases h' with
    | exclusive _ arguments_eq' length_eq' call' release' lookup' type' run' _ trace_eq' =>
      subst arguments_eq trace_eq trace_eq'
      simp only [List.cons.injEq] at arguments_eq'
      obtain ⟨rfl, rfl⟩ := arguments_eq'
      obtain ⟨_, block', fixed', closure_eq, -, -, -, -, read', loads', rfl⟩ := call'
      cases closure_eq
      cases read.symm.trans read'
      cases lookup.symm.trans lookup'
      rw [← length_eq] at type
      rw [← length_eq'] at type'
      cases fixedCount_eq_of_calleeType type type'
      cases loads.symm.trans loads'
      obtain ⟨_, freedBlock, freed⟩ := release
      obtain ⟨_, freedBlock', freed'⟩ := release'
      cases freedBlock
      cases freedBlock'
      cases freed.symm.trans freed'
      obtain ⟨-, rfl, rfl⟩ := ClightSemantics.ExternalCallsState.steps_returning_unique
        (Laws.stepFunctional program base) closed functional
        (.internal (.calling (callees lookup type)
          (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial)))
        run run'
      exact ⟨rfl, rfl, rfl⟩
    | shared _ arguments_eq' _ _ countRead' notExclusive' =>
      subst arguments_eq
      simp only [List.cons.injEq, Value.pointer.injEq, and_true] at arguments_eq'
      obtain ⟨⟨rfl, -⟩, rfl⟩ := arguments_eq'
      cases countRead.symm.trans countRead'
      exact absurd rfl notExclusive'
  | shared _ arguments_eq length_eq _ countRead notExclusive _ _ _ read loads increments release
      lookup type run _ trace_eq =>
    cases h' with
    | exclusive _ arguments_eq' _ call' =>
      subst arguments_eq
      simp only [List.cons.injEq] at arguments_eq'
      obtain ⟨rfl, rfl⟩ := arguments_eq'
      obtain ⟨_, block', fixed', closure_eq, countRead', -⟩ := call'
      cases closure_eq
      cases countRead.symm.trans countRead'
      exact absurd rfl notExclusive
    | shared _ arguments_eq' length_eq' _ _ _ _ _ _ read' loads' increments' release' lookup'
        type' run' _ trace_eq' =>
      subst arguments_eq trace_eq trace_eq'
      simp only [List.cons.injEq, Value.pointer.injEq, and_true] at arguments_eq'
      obtain ⟨⟨rfl, -⟩, rfl⟩ := arguments_eq'
      cases read.symm.trans read'
      cases lookup.symm.trans lookup'
      rw [← length_eq] at type
      rw [← length_eq'] at type'
      cases fixedCount_eq_of_calleeType type type'
      cases loads.symm.trans loads'
      cases ClosureApplicationRuntimeLayer.FixedIncrements.functional increments increments'
      cases DecRefRuntimeLayer.Release.functional release release'
      obtain ⟨-, rfl, rfl⟩ := ClightSemantics.ExternalCallsState.steps_returning_unique
        (Laws.stepFunctional program base) closed functional
        (.internal (.calling (callees lookup type)
          (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial)))
        run run'
      exact ⟨rfl, rfl, rfl⟩

/-- **The calls of `extend program base` are functional at `lean_apply_n`.** When the calls of
`E'` are functional in `clightModel program' base` and `base` has no transition for
`lean_apply_n` at any fixed arity (`ApplyPayload`), the calls of `E'` and of every `lean_apply_n`
are functional in
`clightModel program' (ClosureApplicationRuntimeLayer.extend program base)`, under the premises of
`ClosureApplicationRuntimeLayer.Call.functional` for the callees (a runtime-model fact, no claim
level). -/
theorem ClosureApplicationRuntimeLayer.externalsFunctional_extend {program' : CheckedProgram}
    {E' : Clight.ExternalFunction → Prop}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program base)
      (Laws.Clight1FunctionEntry program base) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program base) E)
    (callees : ∀ {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program base).findFunction value = some (.internal function) →
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arity → S function)
    (baseFunctional : ClightSemantics.ExternalsFunctional (clightModel program' base) E')
    (excluded : ∀ {external : Clight.ExternalFunction} {arguments : List Value}
      {memory : Memory.State} {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      ClosureApplicationRuntimeLayer.ApplyPayload external →
        ¬ base.externalCall external arguments memory trace result finalMemory) :
    ClightSemantics.ExternalsFunctional
      (clightModel program' (ClosureApplicationRuntimeLayer.extend program base))
      (fun external => E' external ∨ ClosureApplicationRuntimeLayer.ApplyPayload external) := by
  intro external arguments memory trace trace' result result' finalMemory finalMemory'
    payload h h'
  rcases h with h | h <;> rcases h' with h' | h'
  · rcases payload with payload | payload
    · exact baseFunctional payload h h'
    · exact (excluded payload h).elim
  · exact (excluded h'.payload h).elim
  · exact (excluded h.payload h').elim
  · exact ClosureApplicationRuntimeLayer.Call.functional closed functional callees h h'

end Application

namespace GeneratedRuntime

/-- The external functions of the closure layer of the generated runtime: `lean_alloc_closure`
and `lean_closure_set` (a definition of the runtime model, no compilation claim). -/
def ClosurePayload (external : Clight.ExternalFunction) : Prop :=
  external = ClosureRuntimeLayer.allocationExternal LP64ClightContext.context ∨
    external = ClosureRuntimeLayer.setterExternal LP64ClightContext.context

/-- The base `base` of a generated runtime has no transition for `lean_alloc_closure` or
`lean_closure_set` (`ClosurePayload`). -/
structure ExcludesClosuresOn (base : Runtime.Interface) : Prop where
  /-- No call of a closure external is a transition of `base`. -/
  excluded :
    ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
      {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      ClosurePayload external →
        ¬ base.externalCall external arguments memory trace result finalMemory

variable {base : Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {external : Clight.ExternalFunction}
  {arguments : List Value} {memory finalMemory : Memory.State} {trace : base.Trace}
  {result : Value}

/-- A closure external or `lean_apply_n` at a fixed arity: the external functions that no data
layer answers. -/
private abbrev RuntimeOnly (external : Clight.ExternalFunction) : Prop :=
  ClosurePayload external ∨ ClosureApplicationRuntimeLayer.ApplyPayload external

/-- The externals of `RuntimeOnly`, literally: the two closure externals and `lean_apply_n` at the
literal arities 1 to 16 (`applyPayload_cases`). -/
private theorem runtimeOnly_cases (payload : RuntimeOnly external) :
    external = ClosureRuntimeLayer.allocationExternal LP64ClightContext.context ∨
      external = ClosureRuntimeLayer.setterExternal LP64ClightContext.context ∨
      external = applyAt 1 ∨ external = applyAt 2 ∨ external = applyAt 3 ∨ external = applyAt 4 ∨
      external = applyAt 5 ∨ external = applyAt 6 ∨ external = applyAt 7 ∨ external = applyAt 8 ∨
      external = applyAt 9 ∨ external = applyAt 10 ∨ external = applyAt 11 ∨ external = applyAt 12 ∨
      external = applyAt 13 ∨ external = applyAt 14 ∨ external = applyAt 15 ∨
      external = applyAt 16 := by
  rcases payload with (rfl | rfl) | payload
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (applyPayload_cases payload))

/-- Split a `RuntimeOnly` premise into its eighteen literal externals (`runtimeOnly_cases`). -/
local macro "runtime_only_cases " payload:term : tactic =>
  `(tactic| rcases runtimeOnly_cases $payload with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl)

section DataLayers

variable {runtime : Runtime.Interface} {t : runtime.Trace}

/-- No constructor call is a call of a closure external or of `lean_apply_n`. -/
private theorem constructor_not_closure (payload : RuntimeOnly external)
    (call : ConstructorRuntimeLayer.Call runtime program ids external arguments memory t result
      finalMemory) : False := by
  runtime_only_cases payload <;> cases call <;> distinct_closure_externals

/-- No scalar boxing is a call of a closure external or of `lean_apply_n`. -/
private theorem scalarBoxing_not_closure (payload : RuntimeOnly external)
    (call : ScalarBoxingRuntimeLayer.Call runtime external arguments memory t result
      finalMemory) : False := by
  runtime_only_cases payload <;>
    (cases call
     · distinct_closure_externals
     · cases ‹AllocatingBoxedScalar› <;> distinct_closure_externals)

/-- No scalar test is a call of a closure external or of `lean_apply_n`. -/
private theorem isScalar_not_closure (payload : RuntimeOnly external)
    (call : IsScalarRuntimeLayer.Call runtime external arguments memory t result finalMemory) :
    False := by
  have : external = AdaptedHeader.isScalar := by cases call <;> rfl
  runtime_only_cases payload <;> distinct_closure_externals

/-- No scalar setter is a call of a closure external or of `lean_apply_n`. -/
private theorem scalarSet_not_closure (payload : RuntimeOnly external)
    (call : ScalarSetRuntimeLayer.Call runtime program external arguments memory t result
      finalMemory) : False := by
  runtime_only_cases payload <;>
    (cases call
     · cases ‹Correspondence.ScalarFieldType› <;> distinct_closure_externals
     all_goals distinct_closure_externals)

/-- No reference-count call is a call of a closure external or of `lean_apply_n`. -/
private theorem refCount_not_closure (payload : RuntimeOnly external)
    (call : RefCountRuntimeLayer.Call runtime external arguments memory t result finalMemory) :
    False := by
  have := call.payload
  unfold RefCountRuntimeLayer.Payload at this
  runtime_only_cases payload <;> distinct_closure_externals

end DataLayers

/-- A call of a closure external in the generated runtime is a call of the closure layer, when
`base` has no transition for it: no data layer has a rule for `lean_alloc_closure` or
`lean_closure_set`. -/
private theorem closure_call (excludes : ExcludesClosuresOn base)
    (payload : ClosurePayload external)
    (call :
      (GeneratedRuntime base program ids).externalCall external arguments memory trace result
        finalMemory) :
    ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory := by
  rcases call with (((((call | call) | call) | call) | call) | call) | call
  · exact absurd call (excludes.excluded payload)
  · exact call
  · exact (constructor_not_closure (.inl payload) call).elim
  · exact (scalarBoxing_not_closure (.inl payload) call).elim
  · exact (isScalar_not_closure (.inl payload) call).elim
  · exact (scalarSet_not_closure (.inl payload) call).elim
  · exact (refCount_not_closure (.inl payload) call).elim

/-- **The payload and closure calls of the generated runtime are functional.** In
`clightModel program' (GeneratedRuntime base program ids)`, two calls of an external function of
`Payload` or of `ClosurePayload` (`lean_alloc_closure`, `lean_closure_set`) on the same arguments
and memory have the same trace, result and final memory, when `base` has no transition for either
(`ExcludesOn`, `ExcludesClosuresOn`): the `ExternalsFunctional` premise of total correctness for a body
that allocates closures (a runtime-model fact, no compilation claim). -/
theorem externalsFunctional_closures {program' : CheckedProgram} (excludes : ExcludesOn base)
    (closures : ExcludesClosuresOn base) :
    ClightSemantics.ExternalsFunctional (clightModel program' (GeneratedRuntime base program ids))
      (fun external => Payload external ∨ ClosurePayload external) := by
  intro external arguments memory trace trace' result result' finalMemory finalMemory'
    payload h h'
  rcases payload with payload | payload
  · exact externalsFunctional (program' := program') excludes payload h h'
  · exact ClosureRuntimeLayer.Call.functional (base := base)
      (closure_call (base := base) (program := program) (ids := ids) closures payload h)
      (closure_call (base := base) (program := program) (ids := ids) closures payload h')

/-- No call of the generated runtime is a call of `lean_apply_n` at a fixed arity, when `base` has
none: no data layer and not the closure layer has a rule for it (a runtime-model fact, no claim
level). -/
theorem apply_not_call
    (application : ∀ {external : Clight.ExternalFunction} {arguments : List Value}
      {memory : Memory.State} {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      ClosureApplicationRuntimeLayer.ApplyPayload external →
        ¬ base.externalCall external arguments memory trace result finalMemory)
    (payload : ClosureApplicationRuntimeLayer.ApplyPayload external) :
    ¬ (GeneratedRuntime base program ids).externalCall external arguments memory trace result
      finalMemory := by
  intro call
  rcases call with (((((call | call) | call) | call) | call) | call) | call
  · exact application payload call
  · apply_payload_cases payload <;> cases call <;> distinct_closure_externals
  · exact constructor_not_closure (.inr payload) call
  · exact scalarBoxing_not_closure (.inr payload) call
  · exact isScalar_not_closure (.inr payload) call
  · exact scalarSet_not_closure (.inr payload) call
  · exact refCount_not_closure (.inr payload) call

/-- **The payload, closure and application calls are functional.** In
`clightModel program' (ClosureApplicationRuntimeLayer.extend program (GeneratedRuntime base
program ids))`, two calls of an external function of `Payload`, of `ClosurePayload` or of
`lean_apply_n` at a fixed arity on the same arguments and memory have the same trace, result and
final memory, when `base` has no transition for any of them and the callees of `lean_apply_n`
satisfy the premises of `ClosureApplicationRuntimeLayer.Call.functional` (a runtime-model fact, no
claim level). -/
theorem externalsFunctional_application {program' : CheckedProgram}
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool} (excludes : ExcludesOn base)
    (closures : ExcludesClosuresOn base)
    (application : ∀ {external : Clight.ExternalFunction} {arguments : List Value}
      {memory : Memory.State} {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      ClosureApplicationRuntimeLayer.ApplyPayload external →
        ¬ base.externalCall external arguments memory trace result finalMemory)
    (closed : ClightSemantics.ExternalCallsClosed
      (clightModel program (GeneratedRuntime base program ids))
      (Laws.Clight1FunctionEntry program (GeneratedRuntime base program ids)) S E callee)
    (functional : ClightSemantics.ExternalsFunctional
      (clightModel program (GeneratedRuntime base program ids)) E)
    (callees : ∀ {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program (GeneratedRuntime base program ids)).findFunction value =
          some (.internal function) →
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arity → S function) :
    ClightSemantics.ExternalsFunctional
      (clightModel program'
        (ClosureApplicationRuntimeLayer.extend program (GeneratedRuntime base program ids)))
      (fun external => (Payload external ∨ ClosurePayload external) ∨
        ClosureApplicationRuntimeLayer.ApplyPayload external) :=
  ClosureApplicationRuntimeLayer.externalsFunctional_extend closed functional callees
    (externalsFunctional_closures excludes closures)
    (apply_not_call (base := base) (program := program) (ids := ids) application)

end GeneratedRuntime

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The empty interface, the base of `dispatcher`, has no transition for a closure external. -/
theorem excludesClosuresOn_empty : GeneratedRuntime.ExcludesClosuresOn Runtime.Interface.empty :=
  ⟨fun _ call => call⟩

/-- **The payload and closure calls of the dispatcher are functional.** In
`clightModel program' (dispatcher program)`, two calls of an external function of
`GeneratedRuntime.Payload` or of `GeneratedRuntime.ClosurePayload` (`lean_alloc_closure`,
`lean_closure_set`) on the same arguments and memory have the same trace, result and final memory:
the `ExternalsFunctional` premise of total correctness for a body that allocates closures (a runtime-model
fact, no compilation claim). -/
theorem externalsFunctional_dispatcher_closures (program' program : CheckedProgram) :
    ClightSemantics.ExternalsFunctional (clightModel program' (dispatcher program))
      (fun external =>
        GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) :=
  GeneratedRuntime.externalsFunctional_closures excludesOn_empty excludesClosuresOn_empty

/-- **The payload, closure and application calls over the dispatcher are functional.** In
`clightModel program' (ClosureApplicationRuntimeLayer.extend program (dispatcher program))`, two
calls of an external function of `GeneratedRuntime.Payload`, of `GeneratedRuntime.ClosurePayload`
or of `lean_apply_n` at a fixed arity on the same arguments and memory have the same trace, result
and final memory, when the callees of `lean_apply_n` (the internal functions of `program` of a type
`calleeFunctionType`) are in a set `S` closed under calls into itself and into the payload and
closure externals in `clightModel program (dispatcher program)` (a runtime-model fact, no claim
level). -/
theorem externalsFunctional_applyDispatcher (program' program : CheckedProgram)
    {S : Clight.Function → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program (dispatcher program))
      (Laws.Clight1FunctionEntry program (dispatcher program)) S
      (fun external =>
        GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) callee)
    (callees : ∀ {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program (dispatcher program)).findFunction value =
          some (.internal function) →
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arity → S function) :
    ClightSemantics.ExternalsFunctional
      (clightModel program' (ClosureApplicationRuntimeLayer.extend program (dispatcher program)))
      (fun external =>
        (GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) ∨
          ClosureApplicationRuntimeLayer.ApplyPayload external) :=
  GeneratedRuntime.externalsFunctional_application excludesOn_empty excludesClosuresOn_empty
    (fun _ call => call) closed (externalsFunctional_dispatcher_closures program program) callees

end CertiLean.EndToEnd
