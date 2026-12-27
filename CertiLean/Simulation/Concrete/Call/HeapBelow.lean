/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Module

/-!
# Executions keep the heap below its next address

* `bindParams_invariant`, `Exec.invariant`: a state predicate that every write, let evaluation,
  store, count step and deletion of a runtime model keeps holds after binding parameters, and
  after every terminating execution of every code from a state where it holds (by induction on
  `Exec`; join points and jumps included).
* `Exec.heapBelowNext`: its instance at `State.HeapBelowNext` in the source model
  `Source.Model.prims.withPartialApply globals` with any call relation whose calls keep the heap
  below its next address.
* `closeCallsAt_heapBelowNextWith`: every call of the closed model of a module over the modeled
  externs with their calls replaced by a relation whose calls keep the heap below its next address
  keeps it.
* `closeCallsAt_heapBelowNext`: its instance at the modeled externs: every call of the closed model
  `Source.Model.prims.closeCallsAt globals P` of a module `P` keeps the heap below its next
  address, by `Source.closedCall_induction`: an extern by `Source.Model.Prim.frame`, a body of
  `P` by `Exec.heapBelowNext`. It is the call premise `callBelow` of
  `LocalsRunReady.persistent` for the closed model.

All results hold for every program, module, code and run.
-/

@[expose] public section

namespace CertiLean

open Lean.Compiler.LCNF

/-- A state predicate that every write keeps holds after binding parameters. -/
theorem bindParams_invariant {rt : RuntimeModel} (Q : rt.State → Prop)
    (write : ∀ state fvarId value, Q state → Q (rt.write state fvarId value)) :
    ∀ {params : List (Param .impure)} {values : List rt.Value} {state state' : rt.State},
      bindParams rt params values state = some state' → Q state → Q state'
  | [], [], _, _, bound, holds => by
    simp only [bindParams, Option.some.injEq] at bound
    subst bound
    exact holds
  | _ :: _, _ :: _, _, _, bound, holds => by
    simp only [bindParams] at bound
    exact bindParams_invariant Q write bound (write _ _ _ holds)
  | [], _ :: _, _, _, bound, _ => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound, _ => by simp [bindParams] at bound

/-- A state predicate that every write, let evaluation, store, count step and deletion of the
runtime model keeps holds after every terminating execution of every code from a state where it
holds. -/
theorem Exec.invariant {rt : RuntimeModel} (Q : rt.State → Prop)
    (write : ∀ state fvarId value, Q state → Q (rt.write state fvarId value))
    (evalLet : ∀ {state type value state' result},
      EvalLet rt state type value state' result → Q state → Q state')
    (objectSet : ∀ {object index value state state'},
      rt.objectSet object index value state state' → Q state → Q state')
    (usizeSet : ∀ {object index value state state'},
      rt.usizeSet object index value state state' → Q state → Q state')
    (scalarSet : ∀ {object index offset value type state state'},
      rt.scalarSet object index offset value type state state' → Q state → Q state')
    (setTag : ∀ {object tag state state'}, rt.setTag object tag state state' → Q state → Q state')
    (increment : ∀ {value count check persistent state state'},
      rt.increment value count check persistent state state' → Q state → Q state')
    (decrement : ∀ {value count check persistent objects state state'},
      rt.decrement value count check persistent objects state state' → Q state → Q state')
    (delete : ∀ {value state state'}, rt.delete value state state' → Q state → Q state')
    {joins : JoinEnv} {state finalState : rt.State} {code : Code .impure} {result : rt.Value}
    (execution : Exec rt joins state code (.returned result finalState)) (holds : Q state) :
    Q finalState := by
  suffices ∀ {joins state code outcome}, Exec rt joins state code outcome → Q state →
      outcome = .returned result finalState → Q finalState from this execution holds rfl
  intro _ _ _ _ execution
  induction execution with
  | letStep evaluation _ induction =>
    exact fun holds => induction (write _ _ _ (evalLet evaluation holds))
  | joinPoint _ induction => exact induction
  | jump _ _ bound _ induction =>
    exact fun holds => induction (bindParams_invariant Q write bound holds)
  | cases _ _ _ _ induction => exact induction
  | «return» => intro holds outcome_eq; cases outcome_eq; exact holds
  | unreachable => intro _ outcome_eq; cases outcome_eq
  | objectSet _ _ step _ induction => exact fun holds => induction (objectSet step holds)
  | usizeSet _ _ step _ induction => exact fun holds => induction (usizeSet step holds)
  | scalarSet _ _ step _ induction => exact fun holds => induction (scalarSet step holds)
  | setTag _ step _ induction => exact fun holds => induction (setTag step holds)
  | increment _ step _ induction => exact fun holds => induction (increment step holds)
  | decrement _ step _ induction => exact fun holds => induction (decrement step holds)
  | delete _ step _ induction => exact fun holds => induction (delete step holds)

/-- Every terminating execution in the source model, with any call relation whose calls keep the
heap below its next address, keeps the heap below its next address. -/
theorem Exec.heapBelowNext {globals : GlobalInfo}
    {calls : Source.CallRel (Runtime.model (Source.Model.prims.withPartialApply globals))}
    (callBelow : ∀ {name values} {state finalState : Runtime.State} {result},
      calls name values state finalState result → state.HeapBelowNext → finalState.HeapBelowNext)
    {joins : JoinEnv} {state finalState : Runtime.State} {code : Code .impure}
    {result : Runtime.Value}
    (execution : Exec (Source.withCall (Runtime.model (Source.Model.prims.withPartialApply globals))
      calls) joins state code (.returned result finalState))
    (below : state.HeapBelowNext) : finalState.HeapBelowNext := by
  have fields : ∀ {address start count} {state state' : Runtime.State},
      Runtime.ConstructorReleaseFields address start count state state' →
        state.HeapBelowNext → state'.HeapBelowNext := by
    intro _ _ _ _ _ release
    induction release with
    | zero => exact id
    | succ field _ induction => exact fun below => induction (field.preserves_heapBelowNext below)
  refine Exec.invariant (fun state : Runtime.State => state.HeapBelowNext)
    (fun _ _ _ below => below)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ execution below
  · intro _ _ _ _ _ evaluation below
    cases evaluation with
    | literal step =>
      cases step <;> first | exact below | exact Runtime.State.allocate_heapBelowNext _ _ below
    | erased => exact below
    | closureApply _ _ step => exact nomatch step
    | constructor _ step =>
      change Runtime.ConstructorAllocation _ _ _ _ _ at step
      unfold Runtime.ConstructorAllocation at step
      split at step
      · obtain ⟨rfl, _⟩ := step
        exact below
      · have allocated := congrArg Prod.fst step
        simp only at allocated
        subst allocated
        exact Runtime.State.allocate_heapBelowNext _ _ below
    | objectProjection _ step =>
      obtain rfl := step.preservesState
      exact below
    | usizeProjection _ step => cases step; exact below
    | scalarProjection _ step => cases step; exact below
    | fullApply _ step => exact callBelow step below
    | partialApply _ step =>
      obtain ⟨_, _, _, _, rfl, _⟩ := Runtime.closurePartialApply_iff.mp step
      exact Runtime.State.allocate_heapBelowNext _ _ below
    | reset _ step => exact nomatch step
    | reuse _ _ step => exact nomatch step
    | box _ step =>
      cases step <;> first | exact below | exact Runtime.State.allocate_heapBelowNext _ _ below
    | unbox _ step => cases step <;> exact below
    | isShared _ step => cases step; exact below
  · intro _ _ _ _ _ step below
    cases step with
    | constructor lookup => exact Runtime.State.replaceObject_heapBelowNext _ _ _ _ below lookup
  · intro _ _ _ _ _ step below
    cases step with
    | constructor lookup => exact Runtime.State.replaceObject_heapBelowNext _ _ _ _ below lookup
  · intro _ _ _ _ _ _ _ step below
    cases step with
    | constructor lookup => exact Runtime.State.replaceObject_heapBelowNext _ _ _ _ below lookup
  · intro _ _ _ _ step below
    cases step with
    | constructor lookup => exact Runtime.State.replaceObject_heapBelowNext _ _ _ _ below lookup
  · intro _ _ _ _ _ _ step below
    cases step with
    | persistent | taggedChecked => exact below
    | heap lookup => exact Runtime.State.replaceObject_heapBelowNext _ _ _ _ below lookup
  · intro _ _ _ _ _ _ _ step below
    cases step with
    | persistent | taggedChecked => exact below
    | genericHeap _ release | knownShared _ _ _ release =>
      exact release.preserves_heapBelowNext below
    | knownExclusive _ _ _ _ _ release =>
      exact Runtime.State.eraseObject_heapBelowNext _ _ (fields release below)
  · intro _ _ _ step below
    cases step with
    | tagged | scalar => exact below
    | heap => exact Runtime.State.eraseObject_heapBelowNext _ _ below

/-- Every call of the closed model of a module `P` over the modeled externs with their calls
replaced by a relation `call` whose calls keep the heap below its next address (`callBelow`) keeps
the heap below its next address: a call of `call` by `callBelow`, a body of `P` by
`Exec.heapBelowNext`. -/
theorem closeCallsAt_heapBelowNextWith {globals : GlobalInfo} {P : List (Decl .impure)}
    {call : Lean.Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (callBelow :
      ∀ {name values} {state finalState : Runtime.State} {result},
        call name values state finalState result → state.HeapBelowNext →
          finalState.HeapBelowNext)
    {name : Lean.Name} {values : List Runtime.Value} {state finalState : Runtime.State}
    {result : Runtime.Value}
    (called :
      (({ Source.Model.prims with call := call } : Runtime.Primitives).closeCallsAt globals P).call
        name values state finalState result)
    (below : state.HeapBelowNext) : finalState.HeapBelowNext := by
  unfold Runtime.Primitives.closeCallsAt at called
  refine Source.closedCall_induction
    (T := fun _ _ state finalState _ =>
      Runtime.State.HeapBelowNext state → Runtime.State.HeapBelowNext finalState) ?_ ?_ called below
  · intro _ _ _ _ _ called below
    exact callBelow called below
  intro calls _ keeps _ _ _ _ _ _ _ _ _ bound execution below
  have returned := Exec.heapBelowNext (calls := calls) (fun call => keeps _ _ _ _ _ call) execution
    (bindParams_invariant (fun state : Runtime.State => state.HeapBelowNext)
      (fun _ _ _ below => below) bound below)
  exact returned

/-- Every call of the closed model of a module `P` over the modeled externs keeps the heap below its
next address: `closeCallsAt_heapBelowNextWith` at the calls of the externs, which keep it by
`Source.Model.Prim.frame`. -/
theorem closeCallsAt_heapBelowNext {globals : GlobalInfo} {P : List (Decl .impure)}
    {name : Lean.Name} {values : List Runtime.Value} {state finalState : Runtime.State}
    {result : Runtime.Value}
    (called : (Source.Model.prims.closeCallsAt globals P).call name values state finalState result)
    (below : state.HeapBelowNext) : finalState.HeapBelowNext :=
  closeCallsAt_heapBelowNextWith (call := Source.Model.prims.call)
    (fun call below => (Source.Model.Prim.frame below call).2.1) called below

end CertiLean
