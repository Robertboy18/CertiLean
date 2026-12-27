/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.SharedReached

/-!
# Run costs: count budgets at an amount that the run fixes

`HeapBudget spent state later` (EndToEnd/Closing/Closure/SharedReached.lean) bounds counts only
below saturation: every pair of states has the budget `2 ^ 31`, so a budget whose amount is only
known to exist bounds no count. A run of `Exec` has no cost of its code either: its join points
can be entered again, and each entry spends its increments again. This module fixes the amount by
a derivation of the run:

* `LetCost rt`: a relation of the `let` steps of a model with their costs; `FixedLetCost rt cost`:
  the `let` steps of `rt` (`EvalLet`) at the cost `cost value` of their let value.
* `RunCost rt costs joins state code result spent`: a run of `code` (each constructor is the one
  of `Exec`), whose `let` steps are steps of `costs` and whose cost `spent` is the sum of the costs
  of its `let` steps and of the counts of its increments; every other step costs nothing.
  `RunCost.exec`: such a run is a run of `Exec` when the steps of `costs` are `let` steps;
  `Exec.runCost`: every run of `Exec` has a cost derivation when every `let` step has a cost.
  The amount is not chosen: it is the sum along the derivation (one example:
  `.inc x 1 true false (.return x)` has only cost derivations of cost 1).
* `RunCost.heapBudget`: in the model of every primitives whose decrements and deletes have the
  budget 0, a run of cost `spent` whose `let` steps have the budgets of their costs has the budget
  `spent` (`HeapBudget.increment`, `HeapBudget.trans`).
* `Primitives.CostBudgeted primitives cost`: every `let` step of the model of `primitives` has the
  budget `cost value`, and decrements and deletes have the budget 0; `Exec.costBudget`: then every
  run of every code in every join environment has a cost derivation at the fixed costs
  `FixedLetCost`, and its cost is a budget of the run.
* `Source.Model.letCost`: the cost 1 of a full application and 0 of every other let value;
  `Source.Model.prims_costBudgeted`: the source primitives (`Source.Model.prims`, the modeled
  externs) are budgeted at these costs (`Source.Model.Prim.heapBudget`, budget 1).

Scope: every program and run in the model of `Source.Model.prims`, which has no closure
applications, partial applications, resets or reuses, and answers calls with the modeled externs
only. The closed models (`Primitives.closeCallsAt`), where a call runs a body of the program and
its cost is the cost of that body run, have their cost derivations in
EndToEnd/Closing/Run/CostClosed.lean.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF

/-- A relation of the `let` steps of the model `rt` with their costs: state, type, let value,
state after the step, value, cost. -/
abbrev LetCost (rt : RuntimeModel) :=
  rt.State → Expr → LetValue .impure → rt.State → rt.Value → Nat → Prop

/-- The `let` steps of `rt` (`EvalLet`) at the cost `cost value` of their let value. -/
def FixedLetCost (rt : RuntimeModel) (cost : LetValue .impure → Nat) : LetCost rt :=
  fun state type value later result spent =>
    EvalLet rt state type value later result ∧ spent = cost value

/-- `RunCost rt costs joins state code result spent`: a run of `code` from `state` to `result` in
the join environment `joins`, step by step as `Exec`, whose `let` steps are steps of `costs`; its
cost `spent` adds the cost of each `let` step and the count of each increment, and every other
step costs nothing. A join point entered twice adds the costs of both entries. -/
inductive RunCost (rt : RuntimeModel) (costs : LetCost rt) :
    JoinEnv → rt.State → Code .impure → ExecResult rt → Nat → Prop where
  | letStep
      (hvalue : costs state decl.type decl.value state' value cost)
      (hnext : RunCost rt costs joins (rt.write state' decl.fvarId value) next result spent) :
      RunCost rt costs joins state (.let decl next) result (cost + spent)
  | joinPoint
      (hnext : RunCost rt costs (joins.insert decl) state next result spent) :
      RunCost rt costs joins state (.jp decl next) result spent
  | jump
      (hjoin : joins fvarId = some decl)
      (hargs : EvalArgs rt state args.toList values)
      (hbind : bindParams rt decl.params.toList values state = some state')
      (hbody : RunCost rt costs joins state' decl.value result spent) :
      RunCost rt costs joins state (.jmp fvarId args) result spent
  | cases
      (hdiscr : rt.read state cases.discr = some discr)
      (htag : rt.tag discr state = some tag)
      (hselect : selectAlt? tag cases.alts.toList = some body)
      (hbody : RunCost rt costs joins state body result spent) :
      RunCost rt costs joins state (.cases cases) result spent
  | return
      (hvalue : rt.read state fvarId = some value) :
      RunCost rt costs joins state (.return fvarId) (.returned value state) 0
  | unreachable :
      RunCost rt costs joins state (.unreach type) (.unreachable state) 0
  | objectSet
      (hobject : rt.read state fvarId = some object)
      (hvalue : EvalArg rt state arg value)
      (hset : rt.objectSet object index value state state')
      (hnext : RunCost rt costs joins state' next result spent) :
      RunCost rt costs joins state (.oset fvarId index arg next) result spent
  | usizeSet
      (hobject : rt.read state fvarId = some object)
      (hvalue : rt.read state valueId = some value)
      (hset : rt.usizeSet object index value state state')
      (hnext : RunCost rt costs joins state' next result spent) :
      RunCost rt costs joins state (.uset fvarId index valueId next) result spent
  | scalarSet
      (hobject : rt.read state fvarId = some object)
      (hvalue : rt.read state valueId = some value)
      (hset : rt.scalarSet object index offset value type state state')
      (hnext : RunCost rt costs joins state' next result spent) :
      RunCost rt costs joins state (.sset fvarId index offset valueId type next) result spent
  | setTag
      (hobject : rt.read state fvarId = some object)
      (hset : rt.setTag object tag state state')
      (hnext : RunCost rt costs joins state' next result spent) :
      RunCost rt costs joins state (.setTag fvarId tag next) result spent
  | increment
      (hvalue : rt.read state fvarId = some value)
      (hinc : rt.increment value count check persistent state state')
      (hnext : RunCost rt costs joins state' next result spent) :
      RunCost rt costs joins state (.inc fvarId count check persistent next) result (count + spent)
  | decrement
      (hvalue : rt.read state fvarId = some value)
      (hdec : rt.decrement value count check persistent objects state state')
      (hnext : RunCost rt costs joins state' next result spent) :
      RunCost rt costs joins state (.dec fvarId count check persistent objects next) result spent
  | delete
      (hvalue : rt.read state fvarId = some value)
      (hdelete : rt.delete value state state')
      (hnext : RunCost rt costs joins state' next result spent) :
      RunCost rt costs joins state (.del fvarId next) result spent

/-- A cost derivation is a run of `Exec` when every step of `costs` is a `let` step. -/
theorem RunCost.exec {rt : RuntimeModel} {costs : LetCost rt}
    (sound : ∀ {state type value later result cost}, costs state type value later result cost →
      EvalLet rt state type value later result)
    {joins : JoinEnv} {state : rt.State} {code : Code .impure} {result : ExecResult rt}
    {spent : Nat} (run : RunCost rt costs joins state code result spent) :
    Exec rt joins state code result := by
  induction run with
  | letStep hvalue _ ih => exact .letStep (sound hvalue) ih
  | joinPoint _ ih => exact .joinPoint ih
  | jump hjoin hargs hbind _ ih => exact .jump hjoin hargs hbind ih
  | cases hdiscr htag hselect _ ih => exact .cases hdiscr htag hselect ih
  | «return» hvalue => exact .return hvalue
  | unreachable => exact .unreachable
  | objectSet hobject hvalue hset _ ih => exact .objectSet hobject hvalue hset ih
  | usizeSet hobject hvalue hset _ ih => exact .usizeSet hobject hvalue hset ih
  | scalarSet hobject hvalue hset _ ih => exact .scalarSet hobject hvalue hset ih
  | setTag hobject hset _ ih => exact .setTag hobject hset ih
  | increment hvalue hinc _ ih => exact .increment hvalue hinc ih
  | decrement hvalue hdec _ ih => exact .decrement hvalue hdec ih
  | delete hvalue hdelete _ ih => exact .delete hvalue hdelete ih

/-- Every run of `Exec` has a cost derivation when every `let` step has a cost in `costs`. -/
theorem _root_.CertiLean.Exec.runCost {rt : RuntimeModel} {costs : LetCost rt}
    (complete : ∀ {state type value later result}, EvalLet rt state type value later result →
      ∃ cost, costs state type value later result cost)
    {joins : JoinEnv} {state : rt.State} {code : Code .impure} {result : ExecResult rt}
    (execution : Exec rt joins state code result) :
    ∃ spent, RunCost rt costs joins state code result spent := by
  induction execution with
  | letStep hvalue _ ih =>
      obtain ⟨_, step⟩ := complete hvalue
      obtain ⟨_, run⟩ := ih
      exact ⟨_, .letStep step run⟩
  | joinPoint _ ih => obtain ⟨_, run⟩ := ih; exact ⟨_, .joinPoint run⟩
  | jump hjoin hargs hbind _ ih => obtain ⟨_, run⟩ := ih; exact ⟨_, .jump hjoin hargs hbind run⟩
  | cases hdiscr htag hselect _ ih =>
      obtain ⟨_, run⟩ := ih; exact ⟨_, .cases hdiscr htag hselect run⟩
  | «return» hvalue => exact ⟨_, .return hvalue⟩
  | unreachable => exact ⟨_, .unreachable⟩
  | objectSet hobject hvalue hset _ ih =>
      obtain ⟨_, run⟩ := ih; exact ⟨_, .objectSet hobject hvalue hset run⟩
  | usizeSet hobject hvalue hset _ ih =>
      obtain ⟨_, run⟩ := ih; exact ⟨_, .usizeSet hobject hvalue hset run⟩
  | scalarSet hobject hvalue hset _ ih =>
      obtain ⟨_, run⟩ := ih; exact ⟨_, .scalarSet hobject hvalue hset run⟩
  | setTag hobject hset _ ih => obtain ⟨_, run⟩ := ih; exact ⟨_, .setTag hobject hset run⟩
  | increment hvalue hinc _ ih => obtain ⟨_, run⟩ := ih; exact ⟨_, .increment hvalue hinc run⟩
  | decrement hvalue hdec _ ih => obtain ⟨_, run⟩ := ih; exact ⟨_, .decrement hvalue hdec run⟩
  | delete hvalue hdelete _ ih => obtain ⟨_, run⟩ := ih; exact ⟨_, .delete hvalue hdelete run⟩

/-- **A run's cost is a count budget of the run.** In the model of every primitives whose
decrements and deletes have the budget 0, every cost derivation whose `let` steps have the budgets
of their costs has its cost as a budget from its first state to its last: an increment by `count`
spends `count` (`HeapBudget.increment`), writes, parameter bindings and sharing tests keep the heap
and the frontier, field and tag updates keep the counts (`HeapCountsAtMost.replaceObject`), and
budgets add (`HeapBudget.trans`). For every code, join environment and run. -/
theorem RunCost.heapBudget {primitives : CertiLean.Runtime.Primitives}
    {costs : LetCost (CertiLean.Runtime.model primitives)}
    (lets : ∀ {state type value later result cost}, costs state type value later result cost →
      HeapBudget cost state later)
    (decrement : ∀ {value count check persistent objects state later},
      primitives.decrement value count check persistent objects state later →
        HeapBudget 0 state later)
    (delete : ∀ {value state later}, primitives.delete value state later →
      HeapBudget 0 state later)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {result : ExecResult (CertiLean.Runtime.model primitives)} {spent : Nat}
    (run : RunCost (CertiLean.Runtime.model primitives) costs joins state code result spent) :
    HeapBudget spent state result.state := by
  have bind : ∀ {params : List (Param .impure)} {values : List CertiLean.Runtime.Value}
      {state later : CertiLean.Runtime.State},
      bindParams (CertiLean.Runtime.model primitives) params values state = some later →
        HeapBudget 0 state later := fun {_ _ state _} bound =>
    have ⟨heap, next⟩ := CertiLean.bindParams_invariant
      (fun later : CertiLean.Runtime.State => later.heap = state.heap ∧ later.next = state.next)
      (fun _ _ _ same => same) bound ⟨rfl, rfl⟩
    .of_heap heap next
  induction run with
  | letStep hvalue _ ih => exact (lets hvalue).trans (HeapBudget.zero_trans (.of_heap rfl rfl) ih)
  | joinPoint _ ih => exact ih
  | jump _ _ hbind _ ih => exact HeapBudget.zero_trans (bind hbind) ih
  | cases _ _ _ _ ih => exact ih
  | «return» => exact .of_heap rfl rfl
  | unreachable => exact .of_heap rfl rfl
  | objectSet _ _ hset _ ih =>
      refine HeapBudget.zero_trans (.of_counts fun _ _ counts => ?_) ih
      cases hset
      exact counts.replaceObject ‹_› (by
        unfold CertiLean.Runtime.HeapObject.withObjectField; split <;> rfl)
  | usizeSet _ _ hset _ ih =>
      refine HeapBudget.zero_trans (.of_counts fun _ _ counts => ?_) ih
      cases hset
      exact counts.replaceObject ‹_› (by
        unfold CertiLean.Runtime.HeapObject.withUSizeField; split <;> rfl)
  | scalarSet _ _ hset _ ih =>
      refine HeapBudget.zero_trans (.of_counts fun _ _ counts => ?_) ih
      cases hset
      exact counts.replaceObject ‹_› (by
        unfold CertiLean.Runtime.HeapObject.withScalarBytes; split <;> rfl)
  | setTag _ hset _ ih =>
      refine HeapBudget.zero_trans (.of_counts fun _ _ counts => ?_) ih
      cases hset with | constructor held => exact counts.replaceObject held rfl
  | increment _ hinc _ ih => exact (HeapBudget.increment hinc).trans ih
  | decrement _ hdec _ ih => exact HeapBudget.zero_trans (decrement hdec) ih
  | delete _ hdelete _ ih => exact HeapBudget.zero_trans (delete hdelete) ih

/-- `primitives.CostBudgeted cost`: every `let` step of the model of `primitives` has the budget
`cost value` of its let value, and decrements and deletes have the budget 0. The amounts are
fixed by the let values, not chosen per step. -/
structure _root_.CertiLean.Runtime.Primitives.CostBudgeted
    (primitives : CertiLean.Runtime.Primitives) (cost : LetValue .impure → Nat) : Prop where
  /-- Every `let` step has the budget of the cost of its let value. -/
  lets : ∀ {state type value later result},
    EvalLet (CertiLean.Runtime.model primitives) state type value later result →
      HeapBudget (cost value) state later
  /-- Decrements have the budget 0. -/
  decrement : ∀ {value count check persistent objects state later},
    primitives.decrement value count check persistent objects state later →
      HeapBudget 0 state later
  /-- Deletes have the budget 0. -/
  delete : ∀ {value state later}, primitives.delete value state later → HeapBudget 0 state later

/-- **Every run has a budget at its fixed cost.** In the model of primitives budgeted at the costs
`cost` (`Primitives.CostBudgeted`), every run of every code in every join environment has a cost
derivation at the fixed costs (`FixedLetCost`, `Exec.runCost`), and the cost of that derivation is
a count budget of the run (`RunCost.heapBudget`). The cost is the sum of `cost` over the `let`
steps of the run and of the counts of its increments, not an amount chosen for the run. For every
program, code and run. -/
theorem _root_.CertiLean.Exec.costBudget {primitives : CertiLean.Runtime.Primitives}
    {cost : LetValue .impure → Nat} (budgeted : primitives.CostBudgeted cost) {joins : JoinEnv}
    {state : CertiLean.Runtime.State} {code : Code .impure}
    {result : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code result) :
    ∃ spent, RunCost (CertiLean.Runtime.model primitives)
        (FixedLetCost (CertiLean.Runtime.model primitives) cost) joins state code result spent ∧
      HeapBudget spent state result.state :=
  have ⟨spent, run⟩ := CertiLean.Exec.runCost
    (costs := FixedLetCost (CertiLean.Runtime.model primitives) cost)
    (fun step => ⟨_, step, rfl⟩) execution
  ⟨spent, run, RunCost.heapBudget
    (costs := FixedLetCost (CertiLean.Runtime.model primitives) cost)
    (fun step => by rw [step.2]; exact budgeted.lets step.1) budgeted.decrement budgeted.delete run⟩

/-- The cost of a let value in the source model: 1 for a full application (a modeled extern adds
at most one reference, `Source.Model.Prim.heapBudget`) and 0 for every other let value. -/
def _root_.CertiLean.Source.Model.letCost : LetValue .impure → Nat
  | .fap _ _ => 1
  | _ => 0

/-- **The source primitives are budgeted at fixed costs.** Every `let` step of the model of
`Source.Model.prims` has the budget `Source.Model.letCost` of its let value: literals, boxes,
unboxes, constructors, projections and sharing tests have the budget 0, a modeled extern the
budget 1 (`Source.Model.Prim.heapBudget`), and the source has no closure applications, partial
applications, resets or reuses; decrements and deletes have the budget 0. -/
theorem _root_.CertiLean.Source.Model.prims_costBudgeted :
    CertiLean.Source.Model.prims.CostBudgeted CertiLean.Source.Model.letCost where
  lets evaluated := by
    cases evaluated with
    | literal step => exact CertiLean.Runtime.LiteralEvaluation.heapBudget step
    | erased => exact .of_heap rfl rfl
    | closureApply _ _ step => exact step.elim
    | constructor _ allocation =>
        exact fun _ positive _ counts => counts.constructorAllocation positive allocation
    | objectProjection _ projection =>
        rw [CertiLean.Runtime.ObjectProjection.preservesState projection]
        exact .of_heap rfl rfl
    | usizeProjection _ projection =>
        rw [CertiLean.Runtime.USizeProjection.preservesState projection]
        exact .of_heap rfl rfl
    | scalarProjection _ projection =>
        rw [CertiLean.Runtime.ScalarProjection.preservesState projection]
        exact .of_heap rfl rfl
    | fullApply _ step => exact CertiLean.Source.Model.Prim.heapBudget step
    | partialApply _ step => exact step.elim
    | reset _ step => exact step.elim
    | reuse _ _ step => exact step.elim
    | box _ step => exact CertiLean.Runtime.BoxEvaluation.heapBudget step
    | unbox _ step => exact CertiLean.Runtime.UnboxEvaluation.heapBudget step
    | isShared _ step =>
        rw [CertiLean.Runtime.IsShared.preservesState step]
        exact .of_heap rfl rfl
  decrement step := CertiLean.Runtime.ReferenceDecrement.heapBudget step
  delete step := CertiLean.Runtime.DeleteObject.heapBudget step

end CertiLean.EndToEnd
