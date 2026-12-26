/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Run.CostBound
import CertiLean.EndToEnd.Closing.Run.CostClosed

section

/-!
# Budgets read off the code

Three bodies whose budget `Exec.codeCostBudget` computes before any run, in the source model of
the modeled externs (`Source.Model.prims`, costs `Source.Model.letCost`):

* `fapIncReturn_codeCost`: `let y := f args; inc y; return y` at a full application costs 2;
* `twoArms_budget`: a `cases` whose arms increment by 1 and by 3 has the budget 3 (the larger arm)
  for every run from every state;
* `jumpOnce_budget`: `jp j := inc x 2; return x` followed by `inc x; jmp j` has the budget 3
  (`joinCost j = 2`) for every run from every state.

One program whose calls run its bodies (`Exec.closedSourceCodeBudget`, the closed source model
without closure applications):

* `callIncOnce_budget`: in the program of the one declaration `incOnce x := inc x; return x`, every
  returning run of `let y := incOnce args; inc y; return y` has the budget 2 (`callBound = 1` for
  every callee, `codeCost` of the body 1), so from every state whose counts are at most 1 it
  returns to counts at most 3, with the headroom `1 + (0 + 2) < 2 ^ 31` proved.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd

namespace CertiLeanTest.Closure.RunCostBound

/-- `let y := f args; inc y; return y` costs 2 at a full application `f args`. -/
theorem fapIncReturn_codeCost {decl : LetDecl .impure} {name : Name}
    {args : Array (Arg .impure)} (fap : decl.value = .fap name args) (joinCost : FVarId → Nat) :
    codeCost Source.Model.letCost joinCost
      (.let decl (.inc decl.fvarId 1 true false (.return decl.fvarId))) = 2 := by
  show Source.Model.letCost decl.value + (1 + 0) = 2
  rw [fap]
  rfl

/-- `cases x` with an arm that increments `x` by 1 and a default arm that increments it by 3. -/
def twoArms (x : FVarId) : Code .impure :=
  .cases ⟨`T, .const `T [], x,
    #[.ctorAlt ⟨`T.a, 0, 0, 0, 0⟩ (.inc x 1 true false (.return x)),
      .default (.inc x 3 true false (.return x))]⟩

/-- The code `twoArms x` costs 3, the cost of its larger arm. -/
theorem twoArms_codeCost (x : FVarId) (joinCost : FVarId → Nat) :
    codeCost Source.Model.letCost joinCost (twoArms x) = 3 := rfl

/-- The code `twoArms x` has no join point. -/
theorem twoArms_bounded (x : FVarId) (joinCost : FVarId → Nat) :
    JoinCostsBounded Source.Model.letCost joinCost (twoArms x) :=
  .cases fun alternative member => by
    simp [Cases.alts] at member
    rcases member with rfl | rfl
    · exact .increment .return
    · exact .increment .return

/-- Every run of `twoArms x` from every state has the budget 3. -/
theorem twoArms_budget (x : FVarId) {state : CertiLean.Runtime.State}
    {result : ExecResult (CertiLean.Runtime.model Source.Model.prims)}
    (execution : Exec (CertiLean.Runtime.model Source.Model.prims) .empty state (twoArms x)
      result) :
    HeapBudget 3 state result.state := by
  have budget := Exec.codeCostBudget (joinCost := fun _ => 0) Source.Model.prims_costBudgeted
    JoinCostsBoundedIn.empty (twoArms_bounded x _) execution
  rwa [twoArms_codeCost] at budget

/-- `jp j := inc x 2; return x` followed by `inc x; jmp j`. -/
def jumpOnce (j x : FVarId) : Code .impure :=
  .jp ⟨j, `j, #[], .const `T [], .inc x 2 true false (.return x)⟩
    (.inc x 1 true false (.jmp j #[]))

/-- At `joinCost j = 2`, the join point of `jumpOnce j x` is bounded and the code costs 3. -/
theorem jumpOnce_bounded (j x : FVarId) :
    JoinCostsBounded Source.Model.letCost (fun _ => 2) (jumpOnce j x) ∧
      codeCost Source.Model.letCost (fun _ => 2) (jumpOnce j x) = 3 :=
  ⟨.joinPoint (Nat.le_refl 2) (.increment .return) (.increment .jump), rfl⟩

/-- Every run of `jumpOnce j x` from every state has the budget 3. -/
theorem jumpOnce_budget (j x : FVarId) {state : CertiLean.Runtime.State}
    {result : ExecResult (CertiLean.Runtime.model Source.Model.prims)}
    (execution : Exec (CertiLean.Runtime.model Source.Model.prims) .empty state (jumpOnce j x)
      result) :
    HeapBudget 3 state result.state := by
  have budget := Exec.codeCostBudget Source.Model.prims_costBudgeted JoinCostsBoundedIn.empty
    (jumpOnce_bounded j x).1 execution
  rwa [(jumpOnce_bounded j x).2] at budget

/-- The one parameter of `incOnce`. -/
def incOnceParam : Param .impure where
  fvarId := ⟨`input⟩
  binderName := `input
  type := default
  borrow := false

/-- A declaration whose body increments its one parameter and returns it. -/
def incOnce : Decl .impure where
  name := `incOnce
  levelParams := []
  type := default
  params := #[incOnceParam]
  value := .code (.inc incOnceParam.fvarId 1 true false (.return incOnceParam.fvarId))
  inlineAttr? := none

/-- The body of `incOnce` has bounded join points and costs at most 1 at the call bound 1. -/
theorem incOnce_bodies : ∀ d ∈ [incOnce], ∀ body, d.value = .code body →
    JoinCostsBounded (callCost (fun _ => 1) Source.Model.letCost) (fun _ => 0) body ∧
      codeCost (callCost (fun _ => 1) Source.Model.letCost) (fun _ => 0) body ≤ 1 := by
  intro d member body value
  simp only [List.mem_singleton] at member
  subst member
  cases value
  exact ⟨.increment .return, Nat.le_refl _⟩

/-- `let y := incOnce args; inc y; return y`. -/
def callIncOnce (y : FVarId) (args : Array (Arg .impure)) : Code .impure :=
  .let ⟨y, `y, default, .fap `incOnce args⟩ (.inc y 1 true false (.return y))

/-- **A returning closed call with its headroom proved.** In the closed source model over the
program `[incOnce]`, every returning run of `callIncOnce y args` has the budget 2, read off the
code at the call bound 1 (`Exec.closedSourceCodeBudget`), so from every state whose counts are at
most 1 it returns to counts at most 3 (`HeapBudget.bounded`). -/
theorem callIncOnce_budget {globals : GlobalInfo} {y : FVarId} {args : Array (Arg .impure)}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (execution : Exec (CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure fun _ _ _ _ _ => False).closeCallsAt globals
        [incOnce])) .empty state (callIncOnce y args) (.returned value later))
    (counts : HeapCountsAtMost 1 state) :
    HeapBudget 2 state later ∧ HeapCountsAtMost 3 later :=
  have budget : HeapBudget 2 state later :=
    Exec.closedSourceCodeBudget (callBound := fun _ => 1) (joinCost := fun _ => 0)
      (fun none => none) (fun _ => Nat.le_refl 1) incOnce_bodies JoinCostsBoundedIn.empty
      (.letStep (.increment .return)) execution
  ⟨budget, budget.bounded (increments := 0) (by decide) counts⟩

end CertiLeanTest.Closure.RunCostBound

end

section

/-!
# Costs of calls in the closed models

Instances of the cost derivations of the closed models (EndToEnd/Closing/Run/CostClosed.lean), at
one body each (examples, not every program):

* `fapIncReturn_closedCost`: in the model of every primitives with costed calls, every cost
  derivation (`CalledLetCost`) of `let y := f args; inc y; return y` at a full application
  `f args` costs the cost of one call of `f` in the costed calls plus 1: the cost of a call is the
  cost the call relation gives it, not an amount chosen for the run.
* `return_cost` and `return_closedSourceCost`: the premise of `Exec.closedSourceCost` (no closure
  application) holds at the empty closure application, and a returning run of `return x` in the
  closed source model over every program has a cost derivation, of cost 0, whose cost is a budget.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd

namespace CertiLeanTest.Closure.RunCostClosed

/-- Every cost derivation of `let y := f args; inc y; return y` at a full application `f args`
costs one call of `f` in `calls`, from the first state, plus 1 for the increment. -/
theorem fapIncReturn_closedCost {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat} {joins : JoinEnv} {decl : LetDecl .impure} {name : Name}
    {args : Array (Arg .impure)} (fap : decl.value = .fap name args)
    {state : (CertiLean.Runtime.model (primitives.withCallCost calls)).State}
    {result : ExecResult (CertiLean.Runtime.model (primitives.withCallCost calls))}
    {spent : Nat}
    (run : RunCost (CertiLean.Runtime.model (primitives.withCallCost calls))
      (CalledLetCost primitives calls cost) joins state
      (.let decl (.inc decl.fvarId 1 true false (.return decl.fvarId))) result spent) :
    ∃ called arguments later value, calls name arguments state later value called ∧
      spent = called + 1 := by
  cases run with
  | letStep step next =>
      cases next with
      | increment _ _ last =>
          cases last
          rcases step with ⟨_, _, _, same, _, called⟩ | ⟨applied, _, _⟩
          · rw [fap] at same
            cases same
            exact ⟨_, _, _, _, called, rfl⟩
          · exact (applied _ _ fap).elim

/-- Every cost derivation of `return x` costs 0, in every model and at every `let` costs. -/
theorem return_cost {rt : RuntimeModel} {costs : LetCost rt} {joins : JoinEnv} {x : FVarId}
    {state : rt.State} {result : ExecResult rt} {spent : Nat}
    (run : RunCost rt costs joins state (.return x) result spent) : spent = 0 := by
  cases run
  rfl

/-- A returning run of `return x` in the closed source model without closure applications, over
every program and arity table, has a cost derivation (`Exec.closedSourceCost` at the empty closure
application), of cost 0 (`return_cost`), and that cost is its count budget. -/
theorem return_closedSourceCost {globals : GlobalInfo} {P : List (Decl .impure)}
    {joins : JoinEnv} {x : FVarId} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (read : state.read x = some value) :
    HeapBudget 0 state state := by
  obtain ⟨_, run, budget⟩ := Exec.closedSourceCost (applyClosure := fun _ _ _ _ _ => False)
    (globals := globals) (P := P) (joins := joins) (fun none => none) (.return read)
  rw [return_cost run] at budget
  exact budget

end CertiLeanTest.Closure.RunCostClosed

end
