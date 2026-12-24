/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Run.CostClosed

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
