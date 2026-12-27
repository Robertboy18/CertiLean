/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Run.CostClosed

import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr

/-!
# A bound of run costs read off the code

`Exec.costBudget` (EndToEnd/Closing/Run/Cost.lean) gives every run of a code the budget of its cost
derivation, an amount that the run fixes. This module bounds that amount by the code alone, before
any run:

* `codeCost cost joinCost code`: the cost `cost value` of each `let` and the count of each
  increment along the code, the largest of the arms of a `cases`, and `joinCost j` at a jump to the
  join point `j`.
* `JoinCostsBounded cost joinCost code`: every join point declared in `code` (in the arms and in
  the bodies of join points too) has a body of `codeCost` at most `joinCost` of its variable;
  `JoinCostsBoundedIn cost joinCost joins`: every join point of the environment `joins` has such a
  body, and its own join points are bounded (`JoinCostsBoundedIn.empty`,
  `JoinCostsBoundedIn.insert`).
* `LetCostsAtMost costs cost`: every `let` step of `costs` costs at most `cost value`
  (`FixedLetCost.atMost`); `RunCost.le_codeCost`: the cost of every cost derivation at such costs
  is at most `codeCost cost joinCost code`, in every model and join environment whose join points
  are bounded.
* `Exec.codeCostBudget`: in the model of primitives budgeted at the costs `cost`
  (`Primitives.CostBudgeted`, for instance `Source.Model.prims_costBudgeted`), every run of every
  code whose join points are bounded has the budget `codeCost cost joinCost code`.
* `callCost callBound cost`: the cost `callBound name` of a full application of `name` and
  `cost value` of every other let value; `CalledLetCost.atMost`: the costed `let` steps of the
  closed models (EndToEnd/Closing/Run/CostClosed.lean) cost at most that when every call costs at
  most `callBound` of its callee; `CostedClosedCall.le_callBound`: a costed closed call of `P`
  costs at most `callBound` of its callee when the calls of `calls` do and every body of `P` has
  join points bounded and a `codeCost` at most `callBound` of its declaration.
* `Exec.closedCodeBudget`: then every returning run of the closed model
  (`Primitives.closeCallsAt`) has the budget `codeCost (callCost callBound cost) joinCost code`;
  `Exec.closedSourceCodeBudget`: its instance in the closed source model without closure
  applications, where every modeled extern costs 1.

A join point whose body jumps to itself after an increment has no bound `joinCost`, and a
declaration whose body calls itself after an increment has no bound `callBound`; such codes and
programs keep only the budgets of `Exec.costBudget` and `Exec.closedCost`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF

mutual

/-- The cost of a code read off the code: `cost value` for each `let`, the count of each
increment, the largest cost of the arms of a `cases`, and `joinCost j` at a jump to `j`; every
other step costs nothing. -/
def codeCost (cost : LetValue .impure → Nat) (joinCost : FVarId → Nat) :
    Code .impure → Nat
  | .let declaration next => cost declaration.value + codeCost cost joinCost next
  | .jp _ next => codeCost cost joinCost next
  | .jmp fvarId _ => joinCost fvarId
  | .cases (.mk _ _ _ ⟨alternatives⟩) => codeCostAlternatives cost joinCost alternatives
  | .oset _ _ _ next _ => codeCost cost joinCost next
  | .uset _ _ _ next _ => codeCost cost joinCost next
  | .sset _ _ _ _ _ next _ => codeCost cost joinCost next
  | .setTag _ _ next _ => codeCost cost joinCost next
  | .inc _ count _ _ next _ => count + codeCost cost joinCost next
  | .dec _ _ _ _ _ next _ => codeCost cost joinCost next
  | .del _ next _ => codeCost cost joinCost next
  | _ => 0

/-- The largest `codeCost` of the arms of a list of alternatives. -/
def codeCostAlternatives (cost : LetValue .impure → Nat) (joinCost : FVarId → Nat) :
    List (Alt .impure) → Nat
  | [] => 0
  | alternative :: alternatives =>
      max (codeCostAlternative cost joinCost alternative)
        (codeCostAlternatives cost joinCost alternatives)

/-- The `codeCost` of the arm of an alternative. -/
def codeCostAlternative (cost : LetValue .impure → Nat) (joinCost : FVarId → Nat) :
    Alt .impure → Nat
  | .alt _ _ code _ => codeCost cost joinCost code
  | .ctorAlt _ code _ => codeCost cost joinCost code
  | .default code => codeCost cost joinCost code

end

/-- The arm of an alternative of a list costs at most the list (`codeCostAlternatives`). -/
theorem codeCost_le_alternatives {cost : LetValue .impure → Nat} {joinCost : FVarId → Nat} :
    ∀ {alternatives : List (Alt .impure)} {alternative : Alt .impure},
      alternative ∈ alternatives →
        codeCost cost joinCost alternative.getCode ≤ codeCostAlternatives cost joinCost alternatives
  | [], _, member => nomatch member
  | head :: tail, alternative, member => by
      simp only [codeCostAlternatives]
      rcases List.mem_cons.1 member with rfl | member
      · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_max_left _ _)
        cases alternative <;> rfl
      · exact Nat.le_trans (codeCost_le_alternatives member) (Nat.le_max_right _ _)

/-- An arm of a `cases` costs at most the `cases`. -/
theorem codeCost_le_cases {cost : LetValue .impure → Nat} {joinCost : FVarId → Nat}
    {cases : Cases .impure} {alternative : Alt .impure} (member : alternative ∈ cases.alts.toList) :
    codeCost cost joinCost alternative.getCode ≤ codeCost cost joinCost (.cases cases) := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := cases
  simp only [codeCost]
  exact codeCost_le_alternatives member

/-- `JoinCostsBounded cost joinCost code`: every join point `j` declared in `code`, in the arms of
its `cases` and in the bodies of its join points too, has a body of `codeCost` at most
`joinCost j`. -/
inductive JoinCostsBounded (cost : LetValue .impure → Nat) (joinCost : FVarId → Nat) :
    Code .impure → Prop where
  | letStep (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.let decl next)
  | joinPoint (bounded : codeCost cost joinCost decl.value ≤ joinCost decl.fvarId)
      (body : JoinCostsBounded cost joinCost decl.value)
      (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.jp decl next)
  | jump : JoinCostsBounded cost joinCost (.jmp fvarId args)
  | cases (alternatives : ∀ alternative ∈ cases.alts.toList,
        JoinCostsBounded cost joinCost alternative.getCode) :
      JoinCostsBounded cost joinCost (.cases cases)
  | «return» : JoinCostsBounded cost joinCost (.return fvarId)
  | unreachable : JoinCostsBounded cost joinCost (.unreach type)
  | objectSet (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.oset fvarId index arg next)
  | usizeSet (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.uset fvarId index valueId next)
  | scalarSet (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.sset fvarId index offset valueId type next)
  | setTag (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.setTag fvarId tag next)
  | increment (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.inc fvarId count check persistent next)
  | decrement (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.dec fvarId count check persistent objects next)
  | delete (tail : JoinCostsBounded cost joinCost next) :
      JoinCostsBounded cost joinCost (.del fvarId next)

/-- `JoinCostsBoundedIn cost joinCost joins`: every join point `j` of the environment `joins` has
a body of `codeCost` at most `joinCost j` whose own join points are bounded. -/
def JoinCostsBoundedIn (cost : LetValue .impure → Nat) (joinCost : FVarId → Nat)
    (joins : JoinEnv) : Prop :=
  ∀ fvarId decl, joins fvarId = some decl →
    codeCost cost joinCost decl.value ≤ joinCost fvarId ∧ JoinCostsBounded cost joinCost decl.value

/-- The empty join environment is bounded. -/
theorem JoinCostsBoundedIn.empty {cost : LetValue .impure → Nat} {joinCost : FVarId → Nat} :
    JoinCostsBoundedIn cost joinCost .empty :=
  fun _ _ found => nomatch found

/-- Binding a join point whose body is bounded keeps the environment bounded. -/
theorem JoinCostsBoundedIn.insert {cost : LetValue .impure → Nat} {joinCost : FVarId → Nat}
    {joins : JoinEnv} {decl : FunDecl .impure} (env : JoinCostsBoundedIn cost joinCost joins)
    (bounded : codeCost cost joinCost decl.value ≤ joinCost decl.fvarId)
    (body : JoinCostsBounded cost joinCost decl.value) :
    JoinCostsBoundedIn cost joinCost (joins.insert decl) := by
  intro fvarId found lookup
  unfold JoinEnv.insert at lookup
  split at lookup
  · next same =>
      obtain rfl := Option.some.inj lookup
      obtain rfl := CertiLean.EmitC.SemanticBridge.fvarId_eq_of_name_eq (Name.beq_iff_eq.mp same)
      exact ⟨bounded, body⟩
  · exact env fvarId found lookup

/-- `LetCostsAtMost costs cost`: every `let` step of `costs` costs at most `cost value` of its let
value. -/
def LetCostsAtMost {rt : RuntimeModel} (costs : LetCost rt) (cost : LetValue .impure → Nat) :
    Prop :=
  ∀ {state type value later result spent}, costs state type value later result spent →
    spent ≤ cost value

/-- The `let` steps at the fixed costs `cost` cost at most `cost`. -/
theorem FixedLetCost.atMost {rt : RuntimeModel} {cost : LetValue .impure → Nat} :
    LetCostsAtMost (FixedLetCost rt cost) cost :=
  fun step => Nat.le_of_eq step.2

/-- **The cost of a run is bounded by its code.** Every cost derivation whose `let` steps cost at
most `cost` (`LetCostsAtMost`), in a join environment whose join points are bounded
(`JoinCostsBoundedIn`), of a code whose join points are bounded (`JoinCostsBounded`), has a cost
at most `codeCost cost joinCost code`. For every model, code and run. -/
theorem RunCost.le_codeCost {rt : RuntimeModel} {costs : LetCost rt}
    {cost : LetValue .impure → Nat} (atMost : LetCostsAtMost costs cost)
    {joinCost : FVarId → Nat} {joins : JoinEnv} {state : rt.State} {code : Code .impure}
    {result : ExecResult rt} {spent : Nat}
    (run : RunCost rt costs joins state code result spent) :
    JoinCostsBoundedIn cost joinCost joins → JoinCostsBounded cost joinCost code →
      spent ≤ codeCost cost joinCost code := by
  induction run with
  | letStep hvalue _ ih =>
      intro env bounded
      cases bounded with
      | letStep next =>
          have := ih env next
          have := atMost hvalue
          simp only [codeCost]
          omega
  | joinPoint _ ih =>
      intro env bounded
      cases bounded with
      | joinPoint le body next =>
          simp only [codeCost]
          exact ih (env.insert le body) next
  | jump hjoin _ _ _ ih =>
      intro env _
      obtain ⟨le, body⟩ := env _ _ hjoin
      simp only [codeCost]
      exact Nat.le_trans (ih env body) le
  | cases _ _ hselect _ ih =>
      intro env bounded
      cases bounded with
      | cases alternatives =>
          obtain ⟨alternative, member, rfl⟩ := CertiLean.selectAlt?_mem hselect
          exact Nat.le_trans (ih env (alternatives alternative member)) (codeCost_le_cases member)
  | «return» => intro _ _; exact Nat.zero_le _
  | unreachable => intro _ _; exact Nat.zero_le _
  | objectSet _ _ _ _ ih =>
      intro env bounded
      cases bounded with
      | objectSet next => simpa only [codeCost] using ih env next
  | usizeSet _ _ _ _ ih =>
      intro env bounded
      cases bounded with
      | usizeSet next => simpa only [codeCost] using ih env next
  | scalarSet _ _ _ _ ih =>
      intro env bounded
      cases bounded with
      | scalarSet next => simpa only [codeCost] using ih env next
  | setTag _ _ _ ih =>
      intro env bounded
      cases bounded with
      | setTag next => simpa only [codeCost] using ih env next
  | increment _ _ _ ih =>
      intro env bounded
      cases bounded with
      | increment next =>
          have := ih env next
          simp only [codeCost]
          omega
  | decrement _ _ _ ih =>
      intro env bounded
      cases bounded with
      | decrement next => simpa only [codeCost] using ih env next
  | delete _ _ _ ih =>
      intro env bounded
      cases bounded with
      | delete next => simpa only [codeCost] using ih env next

/-- **Every run has the budget of its code.** In the model of primitives budgeted at the costs
`cost` (`Primitives.CostBudgeted`), every run of a code whose join points are bounded, in a join
environment whose join points are bounded, has the budget `codeCost cost joinCost code`: the
amount of its cost derivation (`Exec.costBudget`) is at most that (`RunCost.le_codeCost`,
`HeapBudget.mono`). The amount is computed from the code before the run. For every program, code
and run. -/
theorem _root_.CertiLean.Exec.codeCostBudget {primitives : CertiLean.Runtime.Primitives}
    {cost : LetValue .impure → Nat} (budgeted : primitives.CostBudgeted cost)
    {joinCost : FVarId → Nat} {joins : JoinEnv} {state : CertiLean.Runtime.State}
    {code : Code .impure} {result : ExecResult (CertiLean.Runtime.model primitives)}
    (env : JoinCostsBoundedIn cost joinCost joins) (bounded : JoinCostsBounded cost joinCost code)
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code result) :
    HeapBudget (codeCost cost joinCost code) state result.state :=
  have ⟨_, run, budget⟩ := CertiLean.Exec.costBudget budgeted execution
  budget.mono (run.le_codeCost FixedLetCost.atMost env bounded)

/-- The cost of a let value with the calls bounded by `callBound`: `callBound name` for a full
application of `name` and `cost value` for every other let value. -/
def callCost (callBound : Name → Nat) (cost : LetValue .impure → Nat) : LetValue .impure → Nat
  | .fap name _ => callBound name
  | value => cost value

/-- The costed `let` steps of a closed model (`CalledLetCost`) cost at most
`callCost callBound cost` when every call of `C` costs at most `callBound` of its callee. -/
theorem CalledLetCost.atMost {primitives : CertiLean.Runtime.Primitives} {C : CallCost}
    {cost : LetValue .impure → Nat} {callBound : Name → Nat}
    (calls : ∀ {name arguments state later result spent},
      C name arguments state later result spent → spent ≤ callBound name) :
    LetCostsAtMost (CalledLetCost primitives C cost) (callCost callBound cost) := by
  intro _ _ value _ _ _ step
  rcases step with ⟨_, _, _, rfl, _, called⟩ | ⟨applied, _, rfl⟩
  · exact calls called
  · cases value <;> first | exact Nat.le_refl _ | exact (applied _ _ rfl).elim

/-- **A closed call costs at most the bound of its callee.** When every call of `calls` costs at
most `callBound` of its callee and every body of a declaration `d` of `P` has bounded join points
and a `codeCost` at most `callBound d.name` (at the costs `callCost callBound cost`), every costed
closed call of `P` (`CostedClosedCall`) costs at most `callBound` of its callee: by the least
relation, at the relation of the calls that cost at most `callBound` (`RunCost.le_codeCost`).
For every program and call. -/
theorem CostedClosedCall.le_callBound {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat} {callBound : Name → Nat} {joinCost : FVarId → Nat}
    (callsBounded : ∀ {name arguments state later result spent},
      calls name arguments state later result spent → spent ≤ callBound name)
    (bodies : ∀ d ∈ P, ∀ body, d.value = .code body →
      JoinCostsBounded (callCost callBound cost) joinCost body ∧
        codeCost (callCost callBound cost) joinCost body ≤ callBound d.name)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {spent : Nat}
    (called : CostedClosedCall P primitives calls cost name arguments state later result spent) :
    spent ≤ callBound name :=
  called (fun name _ _ _ _ spent => spent ≤ callBound name)
    (fun _ _ _ _ _ _ step => callsBounded step)
    (fun d member body value _ _ _ _ _ _ _ run =>
      have ⟨bounded, le⟩ := bodies d member body value
      Nat.le_trans
        (RunCost.le_codeCost (cost := callCost callBound cost) (joinCost := joinCost)
          (CalledLetCost.atMost (primitives := primitives) (cost := cost) (callBound := callBound)
            fun called => called) run JoinCostsBoundedIn.empty bounded) le)

/-- **Every returning run of a closed model has the budget of its code.** Under the premises of
`Exec.closedCost`, when every call of `calls` costs at most `callBound` of its callee and
every body of a declaration `d` of `P` has bounded join points and a `codeCost` at most
`callBound d.name`, every returning run in the model of `primitives.closeCallsAt globals P` of a
code with bounded join points, in a join environment with bounded join points, has the budget
`codeCost (callCost callBound cost) joinCost code`: its derived cost (`Exec.closedCost`) is at most
that (`RunCost.le_codeCost`, `CostedClosedCall.le_callBound`). For every program, arity table,
code and run. -/
theorem _root_.CertiLean.Exec.closedCodeBudget {primitives : CertiLean.Runtime.Primitives}
    {globals : GlobalInfo} {P : List (Decl .impure)} {calls : CallCost}
    {cost : LetValue .impure → Nat} {callBound : Name → Nat} {joinCost : FVarId → Nat}
    (primitive : ∀ {name arguments state later result},
      primitives.call name arguments state later result →
        ∃ spent, calls name arguments state later result spent)
    (callBudget : ∀ {name arguments state later result spent},
      calls name arguments state later result spent → HeapBudget spent state later)
    (lets : ∀ {C : CallCost} {state type value later result},
      (∀ name args, value ≠ .fap name args) →
      EvalLet (CertiLean.Runtime.model ((primitives.withPartialApply globals).withCallCost C))
        state type value later result → HeapBudget (cost value) state later)
    (decrement : ∀ {value count check persistent objects state later},
      primitives.decrement value count check persistent objects state later →
        HeapBudget 0 state later)
    (delete : ∀ {value state later}, primitives.delete value state later →
      HeapBudget 0 state later)
    (callsBounded : ∀ {name arguments state later result spent},
      calls name arguments state later result spent → spent ≤ callBound name)
    (bodies : ∀ d ∈ P, ∀ body, d.value = .code body →
      JoinCostsBounded (callCost callBound cost) joinCost body ∧
        codeCost (callCost callBound cost) joinCost body ≤ callBound d.name)
    {joins : JoinEnv} {state later : CertiLean.Runtime.State} {code : Code .impure}
    {value : CertiLean.Runtime.Value}
    (env : JoinCostsBoundedIn (callCost callBound cost) joinCost joins)
    (bounded : JoinCostsBounded (callCost callBound cost) joinCost code)
    (execution : Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) joins state
      code (.returned value later)) :
    HeapBudget (codeCost (callCost callBound cost) joinCost code) state later :=
  have ⟨_, run, budget⟩ :=
    CertiLean.Exec.closedCost primitive callBudget lets decrement delete execution
  budget.mono (RunCost.le_codeCost (cost := callCost callBound cost) (joinCost := joinCost)
    (CalledLetCost.atMost (primitives := primitives.withPartialApply globals) (cost := cost)
      (callBound := callBound)
      (CostedClosedCall.le_callBound (P := P) (primitives := primitives.withPartialApply globals)
        (calls := calls) (cost := cost) (callBound := callBound) (joinCost := joinCost)
        callsBounded bodies))
    run env bounded)

/-- **Every returning run of the closed source model has the budget of its code.** In the model of
the source primitives without closure applications closed over `P`, when every modeled extern
costs at most `callBound` of its name (its cost is 1, `Source.Model.primCost`) and every body of a
declaration `d` of `P` has bounded join points and a `codeCost` at most `callBound d.name`, every
returning run of a code with bounded join points has the budget
`codeCost (callCost callBound Source.Model.letCost) joinCost code` (`Exec.closedCodeBudget`).
For every program, arity table, code and run. -/
theorem _root_.CertiLean.Exec.closedSourceCodeBudget
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (none : ∀ {closure arguments state later result},
      ¬ applyClosure closure arguments state later result)
    {globals : GlobalInfo} {P : List (Decl .impure)} {callBound : Name → Nat}
    {joinCost : FVarId → Nat}
    (externs : ∀ {name arguments state later result},
      CertiLean.Source.Model.Prim name arguments state later result → 1 ≤ callBound name)
    (bodies : ∀ d ∈ P, ∀ body, d.value = .code body →
      JoinCostsBounded (callCost callBound CertiLean.Source.Model.letCost) joinCost body ∧
        codeCost (callCost callBound CertiLean.Source.Model.letCost) joinCost body ≤
          callBound d.name)
    {joins : JoinEnv} {state later : CertiLean.Runtime.State} {code : Code .impure}
    {value : CertiLean.Runtime.Value}
    (env : JoinCostsBoundedIn (callCost callBound CertiLean.Source.Model.letCost) joinCost joins)
    (bounded : JoinCostsBounded (callCost callBound CertiLean.Source.Model.letCost) joinCost code)
    (execution : Exec (CertiLean.Runtime.model
      ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      joins state code (.returned value later)) :
    HeapBudget (codeCost (callCost callBound CertiLean.Source.Model.letCost) joinCost code) state
      later :=
  CertiLean.Exec.closedCodeBudget (calls := CertiLean.Source.Model.primCost)
    (cost := CertiLean.Source.Model.letCost) (fun step => ⟨1, And.intro step rfl⟩)
    (fun called => by rw [called.2]; exact CertiLean.Source.Model.Prim.heapBudget called.1)
    (CertiLean.Source.Model.closedLetBudget none)
    CertiLean.Runtime.ReferenceDecrement.heapBudget CertiLean.Runtime.DeleteObject.heapBudget
    (fun called => by rw [called.2]; exact externs called.1) bodies env bounded execution

end CertiLean.EndToEnd
