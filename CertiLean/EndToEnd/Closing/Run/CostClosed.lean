/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Run.Cost

/-!
# Run costs in the closed models

`RunCost` (EndToEnd/Closing/Run/Cost.lean) fixes the count budget of a run by a derivation of the
run, in a model whose calls are steps of its primitives. In a closed model
(`Primitives.closeCallsAt`) a call of a declaration of the program runs the body of the
declaration, and the cost of the call is the cost of that body run. This module derives these
costs:

* `CallCost`: a call relation with costs; `Primitives.withCallCost primitives calls`: the
  primitives `primitives` with the calls of `calls` at any of their costs;
  `CalledLetCost primitives calls cost`: the `let` steps of the model of these primitives, a full
  application at the cost of its call in `calls` and every other let value `value` at
  `cost value`.
* `RunCost.withCall`: a cost derivation is one in the model with other calls, when its costed
  `let` steps are costed `let` steps there.
* `CostedClosedCall P primitives calls cost`: the least call relation with costs that contains
  `calls` and every cost derivation of a body of a declaration of `P`, entered in
  `Source.Model.enter` and returned by `Source.Model.leave`, at the cost of that derivation.
  `CostedClosedCall.of_closedCall`: every closed call (`Source.closedCall`) is one at some cost
  when every call of `primitives` is a call of `calls`; the cost is not chosen: it is the sum along
  the derivations of the body runs of the call. `CostedClosedCall.heapBudget`: its cost is a count
  budget of the call when the costs of `calls` and of the `let` steps are budgets.
* `Exec.closedCost`: every returning run in the model of `primitives.closeCallsAt globals P` has a
  cost derivation at these costs, and its cost is a count budget of the run.
* `Source.Model.primCost`: the modeled externs at the cost 1; `Exec.closedSourceCost`: the same
  for the source primitives closed over `P` without closure applications.

Scope: every program, arity table and returning run of a closed model. The closure applications
of the closed source model are assumed absent in `Exec.closedSourceCost`: a cost of a closure
application, which runs a call of the closed relation, is not derived here.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF

/-- A call relation with costs: callee, arguments, caller state, state after the call, result,
cost. -/
abbrev CallCost :=
  Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
    CertiLean.Runtime.State → CertiLean.Runtime.Value → Nat → Prop

/-- `primitives` with its calls answered by the calls of `calls`, at any of their costs. -/
def _root_.CertiLean.Runtime.Primitives.withCallCost
    (primitives : CertiLean.Runtime.Primitives) (calls : CallCost) :
    CertiLean.Runtime.Primitives :=
  { primitives with
    call := fun name arguments state later result =>
      ∃ spent, calls name arguments state later result spent }

/-- The `let` steps of the model of `primitives.withCallCost calls` with costs: a full application
at the cost of its call in `calls`, and every other let value `value` at the cost `cost value`. -/
def CalledLetCost (primitives : CertiLean.Runtime.Primitives) (calls : CallCost)
    (cost : LetValue .impure → Nat) :
    LetCost (CertiLean.Runtime.model (primitives.withCallCost calls)) :=
  fun state type value later result spent =>
    (∃ name args arguments, value = .fap name args ∧
      EvalArgs (CertiLean.Runtime.model (primitives.withCallCost calls)) state args.toList
        arguments ∧ calls name arguments state later result spent) ∨
    ((∀ name args, value ≠ .fap name args) ∧
      EvalLet (CertiLean.Runtime.model (primitives.withCallCost calls)) state type value later
        result ∧ spent = cost value)

/-- A costed `let` step is a `let` step. -/
theorem CalledLetCost.evalLet {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat} {state : CertiLean.Runtime.State} {type : Expr}
    {value : LetValue .impure} {later : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {spent : Nat}
    (step : CalledLetCost primitives calls cost state type value later result spent) :
    EvalLet (CertiLean.Runtime.model (primitives.withCallCost calls)) state type value later
      result := by
  rcases step with ⟨_, _, _, rfl, arguments, called⟩ | ⟨_, step, _⟩
  · exact .fullApply arguments (Exists.intro _ called)
  · exact step

/-- Every `let` step has a cost: a full application the cost of its call, every other one the
cost of its let value. -/
theorem CalledLetCost.complete {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat} {state} {type : Expr} {value : LetValue .impure} {later result}
    (step : EvalLet (CertiLean.Runtime.model (primitives.withCallCost calls)) state type value
      later result) :
    ∃ spent, CalledLetCost primitives calls cost state type value later result spent := by
  by_cases applied : ∃ name args, value = .fap name args
  · obtain ⟨name, args, rfl⟩ := applied
    cases step with
    | fullApply arguments called =>
        exact Exists.elim called fun spent called =>
          ⟨spent, .inl ⟨_, _, _, rfl, arguments, called⟩⟩
  · exact ⟨_, .inr ⟨fun name args same => applied ⟨name, args, same⟩, step, rfl⟩⟩

/-- Costed `let` steps stay costed `let` steps with more costed calls. -/
theorem CalledLetCost.mono {primitives : CertiLean.Runtime.Primitives} {first second : CallCost}
    {cost : LetValue .impure → Nat}
    (sub : ∀ {name arguments state later result spent},
      first name arguments state later result spent →
        second name arguments state later result spent)
    {state : CertiLean.Runtime.State} {type : Expr} {value : LetValue .impure}
    {later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {spent : Nat}
    (step : CalledLetCost primitives first cost state type value later result spent) :
    CalledLetCost primitives second cost state type value later result spent := by
  rcases step with ⟨name, args, arguments, rfl, evaluated, called⟩ | ⟨applied, step, rfl⟩
  · exact .inl ⟨name, args, arguments, rfl,
      Source.evalArgs_withCall
        (rt := CertiLean.Runtime.model (primitives.withCallCost first))
        (c := (primitives.withCallCost second).call) evaluated, sub called⟩
  · exact .inr ⟨applied,
      Source.evalLet_mono (rt := CertiLean.Runtime.model (primitives.withCallCost first))
        (c := (primitives.withCallCost second).call)
        (fun _ _ _ _ _ called => Exists.imp (fun _ called => sub called) called) step, rfl⟩

/-- A cost derivation in `rt` is one in `rt` with the calls `calls` (the two models share every
other step), when the costed `let` steps of `costs` are costed `let` steps of `costs'`. -/
theorem RunCost.withCall {rt : RuntimeModel} {calls : Source.CallRel rt} {costs : LetCost rt}
    {costs' : LetCost (Source.withCall rt calls)}
    (sub : ∀ {state type value later result cost}, costs state type value later result cost →
      costs' state type value later result cost)
    {joins : JoinEnv} {state : rt.State} {code : Code .impure} {result : ExecResult rt}
    {spent : Nat} (run : RunCost rt costs joins state code result spent) :
    RunCost (Source.withCall rt calls) costs' joins state code
      (Source.ExecResult.withCall rt calls result) spent := by
  induction run with
  | letStep hvalue _ ih => exact .letStep (sub hvalue) ih
  | joinPoint _ ih => exact .joinPoint ih
  | jump hjoin hargs hbind _ ih =>
      exact .jump hjoin (Source.evalArgs_withCall hargs)
        ((Source.bindParams_withCall _ _ _ _).trans hbind) ih
  | cases hdiscr htag hselect _ ih => exact .cases hdiscr htag hselect ih
  | «return» hvalue => exact .return hvalue
  | unreachable => exact .unreachable
  | objectSet hobject hvalue hset _ ih =>
      exact .objectSet hobject (Source.evalArg_withCall hvalue) hset ih
  | usizeSet hobject hvalue hset _ ih => exact .usizeSet hobject hvalue hset ih
  | scalarSet hobject hvalue hset _ ih => exact .scalarSet hobject hvalue hset ih
  | setTag hobject hset _ ih => exact .setTag hobject hset ih
  | increment hvalue hinc _ ih => exact .increment hvalue hinc ih
  | decrement hvalue hdec _ ih => exact .decrement hvalue hdec ih
  | delete hvalue hdelete _ ih => exact .delete hvalue hdelete ih

/-- `CostedClosedCall P primitives calls cost`: the least call relation with costs that contains
`calls` and every cost derivation of a body of a declaration of `P` (in the model of `primitives`
with the calls of the relation, full applications at the costs of their calls and every other let
value `value` at `cost value`, `CalledLetCost`), entered in the frame `Source.Model.enter` with
the parameters bound and returned to the caller by `Source.Model.leave`, at the cost of the
derivation. -/
def CostedClosedCall (P : List (Decl .impure)) (primitives : CertiLean.Runtime.Primitives)
    (calls : CallCost) (cost : LetValue .impure → Nat) : CallCost :=
  fun name arguments state later result spent => ∀ C : CallCost,
    (∀ name arguments state later result spent, calls name arguments state later result spent →
      C name arguments state later result spent) →
    (∀ d ∈ P, ∀ body, d.value = .code body → ∀ values caller entry returned final amount,
      bindParams (CertiLean.Runtime.model primitives) d.params.toList values
        (Source.Model.enter caller) = some entry →
      RunCost (CertiLean.Runtime.model (primitives.withCallCost C))
        (CalledLetCost primitives C cost) .empty entry body (.returned returned final) amount →
      C d.name values caller (Source.Model.leave caller final) returned amount) →
    C name arguments state later result spent

/-- Every call of `calls` is a costed closed call at its cost. -/
theorem CostedClosedCall.call {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat} {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {spent : Nat}
    (called : calls name arguments state later result spent) :
    CostedClosedCall P primitives calls cost name arguments state later result spent :=
  fun _ contains _ => contains _ _ _ _ _ _ called

/-- A cost derivation of a body of `P` with the costed closed calls is a costed closed call at
its cost. -/
theorem CostedClosedCall.of_bodyRun {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat} {d : Decl .impure} (member : d ∈ P) {body : Code .impure}
    (value : d.value = .code body) {arguments : List CertiLean.Runtime.Value}
    {state entry final : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {spent : Nat}
    (bound : bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
      (Source.Model.enter state) = some entry)
    (run : RunCost
      (CertiLean.Runtime.model
        (primitives.withCallCost (CostedClosedCall P primitives calls cost)))
      (CalledLetCost primitives (CostedClosedCall P primitives calls cost) cost) .empty entry body
      (.returned result final) spent) :
    CostedClosedCall P primitives calls cost d.name arguments state (Source.Model.leave state final)
      result spent := by
  intro C contains bodies
  have moved : RunCost (CertiLean.Runtime.model (primitives.withCallCost C))
      (CalledLetCost primitives C cost) .empty entry body (.returned result final) spent :=
    RunCost.withCall
      (rt := CertiLean.Runtime.model
        (primitives.withCallCost (CostedClosedCall P primitives calls cost)))
      (calls := (primitives.withCallCost C).call) (costs' := CalledLetCost primitives C cost)
      (CalledLetCost.mono fun called => called C contains bodies) run
  exact bodies d member body value arguments state entry result final spent bound moved

/-- **Every closed call has a cost.** When every call of `primitives` is a call of `calls` at some
cost, every closed call of `P` over `primitives` (`Source.closedCall`, entered in
`Source.Model.enter` and returned by `Source.Model.leave`) is a costed closed call at some cost
(by induction over closed calls: a body run has a cost derivation, `Exec.runCost`,
`CalledLetCost.complete`). For every program and call. -/
theorem CostedClosedCall.of_closedCall {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat}
    (primitive : ∀ {name arguments state later result},
      primitives.call name arguments state later result →
        ∃ spent, calls name arguments state later result spent)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called : Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
      Source.Model.enter Source.Model.leave name arguments state later result) :
    ∃ spent, CostedClosedCall P primitives calls cost name arguments state later result spent := by
  refine called
    (fun name arguments state later result =>
      ∃ spent, CostedClosedCall P primitives calls cost name arguments state later result spent)
    (fun _ _ _ _ _ step => (primitive step).imp fun _ called => CostedClosedCall.call called)
    (fun d member body value arguments state entry result final bound execution => ?_)
  have execution : Exec
      (CertiLean.Runtime.model
        (primitives.withCallCost (CostedClosedCall P primitives calls cost)))
      .empty entry body (.returned result final) := execution
  obtain ⟨spent, run⟩ := CertiLean.Exec.runCost
    (costs := CalledLetCost primitives (CostedClosedCall P primitives calls cost) cost)
    CalledLetCost.complete execution
  exact ⟨spent, CostedClosedCall.of_bodyRun member value bound run⟩

/-- **The cost of a costed closed call is a count budget of the call.** When the cost of every
call of `calls` is a budget of the call, every `let` step that is not a full application has the
budget of its cost in the model of `primitives` with any calls, and decrements and deletes have
the budget 0, the cost of every costed closed call of `P` is a count budget from the caller's state
to the state after the call (`RunCost.heapBudget` of the body runs, `HeapBudget.call`). For every
program and call. -/
theorem CostedClosedCall.heapBudget {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {calls : CallCost}
    {cost : LetValue .impure → Nat}
    (callBudget : ∀ {name arguments state later result spent},
      calls name arguments state later result spent → HeapBudget spent state later)
    (lets : ∀ {C : CallCost} {state type value later result},
      (∀ name args, value ≠ .fap name args) →
      EvalLet (CertiLean.Runtime.model (primitives.withCallCost C)) state type value later
        result → HeapBudget (cost value) state later)
    (decrement : ∀ {value count check persistent objects state later},
      primitives.decrement value count check persistent objects state later →
        HeapBudget 0 state later)
    (delete : ∀ {value state later}, primitives.delete value state later →
      HeapBudget 0 state later)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {spent : Nat}
    (called : CostedClosedCall P primitives calls cost name arguments state later result spent) :
    HeapBudget spent state later :=
  called (fun _ _ state later _ spent => HeapBudget spent state later)
    (fun _ _ _ _ _ _ step => callBudget step)
    (fun _ _ _ _ _ _ _ _ _ _ bound run => HeapBudget.call bound
      (RunCost.heapBudget (primitives := primitives.withCallCost _)
        (fun step => by
          rcases step with ⟨_, _, _, rfl, _, budget⟩ | ⟨applied, step, rfl⟩
          · exact budget
          · exact lets applied step)
        decrement delete run))

/-- **Every returning run of a closed model has a budget at its derived cost.** In the model of
`primitives.closeCallsAt globals P`, every returning run of every code in every join environment
is, read with the costed closed calls of `P` (`CostedClosedCall`), a cost derivation at the
costs `CalledLetCost` (`CostedClosedCall.of_closedCall`, `Exec.runCost`), and its cost is a count
budget of the run (`RunCost.heapBudget`, `CostedClosedCall.heapBudget`), when every call of
`primitives` is a call of `calls` whose cost is a budget, the `let` steps that are not full
applications have the budgets of their costs in the model of
`primitives.withPartialApply globals` with any calls, and decrements and deletes have the budget
0. The cost is the sum along the derivation, with the costs of the body runs of the calls of `P`.
For every program, arity table, code and run. -/
theorem _root_.CertiLean.Exec.closedCost {primitives : CertiLean.Runtime.Primitives}
    {globals : GlobalInfo} {P : List (Decl .impure)} {calls : CallCost}
    {cost : LetValue .impure → Nat}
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
    {joins : JoinEnv} {state later : CertiLean.Runtime.State} {code : Code .impure}
    {value : CertiLean.Runtime.Value}
    (execution : Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) joins state
      code (.returned value later)) :
    ∃ spent, RunCost
        (CertiLean.Runtime.model ((primitives.withPartialApply globals).withCallCost
          (CostedClosedCall P (primitives.withPartialApply globals) calls cost)))
        (CalledLetCost (primitives.withPartialApply globals)
          (CostedClosedCall P (primitives.withPartialApply globals) calls cost) cost)
        joins state code (.returned value later) spent ∧
      HeapBudget spent state later := by
  have moved : Exec
      (CertiLean.Runtime.model ((primitives.withPartialApply globals).withCallCost
        (CostedClosedCall P (primitives.withPartialApply globals) calls cost)))
      joins state code (.returned value later) :=
    Source.exec_mono (rt := CertiLean.Runtime.model (primitives.closeCallsAt globals P))
      (c := ((primitives.withPartialApply globals).withCallCost
        (CostedClosedCall P (primitives.withPartialApply globals) calls cost)).call)
      (fun _ _ _ _ _ called => CostedClosedCall.of_closedCall
        (primitives := primitives.withPartialApply globals) primitive called) execution
  obtain ⟨spent, run⟩ := CertiLean.Exec.runCost
    (costs := CalledLetCost (primitives.withPartialApply globals)
      (CostedClosedCall P (primitives.withPartialApply globals) calls cost) cost)
    CalledLetCost.complete moved
  refine ⟨spent, run, RunCost.heapBudget
    (primitives := (primitives.withPartialApply globals).withCallCost
      (CostedClosedCall P (primitives.withPartialApply globals) calls cost))
    (fun step => ?_) decrement delete run⟩
  rcases step with ⟨_, _, _, rfl, _, called⟩ | ⟨applied, step, rfl⟩
  · exact CostedClosedCall.heapBudget callBudget lets decrement delete called
  · exact lets applied step

/-- The modeled externs (`Source.Model.Prim`) at the cost 1. -/
def _root_.CertiLean.Source.Model.primCost : CallCost :=
  fun name arguments state later result spent =>
    CertiLean.Source.Model.Prim name arguments state later result ∧ spent = 1

/-- Every `let` step that is not a full application, in the model of the source primitives
without closure applications, with the partial applications at the arities `globals` and any
calls, has the budget of its cost `Source.Model.letCost` (0): literals, boxes, unboxes,
constructors, projections, sharing tests and partial applications (`closurePartialApply.heapBudget`)
have the budget 0, and the model has no resets or reuses. -/
theorem _root_.CertiLean.Source.Model.closedLetBudget
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (none : ∀ {closure arguments state later result},
      ¬ applyClosure closure arguments state later result)
    {globals : GlobalInfo} {C : CallCost} {state} {type : Expr} {value : LetValue .impure}
    {later result} (applied : ∀ name args, value ≠ .fap name args)
    (step : EvalLet (CertiLean.Runtime.model
      (((CertiLean.Source.Model.prims.withApplyClosure applyClosure).withPartialApply
        globals).withCallCost C)) state type value later result) :
    HeapBudget (CertiLean.Source.Model.letCost value) state later := by
  cases step with
  | literal step => exact CertiLean.Runtime.LiteralEvaluation.heapBudget step
  | erased => exact .of_heap rfl rfl
  | closureApply _ _ step => exact (none step).elim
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
  | fullApply => exact (applied _ _ rfl).elim
  | partialApply _ step => exact CertiLean.Runtime.closurePartialApply.heapBudget step
  | reset _ step => exact step.elim
  | reuse _ _ step => exact step.elim
  | box _ step => exact CertiLean.Runtime.BoxEvaluation.heapBudget step
  | unbox _ step => exact CertiLean.Runtime.UnboxEvaluation.heapBudget step
  | isShared _ step =>
      rw [CertiLean.Runtime.IsShared.preservesState step]
      exact .of_heap rfl rfl

/-- **Every returning run of the closed source model has a budget at its derived cost.** In the
model of the source primitives without closure applications closed over `P`
(`(Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P` with no step of
`applyClosure`), every returning run of every code in every join environment has a cost
derivation (`Exec.closedCost`) at the modeled externs of cost 1 (`Source.Model.primCost`), the
costs `Source.Model.letCost` of the other `let` values and the derived costs of the calls of `P`,
and its cost is a count budget of the run. For every program, arity table, code and run. -/
theorem _root_.CertiLean.Exec.closedSourceCost
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (none : ∀ {closure arguments state later result},
      ¬ applyClosure closure arguments state later result)
    {globals : GlobalInfo} {P : List (Decl .impure)} {joins : JoinEnv}
    {state later : CertiLean.Runtime.State} {code : Code .impure}
    {value : CertiLean.Runtime.Value}
    (execution : Exec (CertiLean.Runtime.model
      ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      joins state code (.returned value later)) :
    ∃ spent, RunCost
        (CertiLean.Runtime.model
          (((CertiLean.Source.Model.prims.withApplyClosure applyClosure).withPartialApply
            globals).withCallCost
            (CostedClosedCall P
              ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).withPartialApply
                globals) CertiLean.Source.Model.primCost CertiLean.Source.Model.letCost)))
        (CalledLetCost
          ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
          (CostedClosedCall P
            ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).withPartialApply
              globals) CertiLean.Source.Model.primCost CertiLean.Source.Model.letCost)
          CertiLean.Source.Model.letCost)
        joins state code (.returned value later) spent ∧
      HeapBudget spent state later :=
  CertiLean.Exec.closedCost (calls := CertiLean.Source.Model.primCost)
    (cost := CertiLean.Source.Model.letCost) (fun step => ⟨1, And.intro step rfl⟩)
    (fun called => by rw [called.2]; exact CertiLean.Source.Model.Prim.heapBudget called.1)
    (CertiLean.Source.Model.closedLetBudget none)
    CertiLean.Runtime.ReferenceDecrement.heapBudget CertiLean.Runtime.DeleteObject.heapBudget
    execution

end CertiLean.EndToEnd
