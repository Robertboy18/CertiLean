/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Concrete.Closure.CountedAt
import CertiLean.EndToEnd.Closing.Run.Cost

section

/-!
# Instances of the premises of the counted knot at the closure heap relation

`ReadySignaturesAt.countedCallsRefineAt` (`EndToEnd/Concrete/Closure/CountedAt.lean`) asks that
the typed primitive calls be runs at the counts and the closure heap relation (`primitiveRuns`)
and that the code map point every function to the block of its emitted C function
(`codePointers`, whose instance for every direct context is in `Closure/BodyReadyTo.lean` of the
tests). A primitive call relation without calls satisfies `primitiveRuns` at every function map
and code map (the first example), and the signature map that maps no name has `CountedCallsAt`
calls at every premise (the second).
-/

namespace CertiLeanTest.Closure.CountedAt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A primitive call relation without calls refines at the counts and the closure heap relation,
at every function map. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {code : Name → Value} :
    CallsRefineAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds P functions fun _ _ _ _ _ => False :=
  fun _ _ _ _ _ typedCall => typedCall.2.elim

/-- The signature map that maps no name has counted calls at every premise. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} :
    CountedCallsAt good program runtime projectionIds primitives fun _ => none :=
  fun signature_eq => nomatch signature_eq

end CertiLeanTest.Closure.CountedAt

end

section

/-!
# A call budget below saturation

`HeapBudget spent state later` bounds the counts of `later` only at amounts `spent` with room
below `2 ^ 31`, so a budget is useful at an amount that the caller bounds. This module gives such an
amount for one body (one example, not every program):

* `incReturn_budget`: every run of `inc x; return x`, in the model of every primitives and in
  every join environment, has the budget 1 (`HeapBudget.increment`).
* `incReturn_call`: a call of that body from every frame raises the counts of its caller by at
  most 1 (`HeapBudget.call`, `HeapBudget.bounded`): from every count bound `1 + increments` with
  `1 + (increments + 1) < 2 ^ 31`, the counts after the call are at most `1 + (increments + 1)`.
* `incReturn_twice`: two such calls in a row raise them by at most 2 (`HeapBudget.trans`), with
  the room `1 + (increments + 2) < 2 ^ 31` of the composed calls.
* `incReturn_cost`: every cost derivation (`RunCost`) of `inc x; return x` has the cost 1, at
  every `let` costs: the amount of a cost derivation is fixed by the run.
* `fapIncReturn_cost` and `fapIncReturn_call`: in the source model of the modeled externs
  (`Source.Model.prims`), every cost derivation at the fixed costs `Source.Model.letCost` of
  `let y := f args; inc y; return y` has the cost 2, so a call of that body from every frame whose
  counts are at most 1 returns to counts at most 3 (`Exec.costBudget`, `HeapBudget.call`,
  `HeapBudget.bounded`), with the headroom `1 + (0 + 2) < 2 ^ 31` proved.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd

namespace CertiLeanTest.Closure.HeapBudgetCall

/-- Every run of `inc x; return x` has the budget 1. -/
theorem incReturn_budget {primitives : CertiLean.Runtime.Primitives} {joins : JoinEnv}
    (x : FVarId) {state : CertiLean.Runtime.State}
    {result : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state
      (.inc x 1 true false (.return x)) result) :
    HeapBudget 1 state result.state := by
  obtain ⟨_, _, _, step, next⟩ := (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
  obtain ⟨_, _, rfl⟩ := (Exec.return_iff _ _ _ _ _).mp next
  exact HeapBudget.increment step

/-- A call of `inc x; return x` raises the counts of its caller by at most 1, below saturation. -/
theorem incReturn_call {primitives : CertiLean.Runtime.Primitives} (x : FVarId)
    {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    {state entryState : CertiLean.Runtime.State}
    {result : ExecResult (CertiLean.Runtime.model primitives)}
    (bound : bindParams (CertiLean.Runtime.model primitives) params arguments
      (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model primitives) .empty entryState
      (.inc x 1 true false (.return x)) result)
    {increments : Nat} (room : 1 + (increments + 1) < 2 ^ 31)
    (counts : HeapCountsAtMost (1 + increments) state) :
    HeapCountsAtMost (1 + (increments + 1)) (Source.Model.leave state result.state) :=
  (HeapBudget.call bound (incReturn_budget x execution)).bounded room counts

/-- Two calls of `inc x; return x` in a row, the second from the frame the first returns to,
raise the counts of their caller by at most 2, with the room of the composed calls. -/
theorem incReturn_twice {primitives : CertiLean.Runtime.Primitives} (x : FVarId)
    {params : List (Param .impure)} {arguments second : List CertiLean.Runtime.Value}
    {state entryState secondEntry : CertiLean.Runtime.State}
    {result secondResult : ExecResult (CertiLean.Runtime.model primitives)}
    (bound : bindParams (CertiLean.Runtime.model primitives) params arguments
      (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model primitives) .empty entryState
      (.inc x 1 true false (.return x)) result)
    (secondBound : bindParams (CertiLean.Runtime.model primitives) params second
      (Source.Model.enter (Source.Model.leave state result.state)) = some secondEntry)
    (secondExecution : Exec (CertiLean.Runtime.model primitives) .empty secondEntry
      (.inc x 1 true false (.return x)) secondResult)
    {increments : Nat} (room : 1 + (increments + 2) < 2 ^ 31)
    (counts : HeapCountsAtMost (1 + increments) state) :
    HeapCountsAtMost (1 + (increments + 2))
      (Source.Model.leave (Source.Model.leave state result.state) secondResult.state) :=
  ((HeapBudget.call bound (incReturn_budget x execution)).trans
    (HeapBudget.call secondBound (incReturn_budget x secondExecution))).bounded room counts

/-- Every cost derivation of `inc x; return x` has the cost 1, at every `let` costs. -/
theorem incReturn_cost {rt : RuntimeModel} {costs : LetCost rt} {joins : JoinEnv} (x : FVarId)
    {state : rt.State} {result : ExecResult rt} {spent : Nat}
    (run : RunCost rt costs joins state (.inc x 1 true false (.return x)) result spent) :
    spent = 1 := by
  cases run with
  | increment _ _ next => cases next; rfl

/-- Every cost derivation at the fixed costs `Source.Model.letCost` of `let y := f args; inc y;
return y`, at a full application `f args`, has the cost 2: 1 for the application and 1 for the
increment. -/
theorem fapIncReturn_cost {joins : JoinEnv} {decl : LetDecl .impure} {name : Name}
    {args : Array (Arg .impure)} (fap : decl.value = .fap name args)
    {state : (CertiLean.Runtime.model Source.Model.prims).State}
    {result : ExecResult (CertiLean.Runtime.model Source.Model.prims)} {spent : Nat}
    (run : RunCost (CertiLean.Runtime.model Source.Model.prims)
      (FixedLetCost (CertiLean.Runtime.model Source.Model.prims) Source.Model.letCost) joins state
      (.let decl (.inc decl.fvarId 1 true false (.return decl.fvarId))) result spent) :
    spent = 2 := by
  cases run with
  | letStep step next =>
      cases next with
      | increment _ _ last =>
          cases last
          rw [step.2, fap]
          rfl

/-- **A returning call with its headroom proved.** A call of `let y := f args; inc y; return y`, at
every full application `f args`, in the source model of the modeled externs, from every frame whose
counts are at most 1, returns to counts at most 3: its run has the cost 2 (`Exec.costBudget`,
`fapIncReturn_cost`), a budget of the call (`HeapBudget.call`), within the room
`1 + (0 + 2) < 2 ^ 31`. -/
theorem fapIncReturn_call {decl : LetDecl .impure} {name : Name} {args : Array (Arg .impure)}
    (fap : decl.value = .fap name args) {params : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    {result : ExecResult (CertiLean.Runtime.model Source.Model.prims)}
    (bound : bindParams (CertiLean.Runtime.model Source.Model.prims) params arguments
      (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model Source.Model.prims) .empty entryState
      (.let decl (.inc decl.fvarId 1 true false (.return decl.fvarId))) result)
    (counts : HeapCountsAtMost 1 state) :
    HeapCountsAtMost 3 (Source.Model.leave state result.state) := by
  obtain ⟨spent, run, budget⟩ := Exec.costBudget Source.Model.prims_costBudgeted execution
  obtain rfl := fapIncReturn_cost fap run
  exact (HeapBudget.call bound budget).bounded (increments := 0) (by decide) counts

end CertiLeanTest.Closure.HeapBudgetCall

end
