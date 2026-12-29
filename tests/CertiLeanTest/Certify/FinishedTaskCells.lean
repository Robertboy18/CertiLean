/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-!
# Closed terms that hold a finished task

Lean keeps a closed term such as `Task.pure none` in a once cell. Its initializer calls
`lean_task_pure`, and `lean_mark_persistent` then marks the task and goes on with its value. The
claims here start with the cells as the program fills them, and the kernel runs the initializers in
the source model, so the claims have no premise:

* `idle`: the closed term is the task;
* `filled`: another initializer computes the value of the task;
* `paired`: the task is in the graph of a pair, beside a closure.

`delayed` returns a closed term that holds a thunk. A thunk can change after the walk, so
`lean_mark_persistent` has no rule for it, and the claim is about the runs of the initializers that
the model has (`CountedFilledCellRuns`), of which there is none. The walk has no rule for a task
without a value, a promise or a reference either.
-/

namespace CertiLeanTest.Certify.FinishedTaskCells

open Lean CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.Source.Model (CellKind)

/-- Returns a finished task without a value of its own. -/
def idle (n : Nat) : Nat × Task (Option Nat) := (n, .pure none)

/-- A list of two numbers. -/
@[noinline] def twice (n : Nat) : List Nat := [n, n]

/-- Returns a finished task whose value is a list that an initializer computes. -/
def filled (n : Nat) : Nat × Task (List Nat) := (n, .pure (twice 5))

/-- A pair of a function and a task. -/
@[noinline] def pack (f : Nat → List Nat) (t : Task (Option Nat)) :
    (Nat → List Nat) × Task (Option Nat) := (f, t)

/-- Returns a pair of a closure and a finished task that an initializer computes. -/
def paired (n : Nat) : Nat × ((Nat → List Nat) × Task (Option Nat)) := (n, pack twice (.pure none))

/-- Returns a thunk that an initializer computes. -/
def delayed (n : Nat) : Nat × Thunk (List Nat) := (n, .pure (twice 5))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean idle

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean filled

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean paired

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean delayed

#assert_axioms idle.certified.refines_initial_cells filled.certified.refines_initial_cells
  paired.certified.refines_initial_cells

/-- The form of the claim of `f` that starts with the cells as the program fills them. There has to
be one, without a premise. -/
def form (f : Name) : CoreM Name := do
  let claim := f ++ `certified.refines_initial_cells
  let premises := (CertiLeanCertify.claimReport (← getEnv) claim).1
  unless premises == some #[] do throwError "the claim of {f} has the premises {premises}"
  return (← getConstInfo claim).type.getForallBody.getAppFn.constName

/--
info: [`CertiLean.EndToEnd.CountedEvaluatedCellRuns, `CertiLean.EndToEnd.CountedEvaluatedCellRuns,
  `CertiLean.EndToEnd.BuilderRuns, `CertiLean.EndToEnd.CountedFilledCellRuns]
-/
#guard_msgs (whitespace := lax) in
#eval [``idle, ``filled, ``paired, ``delayed].mapM form

/-- A heap with a string at address 0. -/
def text : State := (State.empty.allocate (HeapObject.initialString "lean")).1

/-- In the replay of an initializer `lean_task_pure` makes a new task that holds the argument. -/
example : CellReplay.externalCall ``Task.pure [.tagged 0, .heap 0] text =
    some (text.allocate (CellKind.finished.object (.heap 0))) := rfl

-- An unboxed scalar is no value of a task.
example (s : State) :
    CellReplay.externalCall ``Task.pure [.tagged 0, .scalar (.uint8 1)] s = none := rfl

-- The replay makes no thunk and no reference.
example : [``Thunk.pure, ``ST.Prim.mkRef].all (fun f =>
    (CellReplay.externalCall f [.tagged 0, .heap 0] text).isNone) = true := rfl

end CertiLeanTest.Certify.FinishedTaskCells
