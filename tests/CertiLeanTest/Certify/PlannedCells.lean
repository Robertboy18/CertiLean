/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Report

/-!
# Source runs of cells that read static objects

An initializer that reads a static object gets a source run only with a plan of the static objects
(`EndToEnd.StaticPlan`). When the function reads no static object itself, certify adds the plan only
where the kernel accepts the source run with it (`Certify.checkTrue`). Otherwise the claim keeps the
hypothesis that the initializers terminate.

* `inserted` calls no function of the tables, and its claim is about one plan.
* `pushed` also calls `Array.push`, a function of the tables. Everything about its module then holds for
  every relation of answers, so the check of the source run is about all relations too.
-/

namespace CertiLeanTest.Certify.PlannedCells

open Lean CertiLean.Tactic.Certify
open CertiLean.EndToEnd

/-- The first name two times. -/
@[noinline] def again (names : List String) : List String :=
  match names with
  | [] => []
  | name :: rest => name :: name :: rest

/-- Puts a closed list after the first entry. The initializer of the list reads the static `["a"]`. -/
def inserted (xs : List (List String)) : List (List String) :=
  match xs with
  | [] => [again ["a"]]
  | x :: rest => x :: again ["a"] :: rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean inserted

example := fun base runtime => (inserted.certified.refines_initial_cells base runtime :
  EvaluatedStaticRuns base _ _ _ inserted.certified.initializer_plan _ _ inserted.certified.once_units
    _ _ _ _ (AfterCells.tables base _ _ _ _ _ _ _ _ _ .none false false))

/-- Puts a closed list at the end of `xs` for every entry of `ys`. -/
def pushed (xs : Array (List String)) (ys : List Nat) : Array (List String) :=
  match ys with
  | [] => xs
  | _ :: rest => pushed (xs.push (again ["a"])) rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pushed

example := fun gives base runtime => (pushed.certified.refines_initial_cells gives base runtime :
  EvaluatedStaticRuns base _ _ _ pushed.certified.initializer_plan _ _ (pushed.certified.once_units gives)
    _ _ _ _ (AfterCells.tables base _ _ _ _ _ _ _ _ _ (.tables gives) false false))

-- Neither claim has a premise, and neither assumes that an initializer terminates.
run_meta
  let env ← getEnv
  for f in [``inserted, ``pushed] do
    let claim := f ++ `certified ++ `refines_initial_cells
    let (premises, _) := CertiLeanCertify.claimReport env claim
    unless premises == some #[] do throwError "{f}: premises {premises}"
    let run := CertiLeanCertify.initializersRun env claim
    unless run.isEmpty do throwError "{f}: initializers {run}"

end CertiLeanTest.Certify.PlannedCells
