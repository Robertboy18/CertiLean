/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Contract.Cells
import CertiLean.Tactic.Certify.Decision

/-!
# The heartbeats of an attempt of `ContractCells.bounded`

`spend n` spends `n` heartbeats (`IO.addHeartbeats`) and then checks the limit of its context
(`Core.checkMaxHeartbeats`), as an attempt that runs out of heartbeats does. With `rest` heartbeats
left (`left`), each case in a command of its own:

* the attempt of a claim (its share: half of `rest`, at most three quarters of it) that spends two
  fifths of `rest` fits: `bounded` gives its result;
* one that spends four fifths of `rest` runs out of heartbeats, at the share of one initializer and
  at twice it (`scale := 2`, three quarters): `bounded` gives `none` and throws nothing;
* a reading (`whole`, the reading of the form of a once cells claim in `ContractCells.add`,
  `addCounted`, `NestedCells.add` and `addOnce`) that spends four fifths of `rest` fits: it has all
  of the heartbeats left;
* a reading that spends more than `rest` gives `none` and throws nothing;
* an attempt that logs an error and then runs out of heartbeats, as an elaboration with
  `errToSorry` does with a runtime error of a tactic block (Lean's `runTactic`), gives `none`, and
  the error is dropped with the attempt.

A stop is recorded for the theorem that the attempt was for, and the costs of the decision name it when
the certificate does not have this theorem in the end (`withStopped`).
-/

namespace CertiLeanTest.Certify.ContractCellsBounded

open Lean Elab CertiLean.Tactic.Certify

/-- Spend `n` heartbeats, then check the limit of the context. -/
def spend (n : Nat) : TermElabM Unit := do
  IO.addHeartbeats n
  Core.checkMaxHeartbeats "ContractCellsBounded"

/-- The heartbeats left in the context. -/
def left : TermElabM Nat := do
  let context ← readThe Core.Context
  return context.maxHeartbeats - ((← IO.getNumHeartbeats) - context.initHeartbeats)

set_option maxHeartbeats 1000 in
run_cmd Command.liftTermElabM do
  let rest ← left
  if (← ContractCells.bounded `f (spend (rest * 2 / 5))).isNone then
    throwError "a claim that spends two fifths of the heartbeats left was cut short"

set_option maxHeartbeats 1000 in
run_cmd Command.liftTermElabM do
  let rest ← left
  if (← ContractCells.bounded `f (spend (rest * 4 / 5))).isSome then
    throwError "a claim spent more than half of the heartbeats left"

set_option maxHeartbeats 1000 in
run_cmd Command.liftTermElabM do
  let rest ← left
  if (← ContractCells.bounded `f (spend (rest * 4 / 5)) (scale := 2)).isSome then
    throwError "a claim at twice the share spent more than three quarters of the heartbeats left"

set_option maxHeartbeats 1000 in
run_cmd Command.liftTermElabM do
  let rest ← left
  if (← ContractCells.bounded `f (spend (rest * 4 / 5)) (whole := true)).isNone then
    throwError "a reading that spends four fifths of the heartbeats left was cut short"

set_option maxHeartbeats 1000 in
run_cmd Command.liftTermElabM do
  let rest ← left
  if (← ContractCells.bounded `f (spend (rest + 1000)) (whole := true)).isSome then
    throwError "a reading spent more than the heartbeats left"

set_option maxHeartbeats 1000 in
run_cmd Command.liftTermElabM do
  let rest ← left
  let attempt : TermElabM Unit := do
    logError "logged by the attempt"
    spend (rest * 4 / 5)
  if (← ContractCells.bounded `f attempt).isSome then
    throwError "a claim spent more than half of the heartbeats left"
  if (← getThe Core.State).messages.hasErrors then
    throwError "the error of a dropped attempt stays"

/-! ## What a decision says of a stop -/

/-- The claim of the attempts below. -/
def claim : Name := `f.certified.refines_initial_cells

/-- An attempt that runs out of heartbeats. -/
def stops (claim : Name) (whole : Bool := false) : TermElabM Unit := do
  let rest ← left
  discard <| ContractCells.bounded claim (spend (if whole then rest + 1000 else rest * 4 / 5)) (whole := whole)

/-- An attempt that adds the theorem `name`. -/
def adds (name : Name) : TermElabM Unit :=
  discard <| ContractCells.bounded name <| addDecl <|
    .thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }

/-- The steps that a decision about `f` with these attempts and heartbeats of its own names as not added. -/
def missing (attempts : List (TermElabM Unit)) : TermElabM (List String) :=
    withoutModifyingEnv <| withCurrHeartbeats do
  let decision : DecisionM Certified := do
    for attempt in attempts do attempt
    return { fragment := "", refines := `f.certified.refines, returns? := none, axioms := #[]
             kernelHeartbeats := #[] }
  let .ok certified ← (withStopped `f.certified decision).run | throwError "a rejection"
  return certified.costs.toList.filterMap fun cost => cost.notAdded?.map (·.1)

-- A claim whose attempts all stop is named once, also when the reading of its form is what stops. A claim
-- that another attempt adds, before or after, is not named. An error that is no limit is not named either.
/--
info: [[refines_initial_cells], [refines_initial_cells], [], [], [refines_fresh], []]
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_cmd Command.liftTermElabM do
  let fails := discard <| ContractCells.bounded claim (throwError "no form" : TermElabM Unit)
  logInfo m!"{[← missing [stops claim, stops claim], ← missing [stops claim (whole := true)],
    ← missing [stops claim, adds claim], ← missing [adds claim, stops claim],
    ← missing [adds claim, stops `f.certified.refines_fresh], ← missing [fails]]}"

end CertiLeanTest.Certify.ContractCellsBounded
