/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Contract.Cells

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

end CertiLeanTest.Certify.ContractCellsBounded
