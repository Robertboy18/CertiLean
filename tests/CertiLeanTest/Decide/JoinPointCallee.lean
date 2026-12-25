/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on a callee with a join point

`certified_decide` proves `joins 5 = 33` and `joins 0 = 5` on the run route: their decision
functions, whose parameters are the literals of the goal, call the `@[noinline]` callee `joins`. Lean's compiler writes the `if` of `joins` with a join point: each branch computes
`y` and jumps to the code that computes `y * 3 + succ y`, which the C file writes as a label and a
`goto` in each branch. The call route of `certify` (`Tactic.Certify.Calls.callsReturnFrom`) splits
on the condition `x = 0` of the Lean function (`Tactic.Certify.Calls.conditionSplit?`) and
continues each branch at the statements from the label (`Runtime.Header.Inline.CallsReturn.goto`,
whose premise `hfind` the kernel checks by `Eq.refl` from `ClightSemantics.findLabel`). The
`Computes` theorem of `joins` is for every `x : UInt32`, and the derivation instantiates the `goto`
rule at the program of each decision function, so its premises are satisfiable. Each proof has the axioms
`propext`, `Classical.choice` and `Quot.sound` only. The goals are examples: the rule is general
(every program and runtime whose body has the label, every derivation from it).
-/

namespace CertiLean.Tactic.DecideTests.JoinPointCallee

open Lean Meta

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- `x + 1`; not inlined. -/
@[noinline] def succ (x : UInt32) : UInt32 := x + 1

/-- `y * 3 + succ y` for `y = succ x` when `x = 0` and `y = succ (x + 2)` otherwise, by a join point
of the two branches; not inlined. -/
@[noinline] def joins (x : UInt32) : UInt32 :=
  let y := if x == 0 then succ x else succ (x + 2)
  y * 3 + succ y

theorem joins_five : joins 5 = 33 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.JoinPointCallee.joins_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joins_five

theorem joins_zero : joins 0 = 5 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.JoinPointCallee.joins_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joins_zero

-- The proof of each goal is the run route's: the total correctness claim of its decision function (the
-- literals of the goal as parameters) and the checked run on the literals; the `Computes` theorem
-- of the callee `joins` applies the `goto` rule.
run_meta do
  for goal in [``joins_five, ``joins_zero] do
    let .thmInfo info ← getConstInfo goal | throwError "{goal} is not a theorem"
    unless info.value.getAppFn.isConstOf ``EndToEnd.Replay.of_checkRounds do
      throwError "the proof of {goal} is not an application of Replay.of_checkRounds"
    let root := goal ++ `certified_decide_1_1
    for used in [root ++ `certified ++ `total, root ++ `certified ++ `run] do
      unless info.value.getUsedConstants.contains used do
        throwError "the proof of {goal} does not use {used}"
    let .thmInfo computes ← getConstInfo (root ++ `certified ++ `callee ++ ``joins ++ `computes)
      | throwError "no Computes theorem of the callee joins of {goal}"
    unless computes.value.getUsedConstants.contains
        ``CertiLean.Runtime.Header.Inline.CallsReturn.goto do
      throwError "the Computes theorem of the callee joins of {goal} does not use CallsReturn.goto"

end CertiLean.Tactic.DecideTests.JoinPointCallee
