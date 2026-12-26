/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLeanTest.Decide.LinkedCallees

/-!
# Tests for the options and the failure reasons of `certified_decide`

The goals about the two routes from C code have `certified.kernelShare 0`, so that the attempts in
Lean, which prove them, do not run. The order of the attempts is in
`CertiLeanTest.Decide.KernelDecision`.

* Without other options, `certified_decide` proves `(7 : UInt64) + 1 = 8` on the run route: the proof is
  `EndToEnd.Replay.of_checkRounds` applied to the total correctness claim of the decision function and to
  the checked run `root.certified.run`. `+verbose` says which route proved the goal and gives the
  same proof.
* `(rounds := 1)`: the run does not return within one replay round, so `certified_decide` proves
  the goal on the root route (`TotalCorrect.of_totalCorrect_true`); `+verbose` gives the reason.
* The 16-literal sum replays within 4000 heartbeats. At 1500, the run route stops at the limit and
  the root route proves the same goal with its own budget.
* `+fast` proves the goal in Lean, with no certificate of C code: its proof uses no constant of a
  `certified` namespace.
* `wind 3 = 3`, where `wind` is a partial definition, is rejected in each mode with the reason of
  each attempt: Lean cannot unfold `wind`. `+verbose` gives the full reasons.
* `(share := 0)` asks for a proof from C code, which `+fast` excludes, so both together are an error.
* `(links := 0)`: the root of `flipTwice true = true` calls a function of another module, which is
  not linked, so `certify` rejects the root; under `+verbose` the reason names the limit.
* A goal with a metavariable is rejected, and the metavariable stays an open goal; a universe
  polymorphic goal has no C code, so `(share := 0)` rejects it.
* Inside the discharger of `simp`, which runs at reducible transparency, the root route still unfolds
  the root that it adds.
* `+complete` needs `CertiLeanMeta.Decision`, and `+native` needs `CertiLeanAsm.Native`; this
  file imports neither.
-/

namespace CertiLean.Tactic.DecideTests.Options

open Lean
open CertiLean.Tactic.DecideTests.Linked

section

set_option certified.kernelShare 0

theorem run_fact : (7 : UInt64) + 1 = 8 := by certified_decide

/--
info: certified_decide: proved from the total correctness claim of the decision function and a checked run of its C code
-/
#guard_msgs in
theorem run_verbose : (7 : UInt64) + 1 = 8 := by certified_decide +verbose

#guard_msgs in
theorem fuel_fact : (7 : UInt64) + 1 = 8 := by certified_decide (rounds := 1)

/-- A proposition with a rule that has a decidable premise. -/
def Reached : Prop := True

theorem reached_of : 1 + 1 = 2 → Reached := fun _ => trivial

theorem inside_simp : Reached := by
  simp (discharger := certified_decide) [reached_of]

/--
info: certified_decide: proved by the root route: the certified C code of the whole decision returns `true`, which the kernel checks by evaluating the decision; the run route: replay did not return within 1 rounds (option `rounds`)
-/
#guard_msgs in
example : (7 : UInt64) + 1 = 8 := by certified_decide +verbose (rounds := 1)

local notation "sumCheck" =>
  (1 : UInt64) + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15 + 16 = 136

/--
info: certified_decide: proved from the total correctness claim of the decision function and a checked run of its C code
-/
#guard_msgs in
set_option maxHeartbeats 4000 in
theorem beats_fact : sumCheck := by certified_decide +verbose

/--
info: certified_decide: proved by the root route: the certified C code of the whole decision returns `true`, which the kernel checks by evaluating the decision; the run route: Lean reached the heartbeat limit (option `maxHeartbeats`)
-/
#guard_msgs in
set_option maxHeartbeats 1500 in
theorem beats_fallback : sumCheck := by certified_decide +verbose

end

theorem fast_fact : (7 : UInt64) + 1 = 8 := by certified_decide +fast

-- Check the proof and witness for each route, including both outcomes for the same sum.
run_meta do
  for (fact, run) in [(``run_fact, true), (``run_verbose, true), (``fuel_fact, false),
      (``beats_fact, true), (``beats_fallback, false)] do
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    let root := fact ++ `certified_decide_1_1
    let (lemma, witness) := if run then (``EndToEnd.Replay.of_checkRounds, root ++ `certified ++ `run)
      else (``Source.Claim.TotalCorrect.of_totalCorrect_true, root ++ `observed)
    unless info.value.getAppFn.isConstOf lemma do
      throwError "the proof of {fact} is not an application of {lemma}"
    for used in [root ++ `certified ++ `total, witness] do
      unless info.value.getUsedConstants.contains used do
        throwError "the proof of {fact} does not use {used}"
  let .thmInfo info ← getConstInfo ``fast_fact | throwError "fast_fact is not a theorem"
  if let some c := info.value.getUsedConstants.find? (·.components.contains `certified) then
    throwError "the proof of fast_fact uses the certificate {c}"

/-- info: 'CertiLean.Tactic.DecideTests.Options.run_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_fact

partial def wind (x : UInt32) : UInt32 := if x == 0 then 0 else wind (x - 1) + 1

/--
error: certified_decide could not prove `wind 3 = 3`.
  direct check: stopped at `wind`, a partial definition
  symbolic evaluation: stopped at `wind`, a partial definition
  rewriting: no rule applies
  C: Lean cannot unfold the partial definition `wind`; use a total definition or rewrite the goal with a proved equation
For the full reasons, use `certified_decide +verbose`.
-/
#guard_msgs in
example : wind 3 = 3 := by certified_decide

/--
error: certified_decide +fast could not prove `wind 3 = 3`.
  direct check: stopped at `wind`, a partial definition
  symbolic evaluation: stopped at `wind`, a partial definition
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
example : wind 3 = 3 := by certified_decide +fast

/--
error: certified_decide +fast could not prove `wind 3 = 3`.
  direct check: stopped at `wind`, a partial definition
  symbolic evaluation: stopped at `wind`, a partial definition
  rewriting: no rule applies
  Tactic `rfl` failed: The left-hand side
    wind 3
  is not definitionally equal to the right-hand side
    3

  ⊢ wind 3 = 3
-/
#guard_msgs (whitespace := lax) in
example : wind 3 = 3 := by certified_decide +fast +verbose

/--
error: certified_decide: Lean cannot unfold the partial definition `wind`; use a total definition or rewrite the goal with a proved equation
-/
#guard_msgs in
example : wind 3 = 3 := by certified_decide (share := 0)

/-- error: certified_decide: `+fast` tries no C code, and `(share := 0)` tries nothing else -/
#guard_msgs in
example : 1 = 1 := by certified_decide +fast (share := 0)

section

set_option certified.kernelShare 0

/--
error: certified_decide: certify rejects the root CertiLean.Tactic.DecideTests.Options._example.certified_decide_1: S (selection): no fragment accepts the body of CertiLean.Tactic.DecideTests.Options._example.certified_decide_1:…
closed replay of the root: replay has no checked transition at round 7, at the external call lp_certiLean_CertiLean_Tactic_DecideTests_Linked_flipTwice
the run route: the proposition has no fixed-width integer literal to make a parameter
For details, use `certified_decide +verbose`.
-/
#guard_msgs in
example : flipTwice true = true := by certified_decide (links := 0)

/--
not linked into the C file, each function of another module that the root calls:
CertiLean.Tactic.DecideTests.Linked.flipTwice (the root calls more than 0 functions of other
modules)
-/
#guard_msgs (substring := true, whitespace := lax) in
example : flipTwice true = true := by certified_decide +verbose (links := 0)

end

/--
error: certified_decide: the proposition has metavariables:
  ?w = 3
---
error: unsolved goals
case w
⊢ UInt8
-/
#guard_msgs in
example : ∃ x : UInt8, x = 3 := by
  refine ⟨?w, ?h⟩
  case h => certified_decide

/--
error: certified_decide: the proposition is universe polymorphic:
  { down := 1 }.down = 1
-/
#guard_msgs in
theorem universes.{u} : (ULift.up.{u} 1 : ULift Nat).down = 1 := by certified_decide (share := 0)

/--
error: certified_decide +complete needs the x86-64 certificates of `CertiLeanMeta.Decision`; import it
-/
#guard_msgs in
example : (7 : UInt64) + 1 = 8 := by certified_decide +complete

/--
error: certified_decide +native needs the verified compiler and the run of `CertiLeanAsm.Native`; import it
-/
#guard_msgs in
example : (7 : UInt64) + 1 = 8 := by certified_decide +native

end CertiLean.Tactic.DecideTests.Options
