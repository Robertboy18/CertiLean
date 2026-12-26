/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on roots with a string literal or a large natural literal

The root of `startsWithUnderscore "_" = true` passes a string literal (`lean_mk_string_unchecked`)
to a function with a `String` parameter, and the root of `isLarge 9223372036854775808 = true`
passes the natural literal `2 ^ 63` (`lean_uint64_to_nat`). The routes of `certify` give neither
root a total correctness claim; `certified_decide` proves both by checked Clight replay of the closed call
(`Decide.replayRoot?`), with `root.certified.total` and `root.observed` from `Replay.total` at the
execution equation `root.certified.execution` that the kernel checks. It rejects
`startsWithUnderscore "a" = true`, whose replay returns `false`, and `isLarge 3 = true`, whose root
has a total correctness claim of `certify` for the constant `false`, so replay is not tried.
-/

namespace CertiLean.Tactic.DecideTests.Literals

open Lean

/-- Whether the first character of `s` is `_`. -/
@[noinline] def startsWithUnderscore (s : String) : Bool := s.front == '_'

/-- Whether `n` is above `5`. -/
@[noinline] def isLarge (n : Nat) : Bool := n > 5

set_option certified.kernelShare 0 in
/-- The root of this goal passes a string literal. -/
theorem underscore_fact : startsWithUnderscore "_" = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Literals.underscore_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms underscore_fact

set_option certified.kernelShare 0 in
/-- The root of this goal passes the natural literal `2 ^ 63`. -/
theorem large_fact : isLarge 9223372036854775808 = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Literals.large_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms large_fact

-- Both proofs are by checked replay.
run_meta do
  for fact in [``underscore_fact, ``large_fact] do
    let root := fact ++ `certified_decide_1_1
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    for claim in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains claim do
        throwError "the proof of {fact} does not use {claim}"
      let .thmInfo claimInfo ← getConstInfo claim | throwError "{claim} is not a theorem"
      for used in [``EndToEnd.Replay.total, root ++ `certified ++ `execution] do
        unless claimInfo.value.getUsedConstants.contains used do
          throwError "{claim} is not a replay claim: it does not use {used}"

/--
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests.Literals._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : startsWithUnderscore "a" = true := by certified_decide (share := 0)

/--
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests.Literals._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : isLarge 3 = true := by certified_decide (share := 0)

-- No constant of this file's environment outside the imports is an axiom.
run_meta do
  let axioms := (← getEnv).constants.map₂.foldl (init := #[]) fun found name info =>
    if info matches .axiomInfo _ then found.push name else found
  unless axioms.isEmpty do
    throwError "the tests of certified_decide add the axioms {axioms}"

end CertiLean.Tactic.DecideTests.Literals
