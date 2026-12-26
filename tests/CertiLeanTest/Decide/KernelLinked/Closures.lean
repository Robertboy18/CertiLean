/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLeanTest.Decide.KernelLinked.Clean

/-!
# Tests for `certified_decide` with closures of another module, and by checked replay

The goals of this file call functions of `CertiLeanTest.Decide.LinkedCallees` too, which
`certified_decide` links into the C file of their roots (`Tactic.Decide.linkCallees`), as in
`CertiLeanTest.Decide.KernelLinked`.

The root of `applyTo flip true = false` passes the closure of the IR wrapper `flip._boxed` to
`applyTo` (`pap flip._boxed`). The boxing pass of the impure phase adds the wrapper to the
compilation of `flip`, and no module stores a mono-phase declaration of it: `linkCallees` links it
with `flip` and `applyTo`.

The roots of `isEven 4 = true` (`isEven` by recursion on a `Nat`), `applyTo flip true = false` and
`applyTo (strictAnd true) true = true` (the closure of the IR wrapper of the `@[extern]` function
`strictAnd`) are certified on the closure route (`root.certified.closureComputes`); `isEven 3 = true`
is rejected, its certified program returning `false`. The root of
`(flipTwice true && [1, 2, 3].all (· < 5)) = true` calls the linked `flipTwice` and a
specialization of `List.all` of this module, on which the routes of `certify` give no total correctness
claim: `certified_decide` proves it by checked Clight replay of the closed call
(`Decide.replayRoot?`), with `Replay.total` at the execution equation `root.certified.execution`, and
rejects `(flipTwice true && [1, 2, 3].all (· < 2)) = true`, whose replay returns `false`; the
linked declarations are removed after the replayed proof and after the rejection as well.

After the goals no linked declaration is left in the environment of this module, and no declaration
of this file or of the roots it adds is an axiom (`KernelLinked.Clean`).
-/

namespace CertiLean.Tactic.DecideTests.Linked

open Lean

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- The root of this goal calls `isEven` of another module, by recursion on a `Nat`. -/
theorem even_fact : isEven 4 = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.even_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms even_fact

/-- The root of this goal passes the closure of `flip._boxed` to `applyTo` of another module. -/
theorem apply_fact : applyTo flip true = false := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.apply_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms apply_fact

/-- The root of this goal passes the closure of `strictAnd true` to `applyTo` of another module. -/
theorem strict_fact : applyTo (strictAnd true) true = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.strict_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms strict_fact

-- The total correctness claims and the observations of these roots are on the closure route.
run_meta do
  for fact in [``even_fact, ``apply_fact, ``strict_fact] do
    let root := fact ++ `certified_decide_1_1
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    for claim in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains claim do
        throwError "the proof of {fact} does not use {claim}"
      let .thmInfo claimInfo ← getConstInfo claim | throwError "{claim} is not a theorem"
      for used in [root ++ `certified ++ `closureComputes] do
        unless claimInfo.value.getUsedConstants.contains used do
          throwError "{claim} is not on the closure route: it does not use {used}"

/--
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests.Linked._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : isEven 3 = true := by certified_decide

/-- The root of this goal calls `flipTwice` of another module, linked, and is certified by checked
Clight replay only. -/
theorem replay_fact : (flipTwice true && [1, 2, 3].all (· < 5)) = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.replay_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms replay_fact

-- The total correctness claim and the observation of the root of `replay_fact` are `Replay.total` at the
-- execution equation that the kernel checks.
run_meta do
  for fact in [``replay_fact] do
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
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests.Linked._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : (flipTwice true && [1, 2, 3].all (· < 2)) = true := by certified_decide

-- The root of `applyTo flip true = false` calls `applyTo` and the IR wrapper `flip._boxed`, both
-- of another module: both are linked, the wrapper with `flip` (and `applyTo` with its own wrapper,
-- which the boxing pass adds for its `Bool` parameter and result), and none is left unlinked.
/--
info: linked: [(CertiLean.Tactic.DecideTests.Linked.flip._boxed,
  [CertiLean.Tactic.DecideTests.Linked.flip, CertiLean.Tactic.DecideTests.Linked.flip._boxed]),
 (CertiLean.Tactic.DecideTests.Linked.applyTo,
  [CertiLean.Tactic.DecideTests.Linked.applyTo._boxed, CertiLean.Tactic.DecideTests.Linked.applyTo])]; not linked: []
-/
#guard_msgs in
run_meta withoutModifyingEnv do
  let p ← Meta.mkEq (mkApp2 (mkConst ``applyTo) (mkConst ``flip) (mkConst ``Bool.true))
    (mkConst ``Bool.false)
  let inst ← Meta.synthInstance (mkApp (mkConst ``Decidable) p)
  let root ← Tactic.Decide.addRoot (mkApp2 (mkConst ``Decidable.decide) p inst)
  let (linked, unlinked) ← Tactic.Decide.linkCallees root
  logInfo m!"linked: {linked.map fun link => (link.callee, link.declarations)}; \
    not linked: {unlinked.map (·.1)}"
  Tactic.Decide.unlinkCallees linked

-- After the goals: no linked declaration is left, and no axiom.
run_meta checkUnlinked
run_meta checkNoAxioms

end CertiLean.Tactic.DecideTests.Linked
