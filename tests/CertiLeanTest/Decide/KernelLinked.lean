/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLeanTest.Decide.LinkedCallees

/-!
# Tests for `certified_decide` (the root route) with functions of another module

The goals of this file call the `@[noinline]` functions of `CertiLeanTest.Decide.LinkedCallees`,
another module, which the C file of their roots declares as external functions.
`certified_decide` links each such function into the C file of the root
(`Tactic.Decide.linkCallees`). It proves `¬isListedCode 209 = true` (the shape of the goal of
`Std.Http.instInhabitedCustomStatus._proof_3`, Std/Http/Data/Status.lean:87, whose root calls
`Std.Http.isKnownStatusCode`), `flipTwice true = true` (whose callee `flipTwice` calls `flip`, a
third function, linked too) and `Light.pass .green = true` (by cases on an enumeration of three
constructors), each on the call route with the `Computes` theorem
`root.certified.callee.g.computes` of each linked function `g`; and `flipAfter 3 true = false`,
whose root calls `flipAfter._redArg`, an auxiliary declaration that is not a constant, on the
module route with the theorem `root.certified.callee.flipAfter._redArg.ready`. The goals with
fixed-width integer literals, `¬isListedCode 209 = true` and `logTwo 8 = 3`, are proved on the run
route, from the total correctness claim of their decision function and the checked run
`root.certified.run`; the others on the root route, with the observation `root.observed`. Each
proof has the axioms `propext`, `Classical.choice` and `Quot.sound` only.

The root of `twice flip true = true` calls the specialization `twice._at_.….flipFlip.spec_0`, an
auxiliary declaration that is not a constant either; it is linked, with its callee
`flip`, and its node in the call graph has the Lean function `twice flip`, read from the key of its
entry of the specialization cache (`Tactic.Certify.Calls.specializationSignature?`), so the route
selection keeps the body for the call route (`Calls.specializationNode`), which certifies it with
the theorem `root.certified.callee.twice._at_.….flipFlip.spec_0.computes`; the kernel checks the
theorems of this root under the recursion limit of `Tactic.Certify.addCallsTheorem`.
A linked function that `certify`
does not certify stays rejected with its name: `externalOf` (whose body calls
`lean_certify_test_external`, which has neither a header row nor a contract). Every goal about a
value of `mixTwo` is rejected as well, also one that holds for the compiled code: its body calls
`mixHash`, which is opaque in Lean, so `certify` states no total correctness claim. The root of
`logTwo 8 = 3` calls `logTwo`, whose body calls `lean_uint8_log2`, a header row
(`UInt8.computes_log2`): it is linked and certified on the call route. After the goals no linked
declaration is left in the environment of this module, so its C file does not define the functions
of `CertiLeanTest.Decide.LinkedCallees` again. No declaration of this file or of the roots it
adds is an axiom.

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
-/

namespace CertiLean.Tactic.DecideTests.Linked

open Lean

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- The root of this goal calls `isListedCode` of another module, linked into its C file. -/
theorem listed_fact : ¬isListedCode 209 = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.listed_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms listed_fact

/-- The root of this goal calls `flipTwice` of another module, which calls `flip`: both are
linked. -/
theorem flip_fact : flipTwice true = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.flip_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flip_fact

/-- The root of this goal calls `logTwo` of another module, whose body calls `lean_uint8_log2`
(the header row `UInt8.computes_log2`). -/
theorem log_fact : logTwo 8 = 3 := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.log_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms log_fact

/-- The root of this goal calls `Light.pass` of another module. -/
theorem pass_fact : Light.pass .green = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.pass_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pass_fact

/-- The root of this goal calls `flipAfter._redArg` of another module, the auxiliary declaration
of `flipAfter` without its unused parameter, which is linked. -/
theorem redArg_fact : flipAfter 3 true = false := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.redArg_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms redArg_fact

/-- The root of this goal calls the specialization `twice._at_.….flipFlip.spec_0` of another
module, which is linked with `flip`; its node has the Lean function `twice flip` of its
specialization key. -/
theorem spec_fact : twice flip true = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Linked.spec_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spec_fact

-- The total correctness claims of the roots are on the call route, with the `Computes` theorem of each
-- linked function. The goals with fixed-width literals are proved by the run route (the claim of
-- the decision function and the checked run `root.certified.run`), the others by the root route
-- (the claim of the root and the observation `root.observed`).
run_meta do
  let cases : List (Name × List Name × Bool) :=
    [(``listed_fact, [``isListedCode], true), (``flip_fact, [``flipTwice, ``flip], false),
      (``pass_fact, [``Light.pass], false), (``log_fact, [``logTwo], true),
      (``spec_fact, [``twice ++ `_at_ ++ ``flipFlip ++ `spec_0, ``flip], false)]
  for (fact, callees, run) in cases do
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    let root := fact ++ `certified_decide_1_1
    let witness := if run then root ++ `certified ++ `run else root ++ `observed
    for used in [root ++ `certified ++ `total, witness] do
      unless info.value.getUsedConstants.contains used do
        throwError "the proof of {fact} does not use {used}"
    let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
      | throwError "no total correctness claim of the root of {fact}"
    unless total.value.getUsedConstants.contains (root ++ `certified ++ `computes) do
      throwError "the total correctness claim of the root of {fact} is not on the call route"
    for callee in callees do
      let computes := root ++ `certified ++ `callee ++ callee ++ `computes
      unless (← getConstInfo computes) matches .thmInfo _ do
        throwError "no Computes theorem {computes} of the linked function {callee}"

-- The total correctness claim of the root of `redArg_fact` is on the module route, with the readiness
-- theorem of the linked auxiliary declaration.
run_meta do
  let root := ``redArg_fact ++ `certified_decide_1_1
  let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
    | throwError "no total correctness claim of the root of {``redArg_fact}"
  for used in [root ++ `certified ++ `ready,
      root ++ `certified ++ `callee ++ ``flipAfter ++ `_redArg ++ `ready] do
    unless total.value.getUsedConstants.contains used do
      throwError "the total correctness claim of the root of {``redArg_fact} does not use {used}"

/-- the body of CertiLean.Tactic.DecideTests.Linked.mixTwo has a call of lean_uint64_mix_hash -/
#guard_msgs (substring := true) in
example : mixTwo 1 = 3 := by certified_decide

-- The compiled function returns this value; in Lean, `mixHash` has no equation.
/--
closed replay of the root: certified_decide: no rule applies
  direct check: stopped at `mixHash`, an opaque constant
  symbolic evaluation: stopped at `mixHash`, an opaque constant
-/
#guard_msgs (substring := true) in
example : mixTwo 1 = 3904241366544532200 := by certified_decide

/-- the body of CertiLean.Tactic.DecideTests.Linked.externalOf has a call of lean_certify_test_external -/
#guard_msgs (substring := true) in
example : externalOf 1 = 3 := by certified_decide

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

-- No linked declaration is left: the functions of the other module are no local LCNF or IR
-- declarations of this module.
run_meta do
  let env ← getEnv
  for callee in [``isListedCode, ``flip, ``flipTwice, ``Light.pass, ``isEven, ``logTwo, ``mixTwo,
      ``externalOf, ``applyTo,
      ``flipAfter ++ `_redArg, ``twice ++ `_at_ ++ ``flipFlip ++ `spec_0] do
    for boxed in [callee, Compiler.LCNF.mkBoxedName callee] do
      if (Compiler.LCNF.impureExt.getState env).contains boxed ||
          (Compiler.LCNF.monoExt.getState env).contains boxed ||
          (Compiler.LCNF.baseExt.getState env).contains boxed ||
          (Compiler.LCNF.impureSigExt.getState env).contains boxed ||
          (IR.declMapExt.getState env).contains boxed ||
          (Compiler.LCNF.declOrderExt.getState env).2.contains boxed then
        throwError "the linked declaration {boxed} is left in the environment"

-- No constant of this file's environment outside the imports is an axiom.
run_meta do
  let axioms := (← getEnv).constants.map₂.foldl (init := #[]) fun found name info =>
    if info matches .axiomInfo _ then found.push name else found
  unless axioms.isEmpty do
    throwError "the tests of certified_decide add the axioms {axioms}"

end CertiLean.Tactic.DecideTests.Linked
