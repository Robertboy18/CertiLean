/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLeanTest.Decide.LinkedCallees

/-!
# Tests for `certified_decide` (kernel mode) with functions of another module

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
module route with the theorem `root.certified.callee.flipAfter._redArg.ready`. Each
proof has the axioms `propext`, `Classical.choice` and `Quot.sound` only.

The root of `twice flip true = true` calls the specialization `twice._at_.….flipFlip.spec_0`, an
auxiliary declaration that is not a constant either; it is linked, with its callee
`flip`, and its node in the call graph has the Lean function `twice flip`, read from the key of its
entry of the specialization cache (`Tactic.Certify.Calls.specializationSignature?`), so the route
selection keeps the body for the call route (`Calls.specializationNode`), which certifies it with
the theorem `root.certified.callee.twice._at_.….flipFlip.spec_0.computes`; the kernel checks the
theorems of this root under the recursion limit of `Tactic.Certify.addCallsTheorem`.
The root of `isEven 4 = true` is certified with `isEven` (by recursion on a `Nat`) on the
contract module route: the argument `4` of the root's call is not a big number, and it need not be
one, since `isEven` neither drops its parameter nor passes it to a member call. The route states
no level-(3) claim, and the call route gives none (the body of `isEven` calls `lean_nat_sub`,
which has no header row), so `certified_decide` rejects the goal. A linked function that `certify`
does not certify stays rejected with its name: `mixTwo` (whose body calls `lean_uint64_mix_hash`,
which has no header row). The root of
`logTwo 8 = 3` calls `logTwo`, whose body calls `lean_uint8_log2`, a header row
(`UInt8.computes_log2`): it is linked and certified on the call route. After the goals no linked
declaration is left in the environment of this module, so its C file does not define the functions
of `CertiLeanTest.Decide.LinkedCallees` again. No declaration of this file or of the roots it
adds is an axiom.

The root of `applyTo flip true = false` passes the closure of the IR wrapper `flip._boxed` to
`applyTo` (`pap flip._boxed`). The boxing pass of the impure phase adds the wrapper to the
compilation of `flip`, and no module stores a mono-phase declaration of it: `linkCallees` links it
with `flip`, from the compilation of `flip`, and `applyTo`; `certify` then rejects the
root in S at the partial application (`lean_alloc_closure` has no header row). The IR wrapper
`strictAnd._boxed` of the `@[extern]` function `strictAnd`, whose module stores its mono-phase
declaration without its body, is not linked, and the rejection of the root of
`applyTo (strictAnd true) true = true` says why.
-/

namespace CertiLean.Tactic.DecideTests.Linked

open Lean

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

-- The level-(3) claims of the roots are on the call route, with the `Computes` theorem of each
-- linked function.
run_meta do
  let cases : List (Name × List Name) :=
    [(``listed_fact, [``isListedCode]), (``flip_fact, [``flipTwice, ``flip]),
      (``pass_fact, [``Light.pass]), (``log_fact, [``logTwo]),
      (``spec_fact, [``twice ++ `_at_ ++ ``flipFlip ++ `spec_0, ``flip])]
  for (fact, callees) in cases do
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    let root := fact ++ `certified_decide_1_1
    for used in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains used do
        throwError "the proof of {fact} does not use {used}"
    let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
      | throwError "no level-3 claim of the root of {fact}"
    unless total.value.getUsedConstants.contains (root ++ `certified ++ `computes) do
      throwError "the level-3 claim of the root of {fact} is not on the call route"
    for callee in callees do
      let computes := root ++ `certified ++ `callee ++ callee ++ `computes
      unless (← getConstInfo computes) matches .thmInfo _ do
        throwError "no Computes theorem {computes} of the linked function {callee}"

-- The level-(3) claim of the root of `redArg_fact` is on the module route, with the readiness
-- theorem of the linked auxiliary declaration.
run_meta do
  let root := ``redArg_fact ++ `certified_decide_1_1
  let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
    | throwError "no level-3 claim of the root of {``redArg_fact}"
  for used in [root ++ `certified ++ `ready,
      root ++ `certified ++ `callee ++ ``flipAfter ++ `_redArg ++ `ready] do
    unless total.value.getUsedConstants.contains used do
      throwError "the level-3 claim of the root of {``redArg_fact} does not use {used}"

-- The root is certified with `isEven` on the contract module route, which states no level-(3)
-- claim; the call route gives none either, so `certified_decide` rejects the goal.
/-- certify states no level-3 claim for the root CertiLean.Tactic.DecideTests.Linked._example.certified_decide_1: calls: the body of CertiLean.Tactic.DecideTests.Linked.isEven has a call of lean_nat_sub, a function of lean.h whose body the C file takes from `ToClight.headerDefinitions`; lean_nat_sub has no header row -/
#guard_msgs (substring := true) in
example : isEven 4 = true := by certified_decide

/-- the body of CertiLean.Tactic.DecideTests.Linked.mixTwo has a call of lean_uint64_mix_hash -/
#guard_msgs (substring := true) in
example : mixTwo 1 = 3 := by certified_decide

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
  let root ← Tactic.Decide.addRoot p inst
  let (linked, unlinked) ← Tactic.Decide.linkCallees root
  logInfo m!"linked: {linked.map fun link => (link.callee, link.declarations)}; \
    not linked: {unlinked.map (·.1)}"
  Tactic.Decide.unlinkCallees linked

/-- lean_alloc_closure has no header row -/
#guard_msgs (substring := true) in
example : applyTo flip true = false := by certified_decide

/-- not linked into the C file, each function of another module that the root calls: strictAnd._boxed (the IR wrapper strictAnd._boxed of strictAnd is not linked: its module stores the mono-phase declaration of strictAnd without its body) -/
#guard_msgs (substring := true) in
example : applyTo (strictAnd true) true = true := by certified_decide

-- No linked declaration is left: the functions of the other module are no local LCNF or IR
-- declarations of this module.
run_meta do
  let env ← getEnv
  for callee in [``isListedCode, ``flip, ``flipTwice, ``Light.pass, ``isEven, ``logTwo, ``mixTwo,
      ``applyTo,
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
