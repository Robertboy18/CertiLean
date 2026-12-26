/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` (the root route) on the call route

With `certified.kernelShare 0`, which skips the attempts in Lean, `certified_decide` proves `negate false = true`, `negate (negate true) = true` and
`both true (negate false) = true`, whose roots call the `@[noinline]` functions `negate` and
`both` on `Bool`, with the axioms `propext`, `Classical.choice` and `Quot.sound` only: `certify`
certifies those roots with total correctness on the call route, and the observation is built on that route
(`Tactic.Decide.callsConstantTotal?`). It proves `byte 3 = 3`, whose decision function calls the
`@[noinline]` function `byte` on `UInt8` and the function `lean_uint8_dec_eq` of `lean.h`, on the
run route: the `Computes` theorem of that function takes the header node of `certify`
(`Calls.headerNodes`) and uses the header row `Tactic.Header.UInt8.computes_decEq`. The same goal
with `UInt8.ofNat` of `Nat` literals has no `UInt8` literal; it is proved on the root route,
and its observation uses the same header row. It rejects the false `negate true = true`. No
declaration of this file or of the roots it adds is an axiom. The goals whose roots call no other
function are in `CertiLeanTest.Decide.Kernel`.
-/

namespace CertiLean.Tactic.DecideTests

open Lean

/-- The negation of `Bool`, not inlined, so that a root that calls it is not folded to a literal. -/
@[noinline] def negate (b : Bool) : Bool := !b

set_option certified.kernelShare 0 in
/-- The root of this goal calls `negate`: `certify` certifies it on the call route. -/
theorem negate_fact : negate false = true := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.negate_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms negate_fact

-- The proof of `negate_fact` uses the call route's `Computes` theorem of the root, its total correctness
-- claim and the observation.
run_meta do
  let .thmInfo info ← getConstInfo ``negate_fact | throwError "negate_fact is not a theorem"
  let root := ``negate_fact ++ `certified_decide_1_1
  for used in [root ++ `certified ++ `total, root ++ `observed] do
    unless info.value.getUsedConstants.contains used do
      throwError "the proof of negate_fact does not use {used}"
  let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
    | throwError "no total correctness claim of the root"
  unless total.value.getUsedConstants.contains (root ++ `certified ++ `computes) do
    throwError "the total correctness claim of the root of negate_fact is not on the call route"

set_option certified.kernelShare 0 in
theorem negate_twice : negate (negate true) = true := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.negate_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms negate_twice

/-- The conjunction of two booleans, not inlined. -/
@[noinline] def both (a b : Bool) : Bool := a && b

set_option certified.kernelShare 0 in
theorem both_fact : both true (negate false) = true := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.both_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms both_fact

/--
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : negate true = true := by certified_decide (share := 0)

/-- The identity on `UInt8`, not inlined, so that the root of `byte 3 = 3` calls it and then
`lean_uint8_dec_eq`. -/
@[noinline] def byte (x : UInt8) : UInt8 := x

set_option certified.kernelShare 0 in
theorem byte_fact : byte 3 = 3 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.byte_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byte_fact

set_option certified.kernelShare 0 in
/-- The goal of `byte_fact` without a `UInt8` literal (`UInt8.ofNat` of `Nat` literals), so that
`certified_decide` proves it on the root route. -/
theorem byte_ofNat_fact : byte (UInt8.ofNat 3) = UInt8.ofNat 3 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.byte_ofNat_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byte_ofNat_fact

-- The `Computes` theorem of the decision function of `byte_fact` (run route) and the observation
-- of the root of `byte_ofNat_fact` (root route) are built on the call route with the header row
-- of `lean_uint8_dec_eq` at its call node.
run_meta do
  for (fact, theoremName) in [(``byte_fact, `certified ++ `computes),
      (``byte_ofNat_fact, `observed)] do
    let name := fact ++ `certified_decide_1_1 ++ theoremName
    let .thmInfo info ← getConstInfo name | throwError "{name} is not a theorem"
    unless info.value.getUsedConstants.contains
        ``CertiLean.Tactic.Header.UInt8.computes_decEq do
      throwError "{name} does not use the header row of lean_uint8_dec_eq"

-- No constant of this file's environment outside the imports is an axiom.
run_meta do
  let axioms := (← getEnv).constants.map₂.foldl (init := #[]) fun found name info =>
    if info matches .axiomInfo _ then found.push name else found
  unless axioms.isEmpty do
    throwError "the tests of certified_decide add the axioms {axioms}"

end CertiLean.Tactic.DecideTests
