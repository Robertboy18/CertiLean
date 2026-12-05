/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Decide

/-!
# Tests for `certified_decide` (kernel mode) on the call route

`certified_decide` proves `negate false = true`, `negate (negate true) = true` and
`both true (negate false) = true`, whose roots call the `@[noinline]` functions `negate` and
`both` on `Bool`, with the axioms `propext`, `Classical.choice` and `Quot.sound` only: `certify`
certifies those roots at level (3) on the call route, and the observation is built on that route
(`Tactic.Decide.callsConstantTotal?`). It proves `byte 3 = 3`, whose root calls the `@[noinline]`
function `byte` on `UInt8` and the function `lean_uint8_dec_eq` of `lean.h`: the observation takes
the header node of `certify` (`Calls.headerNodes`), and its proof uses the header row
`Tactic.Header.UInt8.computes_decEq`. It rejects the false `negate true = true`. No
declaration of this file or of the roots it adds is an axiom. The goals whose roots call no other
function are in `LeanCodegenTest.Decide.Kernel`.
-/

namespace LeanCodegen.Tactic.DecideTests

open Lean

/-- The negation of `Bool`, not inlined, so that a root that calls it is not folded to a literal. -/
@[noinline] def negate (b : Bool) : Bool := !b

/-- The root of this goal calls `negate`: `certify` certifies it on the call route. -/
theorem negate_fact : negate false = true := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.negate_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms negate_fact

-- The proof of `negate_fact` uses the call route's `Computes` theorem of the root, its level-(3)
-- claim and the observation.
run_meta do
  let .thmInfo info ← getConstInfo ``negate_fact | throwError "negate_fact is not a theorem"
  let root := ``negate_fact ++ `certified_decide_1_1
  for used in [root ++ `codegen ++ `total, root ++ `observed] do
    unless info.value.getUsedConstants.contains used do
      throwError "the proof of negate_fact does not use {used}"
  let .thmInfo total ← getConstInfo (root ++ `codegen ++ `total)
    | throwError "no level-3 claim of the root"
  unless total.value.getUsedConstants.contains (root ++ `codegen ++ `computes) do
    throwError "the level-3 claim of the root of negate_fact is not on the call route"

theorem negate_twice : negate (negate true) = true := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.negate_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms negate_twice

/-- The conjunction of two booleans, not inlined. -/
@[noinline] def both (a b : Bool) : Bool := a && b

theorem both_fact : both true (negate false) = true := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.both_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms both_fact

/--
error: certified_decide: the proposition is false: the certified program of the root LeanCodegen.Tactic.DecideTests._example.certified_decide_1 returns false (the kernel checks its level-3 claim for the constant false)
-/
#guard_msgs in
example : negate true = true := by certified_decide

/-- The identity on `UInt8`, not inlined, so that the root of `byte 3 = 3` calls it and then
`lean_uint8_dec_eq`. -/
@[noinline] def byte (x : UInt8) : UInt8 := x

theorem byte_fact : byte 3 = 3 := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.byte_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byte_fact

-- The observation of the root of `byte_fact` is built on the call route with the header row of
-- `lean_uint8_dec_eq` at its call node.
run_meta do
  let root := ``byte_fact ++ `certified_decide_1_1
  let .thmInfo observed ← getConstInfo (root ++ `observed)
    | throwError "no observation of the root of byte_fact"
  unless observed.value.getUsedConstants.contains
      ``LeanCodegen.Tactic.Header.UInt8.computes_decEq do
    throwError "the observation of the root of byte_fact does not use the header row of \
      lean_uint8_dec_eq"

-- No constant of this file's environment outside the imports is an axiom.
run_meta do
  let axioms := (← getEnv).constants.map₂.foldl (init := #[]) fun found name info =>
    if info matches .axiomInfo _ then found.push name else found
  unless axioms.isEmpty do
    throwError "the tests of certified_decide add the axioms {axioms}"

end LeanCodegen.Tactic.DecideTests
