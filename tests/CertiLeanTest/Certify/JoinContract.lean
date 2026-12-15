/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on a join point after a `cases` on a field, with comparison calls

`sat` compiles to a join point `block_5` whose body is `case x_4 : tobj of` on the field
`upperBound` of the parameter, with a call `let` of `Int.decLe` in an alternative, and to a
`case x_3 : tobj of` on the field `lowerBound` that jumps to it after another `Int.decLe`. The
theorem for this construct is general: for every body that `Closing.joinShapedCallsBodyWith`
accepts at a shape context with the `let` check `joinStepCheck` of the contract profile
`BodyProfile.headerContractOver` at a call table over the function map of the contracts,
`Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` gives the claim
`HeaderContractShapedCallRefines` at every entry world and entry heap. This file pins one example
of each side of the route:
* `sat` (the shape of `Lean.Omega.Constraint.sat`) calls `Int.decLe` and nothing else outside the
  header rows: `sat.certified.refines` is its `HeaderContractShapedCallRefines`;
* `satNat`, the same body on `Nat` bounds, calls `Nat.decLe`: certified the same way;
* `satShift` also calls `Int.add`, which is not a comparison of the contract registry; it is
  decided again without the routes of the inline-closure header and keeps the rejection of the
  callee route.
-/

namespace CertiLean.Tactic.JoinContractTests

/-- Bounds, in the shape of `Lean.Omega.Constraint`. -/
structure Constraint where
  lowerBound : Option Int
  upperBound : Option Int

/-- Whether `t` lies within the bounds of `c`. -/
def sat (c : Constraint) (t : Int) : Bool :=
  (c.lowerBound.all fun x => x ≤ t) ∧ (c.upperBound.all fun y => t ≤ y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sat

/--
info: sat.certified.refines : EndToEnd.HeaderContractShapedCallRefines sat.certified.input.program sat.certified.shapes
  sat.certified.input.function sat.certified.input.declaration sat.certified.input.code
-/
#guard_msgs in
#check @sat.certified.refines

/-- Bounds on natural numbers. -/
structure Bounds where
  lower : Option Nat
  upper : Option Nat

/-- Whether `t` lies within the bounds of `c`. -/
def satNat (c : Bounds) (t : Nat) : Bool :=
  (c.lower.all fun x => x ≤ t) ∧ (c.upper.all fun y => t ≤ y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean satNat

/--
info: satNat.certified.refines : EndToEnd.HeaderContractShapedCallRefines satNat.certified.input.program
  satNat.certified.shapes satNat.certified.input.function satNat.certified.input.declaration satNat.certified.input.code
-/
#guard_msgs in
#check @satNat.certified.refines

/-- Whether `t + 1` is above the lower bound of `c` and `t` below its upper bound. -/
def satShift (c : Constraint) (t : Int) : Bool :=
  (c.lowerBound.all fun x => x ≤ t + 1) ∧ (c.upperBound.all fun y => t ≤ y)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point _jp.7 is not a let, a cases block on a byte or a return
  line: join point _jp.7 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean satShift

end CertiLean.Tactic.JoinContractTests
