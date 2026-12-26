/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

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
* `bump` jumps with a literal to a join point that calls `Nat.add`, a Nat arithmetic call of
  the header with no comparison: `Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked`
  gives its claim `HeaderNatArithShapedCallRefines`;
* `pick` has no object `cases`: its join point after a `cases` on the byte of a comparison of
  `x` calls `Nat.add`, and the route takes it at the empty shape context with the same claim;
* `pickW` and `satW` take a parameter they do not use: they compile to a wrapper that passes the
  other parameters to its `_redArg` callee, whose body is that of `pick` or `sat`;
  `Closing.Input.CalleeEntryReady.joinHeaderCallerRefines` gives their claims over the module of
  the callee, `HeaderNatArithShapedModuleCallRefines` and `HeaderContractShapedModuleCallRefines`,
  from the premises `Closing.Input.JoinHeaderPremises` that the route builds for the wrapper
  (`pickW.certified.premises`, whose callee claim is the certificate theorem of the callee; the claim
  of `pickW` follows from it again below);
* `satShift` also calls `Int.add`, which is not a comparison of the contract registry; it is
  decided again without the routes of the inline-closure header and keeps the rejection of the
  callee route;
* `pickBig` is `pick` with the weight `2 ^ 32`, at least `UInt32.size`, which the generated C
  builds with `lean_uint64_to_nat`: no body validator has a step for that `let`, so the join route
  does not take the body and it keeps the rejection of the selection.
-/

namespace CertiLean.Tactic.JoinContractTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family Contract.IntArith.family)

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

/-- One more than a weight chosen by the case of `x`. -/
def bump (x : Option UInt32) : Nat :=
  (match x with | some _ => 7 | none => 2) + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bump

/--
info: bump.certified.refines : EndToEnd.HeaderNatArithShapedCallRefines bump.certified.input.program bump.certified.shapes
  bump.certified.input.function bump.certified.input.declaration bump.certified.input.code
-/
#guard_msgs in
#check @bump.certified.refines

/-- One more than a weight chosen by a comparison of the byte `x`. -/
def pick (x : UInt8) : Nat :=
  (if x < 7 then 42 else 5) + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pick

/--
info: pick.certified.refines : EndToEnd.HeaderNatArithShapedCallRefines pick.certified.input.program pick.certified.shapes
  pick.certified.input.function pick.certified.input.declaration pick.certified.input.code
-/
#guard_msgs in
#check @pick.certified.refines

/-- `pick x`, beside a flag that it does not read. -/
def pickW (_flag : Bool) (x : UInt8) : Nat :=
  (if x < 7 then 42 else 5) + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickW

/--
info: pickW.certified.refines : EndToEnd.HeaderNatArithShapedModuleCallRefines pickW.certified.input.program
  pickW.certified.shapes [pickW.certified.callee.CertiLean.Tactic.JoinContractTests.pickW._redArg.declaration]
  pickW.certified.function pickW.certified.declaration pickW.certified.code
-/
#guard_msgs in
#check @pickW.certified.refines

/-- `sat c t`, beside a flag that it does not read. -/
def satW (_flag : Bool) (c : Constraint) (t : Int) : Bool :=
  (c.lowerBound.all fun x => x ≤ t) ∧ (c.upperBound.all fun y => t ≤ y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean satW

/--
info: satW.certified.refines : EndToEnd.HeaderContractShapedModuleCallRefines satW.certified.input.program
  satW.certified.shapes [satW.certified.callee.CertiLean.Tactic.JoinContractTests.satW._redArg.declaration]
  satW.certified.function satW.certified.declaration satW.certified.code
-/
#guard_msgs in
#check @satW.certified.refines

/-! `pickW.certified.premises` is the instance of `Closing.Input.JoinHeaderPremises` that the route
builds for `pickW` over its callee `pickW._redArg`. Its callee claim is the certificate theorem of
the callee, `pickW.certified.callee.<callee>.refines`, not a hypothesis (the check below reads the
definition). `Closing.Input.CalleeEntryReady.joinHeaderCallerRefines` gives the claim of `pickW`
from it again, at every entry world and entry heap. -/

open Lean in
run_meta do
  let some (.defnInfo info) := (← getEnv).find? ``pickW.certified.premises
    | throwError "no definition pickW.certified.premises"
  let callee :=
    ``pickW.certified.callee.CertiLean.Tactic.JoinContractTests.pickW._redArg.refines
  unless info.value.getAppFn.constName? == some ``EndToEnd.Closing.Input.JoinHeaderPremises.mk &&
      info.value.getAppArgs[8]? == some (mkConst callee) do
    throwError "the callee claim of pickW.certified.premises is not {callee}"

/-- The claim of `pickW` from its constructed premises. -/
example : type_of% @pickW.certified.refines :=
  EndToEnd.Closing.Input.CalleeEntryReady.joinHeaderCallerRefines pickW.certified.entry_ready
    pickW.certified.premises rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pickW.certified.premises

/-- Whether `t + 1` is above the lower bound of `c` and `t` below its upper bound. -/
def satShift (c : Constraint) (t : Int) : Bool :=
  (c.lowerBound.all fun x => x ≤ t + 1) ∧ (c.upperBound.all fun y => t ≤ y)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point _jp.7 is not a let, a cases block on a byte or a return
  line: join point _jp.7 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes satShift

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean satShift
example := fun value typed => (satShift.certified.refines value typed :
  EndToEnd.HeaderRouteTablesModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ (asked := Contract.registry ++ Contract.IntArith.family.entries))

/-- `pick x` with a weight at least `UInt32.size`. -/
def pickBig (x : UInt8) : Nat :=
  (if x < 7 then 42 else 4294967296) + 1

/--
error: certilean: S (selection): no fragment accepts the body of CertiLean.Tactic.JoinContractTests.pickBig:
  return: the body starts with join point _jp.2, not a return
  straightLine: join point _jp.2 is not a let or a return
  casesLine: join point _jp.2 is not a let, a cases block on a byte or a return
  line: join point _jp.2 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickBig
example := (pickBig.certified.refines : EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
  (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLean.Tactic.JoinContractTests
