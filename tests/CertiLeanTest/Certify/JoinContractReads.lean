/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on join points with scalar field reads and comparison calls

A structure equality compiles to join points whose bodies read a scalar field with `sproj` and
call a comparison of the contract registry (`Nat.decEq`) on the object fields. The theorem for
this construct is general: for every body that `Closing.joinShapedCallsBodyWith` accepts at a
shape context with the `let` check `joinStepCheck` of the contract profile or
`ScalarPrefix.readCheck`, `Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked`
gives the claim `HeaderContractScalarShapedCallRefines` at every entry world and entry heap. This
file pins one example of each side of the route:
* `cfgEq` compares a `Bool` field and two `Nat` fields: `cfgEq.certified.refines` is its
  `HeaderContractScalarShapedCallRefines`;
* `bumpIf` also calls `Nat.add`, which is not a comparison of the contract registry: the route
  does not take its body and it keeps the rejection of the selection.
-/

namespace CertiLean.Tactic.JoinContractReadsTests

/-- A configuration with one scalar field and two object fields. -/
structure Cfg where
  flag : Bool
  size : Nat
  depth : Nat

/-- Field-wise equality of two configurations. -/
def cfgEq (a b : Cfg) : Bool := a.flag == b.flag && a.size == b.size && a.depth == b.depth

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean cfgEq

/--
info: cfgEq.certified.refines : EndToEnd.HeaderContractScalarShapedCallRefines cfgEq.certified.input.program
  cfgEq.certified.shapes cfgEq.certified.input.function cfgEq.certified.input.declaration cfgEq.certified.input.code
-/
#guard_msgs in
#check @cfgEq.certified.refines

/-- A flag and a size. -/
structure Pair where
  flag : Bool
  size : Nat

/-- A comparison after an addition. -/
def bumpIf (p : Pair) (n : Nat) : Bool :=
  (p.flag && p.size == n) || p.size + 1 == n

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let flag.3 := sproj[1, 0] p.1 is not an erased value, a small natural literal or a scalar literal
  line: join point _jp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean bumpIf

end CertiLean.Tactic.JoinContractReadsTests
