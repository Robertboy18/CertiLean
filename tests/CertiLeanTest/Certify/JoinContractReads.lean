/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on join points with scalar field reads and comparison calls

A structure equality compiles to join points whose bodies read a scalar field with `sproj` and
call a comparison of the contract registry (`Nat.decEq`) on the object fields. The theorems for
this construct are general: for every body that `Closing.joinShapedCallsBodyWith` accepts at a
shape context with the `let` check `joinStepCheck` of the contract profile or
`ScalarPrefix.readCheck`, `Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked`
gives the claim `HeaderContractScalarShapedCallRefines` at every entry world and entry heap, and
for every such body that also calls Nat arithmetic of `lean.h`,
`Closing.Input.CalleeEntryReady.joinNatArithReadsDataRefines_linked` gives the claim
`HeaderNatArithScalarShapedCallRefines`. This file pins examples of each side of the route:
* `cfgEq` compares a `Bool` field and two `Nat` fields: `cfgEq.certified.refines` is its
  `HeaderContractScalarShapedCallRefines`;
* `bumpIf` also calls `Nat.add` and releases its result with a `dec` after the comparison, which
  the body check of the route does not take: it has the rejection of the selection there
  (`certilean_before_passes`), and the counted route, one of the last passes, certifies it;
* `stampEq` compares an `Int` field and a `UInt32` field with no join point: the route takes a
  body with no join point that reads scalar or `usize` fields and calls comparisons of the contract
  registry (`JoinShaped.callsCandidate`), which the contract route at the inline-closure header
  leaves to it, and `stampEq.certified.refines` is again its `HeaderContractScalarShapedCallRefines`;
* `stampTick` reads a `UInt32` field, compares it and returns a `Nat.add`, with no join point, and
  `stampAfter` compares both fields of two stamps before the addition: the route takes these bodies
  too (`JoinShaped.callsCandidate` admits Nat arithmetic beside the field reads) and their
  `certified.refines` is `HeaderNatArithScalarShapedCallRefines`;
* `stampNext` compares the result of its `Nat.add` and releases it with a `dec`: the join route
  does not take it, and the contract module route takes it at the inline-closure header as a body
  whose field reads in front are followed by checked drops (`EndToEnd.countedReadsBody`), for
  which `Closing.Input.CalleeEntryReady.countedDropsNatArithReadsCallRefines_linked` gives
  `HeaderCountedDropsNatArithScalarCallRefines` for every program and such body;
  `stampNext.certified.refines` is that claim;
* `stampBump` also reads the closed term of an `Int` literal and an `Int` field first: the
  earlier routes reject it (`certilean_before_passes`), and the counted route, one of the last
  passes, certifies it.
-/
namespace CertiLean.Tactic.JoinContractReadsTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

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
certilean_before_passes bumpIf

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bumpIf
example := (bumpIf.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- A time stamp: seconds and nanoseconds, a scalar field. -/
structure Stamp where
  sec : Int
  nsec : UInt32

/-- Field-wise equality of two time stamps, with no join point. -/
def stampEq (a b : Stamp) : Bool := a.sec == b.sec && a.nsec == b.nsec

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean stampEq

/--
info: stampEq.certified.refines : EndToEnd.HeaderContractScalarShapedCallRefines stampEq.certified.input.program
  stampEq.certified.shapes stampEq.certified.input.function stampEq.certified.input.declaration
  stampEq.certified.input.code
-/
#guard_msgs in
#check @stampEq.certified.refines

/-- The successor of `n` when the nanoseconds of `a` are zero, else zero. -/
def stampTick (a : Stamp) (n : Nat) : Nat := if a.nsec == 0 then n + 1 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean stampTick

/--
info: stampTick.certified.refines : EndToEnd.HeaderNatArithScalarShapedCallRefines stampTick.certified.input.program
  stampTick.certified.shapes stampTick.certified.input.function stampTick.certified.input.declaration
  stampTick.certified.input.code
-/
#guard_msgs in
#check @stampTick.certified.refines

/-- The successor of `n` when two time stamps are equal, else zero. -/
def stampAfter (a b : Stamp) (n : Nat) : Nat :=
  if a.sec == b.sec && a.nsec == b.nsec then n + 1 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean stampAfter

/--
info: stampAfter.certified.refines : EndToEnd.HeaderNatArithScalarShapedCallRefines stampAfter.certified.input.program
  stampAfter.certified.shapes stampAfter.certified.input.function stampAfter.certified.input.declaration
  stampAfter.certified.input.code
-/
#guard_msgs in
#check @stampAfter.certified.refines

/-- Whether the nanoseconds of a time stamp are zero and the successor of a number is two. -/
def stampNext (a : Stamp) (n : Nat) : Bool := a.nsec == 0 && n + 1 == 2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean stampNext

/--
info: stampNext.certified.refines : EndToEnd.HeaderCountedDropsNatArithScalarCallRefines stampNext.certified.program
  (List.map EndToEnd.Closing.Input.declaration [stampNext.certified.input]) stampNext.certified.function
  stampNext.certified.declaration stampNext.certified.code
-/
#guard_msgs in
#check @stampNext.certified.refines

/-- Whether a time stamp is zero, and the successor of a number is two. -/
def stampBump (a : Stamp) (n : Nat) : Bool := a.sec == 0 && a.nsec == 0 && n + 1 == 2

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.JoinContractReadsTests.stampBump (witness value (hole), without node checks): let nsec.6 := sproj[1, 0] a.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean_before_passes stampBump

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean stampBump
example := (stampBump.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLean.Tactic.JoinContractReadsTests
