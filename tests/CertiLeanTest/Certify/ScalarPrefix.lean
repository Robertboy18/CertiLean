/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a body whose spine starts with join points and field reads

`AccessRight.flags` reads the three `Bool` fields of its structure argument (scalar field reads,
`sproj`) between the join points of its spine and combines the words with `UInt32.lor`; the join
route with a prefix of join points and field reads certifies it at the inline-closure header
(`Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_header`, the claim
`ScalarShapedCallRefines` at `Closing.Input.headerProgram`). `AccessRight.pair`, whose join point
builds a pair that holds its borrowed parameter after the field reads, stays outside the route.
-/

namespace CertiLean.Tactic.ScalarPrefixTests

/-- Three permission bits. -/
structure AccessRight where
  read : Bool := false
  write : Bool := false
  execution : Bool := false

/-- The permission bits of an access right as a word. -/
def AccessRight.flags (acc : AccessRight) : UInt32 :=
  let r : UInt32 := if acc.read then 0x4 else 0
  let w : UInt32 := if acc.write then 0x2 else 0
  let x : UInt32 := if acc.execution then 0x1 else 0
  r.lor <| w.lor x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean AccessRight.flags

/--
info: AccessRight.flags.certified.refines : CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines
  (AccessRight.flags.certified.input.headerProgram AccessRight.flags.certified.inline_closure)
  (AccessRight.flags.certified.input.headerRuntime AccessRight.flags.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  (fun localId => none) (fun localId => []) [AccessRight.flags.certified.declaration]
  AccessRight.flags.certified.function AccessRight.flags.certified.declaration
  AccessRight.flags.certified.code
-/
#guard_msgs (whitespace := lax) in
#check @AccessRight.flags.certified.refines

/-- A pair of a borrowed natural number or zero by the read bit and the number or one by the
write bit. -/
def AccessRight.pair (acc : AccessRight) (n : @& Nat) : Nat × Nat :=
  let x := if acc.read then n else 0
  let y := if acc.write then n else 1
  (x, y)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let read.3 := sproj[0, 0] acc.1 is not an erased value, a small natural literal or a scalar literal
  line: join point _jp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes AccessRight.pair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean AccessRight.pair
example := (AccessRight.pair.certified.refines : EndToEnd.HeaderRouteModuleCallRefines
  { drops := false, closures := false, tags := true, scalars := true, arrays := false }
  _ _ _ _ _ (asked := []))

end CertiLean.Tactic.ScalarPrefixTests
