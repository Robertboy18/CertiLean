/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The wrapper route over a callee whose members have join points

`FileRight.flagsWrapped` is a wrapper of `FileRight.flagsOf`, the body of `IO.FileRight.flags`:
field reads, three calls of the member `AccessRight.flags`, literals and calls of `lean.h`
between them. The body of `AccessRight.flags` has join points (one per `if`), so the shape checker
does not take it; it is a leaf of the scalar-prefix route (`ScalarPrefix.prefixRead`), with the
claim `MemberCallRefines` of `CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees`. The
calls of the members of `FileRight.flagsOf` need no shape check of such a leaf: it has no result
shape, and its body only reads the heap, makes fixed-width literals and calls functions of `lean.h`
(`Closing.Input.memberCallsOf`, `Heap.checkModuleKeeping`, `storeFreeBodies`). So
`certilean` certifies `FileRight.flagsWrapped`, and `FileRight.flagsOf` itself, whose body
takes the place of the callee of a wrapper: the shaped route with field reads at the module of
`FileRight.flagsOf` and `AccessRight.flags`, with the same calls of members.

In `ModeFile.flagsWrapped`, a wrapper of `ModeFile.flagsOf`, a member calls a member: the body of
`ModeRight.flags` has a join point and calls `ModeRight.bits`, whose body has join points too. Both
are leaves of the scalar-prefix route; the claim of `ModeRight.bits` comes first, and that of
`ModeRight.flags` comes from it (`CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees`). So
`certilean` certifies `ModeFile.flagsWrapped` and `ModeFile.flagsOf`.

`NatRight.flagsWrapped` and `NatRight.flagsOf` are outside this route: the body validator leaves as
a hole the call of `NatRight.flagsOf` in the first and the call of the member `NatRight.bits` in
the second, since `NatRight.bits` computes on `Nat` (objects) rather than on fixed-width scalars
(`certilean_before_passes`). The counted route, one of the last passes, certifies both.
-/

namespace CertiLeanTest.Certify.WrapperPrefix

/-- Read, write and execution rights. -/
structure AccessRight where
  read : Bool := false
  write : Bool := false
  execution : Bool := false

/-- The bits of the rights, as `IO.AccessRight.flags`. -/
def AccessRight.flags (acc : AccessRight) : UInt32 :=
  let r : UInt32 := if acc.read then 0x4 else 0
  let w : UInt32 := if acc.write then 0x2 else 0
  let x : UInt32 := if acc.execution then 0x1 else 0
  r.lor <| w.lor x

/-- The rights of the user, the group and the others. -/
structure FileRight where
  user : AccessRight := {}
  group : AccessRight := {}
  other : AccessRight := {}

/-- The body of `IO.FileRight.flags`. -/
@[noinline] def FileRight.flagsOf (acc : FileRight) : UInt32 :=
  let u : UInt32 := acc.user.flags.shiftLeft 6
  let g : UInt32 := acc.group.flags.shiftLeft 3
  let o : UInt32 := acc.other.flags
  u.lor <| g.lor o

/-- A wrapper of `FileRight.flagsOf`. -/
def FileRight.flagsWrapped (acc : FileRight) : UInt32 := FileRight.flagsOf acc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean FileRight.flagsWrapped

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean FileRight.flagsOf

/-- Rights with `Nat` bits. -/
structure NatRight where
  read : Bool := false
  write : Bool := false

/-- The bits of the rights, as a `Nat`. -/
def NatRight.bits (acc : NatRight) : Nat :=
  let r : Nat := if acc.read then 2 else 0
  let w : Nat := if acc.write then 1 else 0
  r + w

/-- The sum of the bits of two rights. -/
@[noinline] def NatRight.flagsOf (first second : NatRight) : Nat :=
  first.bits + second.bits

/-- A wrapper of `NatRight.flagsOf`. -/
def NatRight.flagsWrapped (first second : NatRight) : Nat := NatRight.flagsOf first second

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.WrapperPrefix.NatRight.flagsWrapped (witness hole, without node checks): let _x.17 := CertiLeanTest.Certify.WrapperPrefix.NatRight.flagsOf first.15 second.16; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes NatRight.flagsWrapped

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean NatRight.flagsWrapped
open CertiLean.CompCert.V318.Concrete.Runtime in
example := (NatRight.flagsWrapped.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
    (Contract.registry ++ Contract.NatArith.family.entries))

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.WrapperPrefix.NatRight.flagsOf (witness hole, without node checks): let _x.12 := CertiLeanTest.Certify.WrapperPrefix.NatRight.bits first.10; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes NatRight.flagsOf

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean NatRight.flagsOf
open CertiLean.CompCert.V318.Concrete.Runtime in
example := (NatRight.flagsOf.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
    (Contract.registry ++ Contract.NatArith.family.entries))

/-- Rights with a sticky bit. -/
structure ModeRight where
  read : Bool := false
  write : Bool := false
  execution : Bool := false
  sticky : Bool := false

/-- The bits of the rights without the sticky bit. -/
@[noinline] def ModeRight.bits (acc : ModeRight) : UInt32 :=
  let r : UInt32 := if acc.read then 0x4 else 0
  let w : UInt32 := if acc.write then 0x2 else 0
  let x : UInt32 := if acc.execution then 0x1 else 0
  r.lor <| w.lor x

/-- The bits of the rights with the sticky bit: a call of the member `ModeRight.bits`. -/
@[noinline] def ModeRight.flags (acc : ModeRight) : UInt32 :=
  let s : UInt32 := if acc.sticky then 0x8 else 0
  s.lor acc.bits

/-- The rights of the user and the group. -/
structure ModeFile where
  user : ModeRight := {}
  group : ModeRight := {}

/-- The bits of the rights of the user and the group. -/
@[noinline] def ModeFile.flagsOf (acc : ModeFile) : UInt32 :=
  let u : UInt32 := acc.user.flags.shiftLeft 4
  let g : UInt32 := acc.group.flags
  u.lor g

/-- A wrapper of `ModeFile.flagsOf`. -/
def ModeFile.flagsWrapped (acc : ModeFile) : UInt32 := ModeFile.flagsOf acc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ModeFile.flagsWrapped

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ModeFile.flagsOf

end CertiLeanTest.Certify.WrapperPrefix
