/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Scalar field reads under a `cases` on a byte parameter, through the shaped route

The module imports only `Init`. `Head.version` has the shape of
`Std.Http.Protocol.H1.Message.Head.version`: a function of a direction `dir` and a head whose type
depends on `dir`, which the Lean 4.35 compiler emits as a `cases` on the parameter `dir` (a byte,
which the C code tests with an `if`) whose two arms read the enumeration field `version` of the
head at its offset in each structure (`sproj[2, 1]` and `sproj[2, 0]`). `wordWhen` is a `cases`
on a `Bool` parameter whose arms are a `UInt32` field read and a literal.

The shaped route takes such a body as a candidate with field reads (`Shaped.candidate?` with
`Candidate.byteParameters`): the witness is `scalarCases` at the `cases` on the parameter
(`Shaped.scalarWitness`), whose arms are `projection` nodes, and the body is certified at claim
compiler IR → C refinement (`ScalarShapedCallRefines`, with the premises `ParametersShaped`, `ParametersClaimed`
and `ScalarHeapReady` at the entry, at the shape context that claims nothing) by
`Closing.Input.scalarShapedCallRefines_of_validateScalarShaped`, one kernel evaluation of
`BodyModule.validateScalarShaped`. The functions are examples: the validator and its closing
theorem hold for every body of this shape.

`synthPos` (the shape of the synthetic arm of `Lean.SourceInfo.getPos?`) reads the `Bool` field of
an object after an object `cases` and returns a constructor of a projected field after its
nonpersistent increment. The scalar validator has no increment, so the shaped route takes it as a
candidate with counted field reads (`Candidate.countedReads`): the witness is `objectTag` at the
`cases`, `value` at the read and the counted search's `body` below (`Shaped.countedReadsWitness`),
and the body is certified by compiler IR → C refinement (`CountedScalarShapedCallRefines`, with the premises
`ParametersShaped`, `CountsReady` and `ScalarHeapReady` at the entry) by
`Closing.Input.countedScalarShapedCallRefines_of_validateCountedScalarShaped`, one kernel
evaluation of `BodyModule.validateCountedScalarShaped`; the theorem holds for every body of this
shape. `wrapPos`, the same shape at a borrowed `Info` whose arm calls another function `wrap` of
the module, is certified on the module route, with `wrap` as a member that the counted validator
certifies (`CountedScalarShapedModuleCallRefines`, by
`Closing.Input.countedScalarShapedModuleCallRefines_of_members_linked`, with the same premises).
The counted route also handles `ownedWrapPos`, whose arms decrement the owned `Info`,
`bumpPos`, whose callee `bump` calls `Nat.add`, and `canonicalBump`, whose callee reads a
field. `infoPos` has the whole shape of `Lean.SourceInfo.getPos?`, with cases on the field
and on `canonicalOnly`. In `infoBumpPos` the arm under the latter calls `bump`.
-/

namespace CertiLeanTest.Certify.ScalarReadsByte

open CertiLean.CompCert.V318.Concrete.Runtime

/-- An HTTP version. -/
inductive Version where
  | v10
  | v11
  | v20

/-- Whether a head is received or sent. -/
inductive Direction where
  | receiving
  | sending

/-- The head of a request. -/
structure RequestHead where
  method : Nat
  uri : String
  version : Version

/-- The head of a response. -/
structure ResponseHead where
  status : Nat
  reason : String
  close : Bool
  version : Version

/-- The head of a message in a direction. -/
abbrev Head : Direction → Type
  | .receiving => RequestHead
  | .sending => ResponseHead

/-- The version of a head: a `cases` on the byte `dir` whose arms read a scalar field. -/
def Head.version {dir : Direction} (m : Head dir) : Version :=
  match dir, m with
  | .receiving, m => RequestHead.version m
  | .sending, m => ResponseHead.version m

/-- A record with a word. -/
structure Words where
  name : String
  word : UInt32

/-- The word when `on`, else `0`: a `cases` on a `Bool` parameter whose first arm reads a scalar
field. -/
def wordWhen (on : Bool) (w : Words) : UInt32 :=
  if on then w.word else 0

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Head.version

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Head.version.certified.refines Head.version.certified.total
example := (Head.version.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wordWhen
example := (wordWhen.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- A position that is original or synthetic, with a flag (the shape of `Lean.SourceInfo`). -/
inductive Info where
  | original (leading : String) (pos : Nat) (trailing : String) (endPos : Nat)
  | synthetic (pos : Nat) (endPos : Nat) (canonical := false)
  | none

/-- The position of a canonical synthetic `Info`. Its body is a `cases` on the object `info` whose
arm reads the scalar field `canonical` before its own `cases`, then increments the projected
`pos`. -/
def synthPos (info : Info) : Option Nat :=
  match info with
  | .synthetic (pos := pos) (canonical := true) .. => some pos
  | _ => none

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean synthPos

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms synthPos.certified.refines synthPos.certified.total
example := (synthPos.certified.refines : CountedScalarShapedCallRefines _ _ _ _ _ _ _ _)

/-- A successor that the compiler keeps as a call. -/
@[noinline] def bump (n : Nat) : Nat := n + 1

/-- The successor of the position of a canonical synthetic `Info`: the shape of `synthPos` whose
arm calls `bump`. -/
def bumpPos (info : Info) : Option Nat :=
  match info with
  | .synthetic (pos := pos) (canonical := true) .. => some (bump pos)
  | _ => none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ScalarReadsByte.bumpPos (witness cases [hole, value (leaf)], without node checks): let canonical.5 := sproj[2, 0] info.4; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes bumpPos

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bumpPos
example := (bumpPos.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := true, arrays := false }
    _ _ _ _ _ .none true
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries))

/-- An optional value that the compiler keeps as a call. -/
@[noinline] def wrap (n : Nat) : Option Nat := some n

/-- The shape of `bumpPos` whose arm calls `wrap`, at a borrowed `Info`: the body releases
nothing. -/
def wrapPos (info : @& Info) : Option Nat :=
  match info with
  | .synthetic (pos := pos) (canonical := true) .. => wrap pos
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wrapPos
example := (wrapPos.certified.refines : CountedScalarShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- `wrapPos` at an owned `Info`: the arms decrement it before the call and before `none`. -/
def ownedWrapPos (info : Info) : Option Nat :=
  match info with
  | .synthetic (pos := pos) (canonical := true) .. => wrap pos
  | _ => none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ScalarReadsByte.ownedWrapPos (witness cases [hole, rc (value (leaf))], without node checks): let canonical.4 := sproj[2, 0] info.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes ownedWrapPos

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ownedWrapPos
example := (ownedWrapPos.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := true, arrays := false }
    _ _ _ _ _ .none true (asked := []))

/-- Whether an `Info` is canonical synthetic: a read of the scalar field `canonical`. -/
@[noinline] def canonicalOf (info : Info) : Bool :=
  match info with
  | .synthetic (canonical := canonical) .. => canonical
  | _ => false

/-- The shape of `bumpPos` whose arm calls `canonicalOf`, which reads a field itself. -/
def canonicalBump (info : Info) : Option Nat :=
  match info with
  | .synthetic (pos := pos) (canonical := true) .. => if canonicalOf info then some pos else none
  | _ => none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ScalarReadsByte.canonicalBump (witness cases [hole, value (leaf)], without node checks): let canonical.5 := sproj[2, 0] info.4; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes canonicalBump

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean canonicalBump
example := (canonicalBump.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := true, arrays := false }
    _ _ _ _ _ .none true (asked := []))

/-- The position of an original `Info`, or of a synthetic one that is canonical or when
`canonicalOnly` is false (the shape of `Lean.SourceInfo.getPos?`). Its synthetic arm reads the
scalar field `canonical`, then has a `cases` on it and, below, one on the `Bool` parameter. -/
def infoPos (info : Info) (canonicalOnly := false) : Option Nat :=
  match info, canonicalOnly with
  | .original (pos := pos) .., _
  | .synthetic (pos := pos) (canonical := true) .., _
  | .synthetic (pos := pos) .., false => some pos
  | _, _ => none

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean infoPos

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms infoPos.certified.refines infoPos.certified.total
example := (infoPos.certified.refines : CountedScalarShapedCallRefines _ _ _ _ _ _ _ _)

/-- The shape of `infoPos` whose arm under the `cases` on the `Bool` parameter calls `bump`. -/
def infoBumpPos (info : Info) (canonicalOnly := false) : Option Nat :=
  match info, canonicalOnly with
  | .synthetic (pos := pos) (canonical := true) .., _ => some pos
  | .synthetic (pos := pos) .., false => some (bump pos)
  | _, _ => none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ScalarReadsByte.infoBumpPos (witness cases [hole, value (leaf)], without node checks): let canonical.6 := sproj[2, 0] info.4; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes infoBumpPos

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean infoBumpPos
example := (infoBumpPos.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := true, arrays := false }
    _ _ _ _ _ .none true
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries))

end CertiLeanTest.Certify.ScalarReadsByte
