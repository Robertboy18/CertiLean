/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.EarlierDecision
import CertiLeanTest.Certify.Verdict

/-!
# Tagged boxes before `Array` calls

An element of type `UInt8`, `UInt16`, `UInt32` or `Bool` (a `UInt8` in the IR) that a body stores
in an array is boxed first (`let y := box x`). The box of such a scalar is its tagged word
(`lean_box`), with no allocation, and it leaves the source state unchanged
(`state_eq_of_taggedBoxType`), so `ContractLine.checkValue` takes it at these types
(`taggedBoxType?`) and the plain and counted line routes step it
(`LocatedRecursiveWith.taggedBoxLet_at`). The array route, the counted array route and the array
module route then certify the body; the claim covers every such body, not these examples.

`pushByte`, `pushHalf`, `pushWord32` and `pushFlag` push a boxed scalar of each type. `quad` builds
the vector of four bytes of a structure (the body of `Std.Net.IPv4Addr.ofParts`), and `oct` the
vector of eight `UInt16`s (`Std.Net.IPv6Addr.ofParts`). `dupByte` returns the pushed array twice,
so it increments it, and the array route certifies it under the counts. `Marks.mark` sets a flag of
an array of flags in a structure indexed by its size, whose index the compiler erases (the shape
of the cache of `Std.Sat.AIG.toCNF`): the array module route certifies the wrapper and its copy.

The box of a `UInt64` allocates (`lean_box_uint64`), which the line check does not take, so the
array route rejects `pushWord` (`certilean_before_passes`). The counted route certifies it.
-/

namespace CertiLeanTest.Certify.ArrayBox

/-- `xs` with the byte `a` pushed: the body boxes `a` before `Array.push`. -/
def pushByte (xs : Array UInt8) (a : UInt8) : Array UInt8 := xs.push a

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayBox.pushByte.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? pushByte

/-- The claim of `pushByte`: the generated function refines its body at the source model with the
`Array` calls under the array tie, at every ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines pushByte.certified.program pushByte.certified.function
    pushByte.certified.declaration pushByte.certified.code :=
  pushByte.certified.refines

/-- `pushByte` at `UInt16`. -/
def pushHalf (xs : Array UInt16) (a : UInt16) : Array UInt16 := xs.push a

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayBox.pushHalf.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``pushHalf

/-- `pushByte` at `UInt32`. -/
def pushWord32 (xs : Array UInt32) (a : UInt32) : Array UInt32 := xs.push a

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayBox.pushWord32.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``pushWord32

/-- `pushByte` at `Bool`, a `UInt8` in the IR. -/
def pushFlag (xs : Array Bool) (b : Bool) : Array Bool := xs.push b

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayBox.pushFlag.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``pushFlag

/-- Four bytes in a vector, the field of a structure. -/
structure Quad where
  octets : Vector UInt8 4

/-- The literal of four bytes: `Array.mkEmpty` and four pushes of boxed bytes. -/
def quad (a b c d : UInt8) : Quad := { octets := #v[a, b, c, d] }

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayBox.quad.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? quad

/-- Eight `UInt16`s in a vector, the field of a structure. -/
structure Oct where
  segments : Vector UInt16 8

/-- The literal of eight `UInt16`s. -/
def oct (a b c d e f g h : UInt16) : Oct := { segments := #v[a, b, c, d, e, f, g, h] }

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayBox.oct.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``oct

/-- `xs` with the byte `a` pushed, twice in a pair: the body increments the pushed array. -/
def dupByte (xs : Array UInt8) (a : UInt8) : Array UInt8 × Array UInt8 :=
  let ys := xs.push a
  (ys, ys)

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayBox.dupByte.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? dupByte

/-- The claim of `dupByte`: the generated function refines its body at the source model with the
`Array` calls under the array tie and the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines dupByte.certified.program
    dupByte.certified.function dupByte.certified.declaration dupByte.certified.code :=
  dupByte.certified.refines

/-- Flags, one for each of `n` items. -/
structure Marks (n : Nat) where
  marks : Array Bool
  hmarks : marks.size = n

/-- `cache` with the flag of `idx` set: the compiler erases `n`, so the wrapper calls its copy
`Marks.mark._redArg`, which boxes `true` before `Array.set`. -/
def Marks.mark {n : Nat} (cache : Marks n) (idx : Nat) (h : idx < n) : Marks n :=
  have : idx < cache.marks.size := by have := cache.hmarks; omega
  { cache with marks := cache.marks.set idx true, hmarks := by simp [cache.hmarks] }

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayBox.Marks.mark.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? Marks.mark

/-- The claim of `Marks.mark`: the generated function refines its body at the source model with
the `Array` calls under the calls of the module of the wrapper and its copy (the declarations `P`)
and the array tie, at every ghost. -/
example : ∃ P, CertiLean.EndToEnd.ArrayModuleCallRefines Marks.mark.certified.program P
    Marks.mark.certified.function Marks.mark.certified.declaration Marks.mark.certified.code :=
  ⟨_, Marks.mark.certified.refines⟩

/-- `pushByte` at `UInt64`, whose box allocates: the line check does not take it, the counted route
does. -/
def pushWord (xs : Array UInt64) (a : UInt64) : Array UInt64 := xs.push a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayBox.pushWord (witness value (hole), without node checks): let _x.4 := Array.push ◾ xs.1 _uniq.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pushWord

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean pushWord

example := (pushWord.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

end CertiLeanTest.Certify.ArrayBox
