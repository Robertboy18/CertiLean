/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict

/-!
# Calls that write an array in place on the array route

These pins record the verdict of an update by `Array.set` (in place on an exclusive array whose old
element is a scalar), of the same update at a `USize` index by `Array.uset` (`usetAt`), of a pop by
`Array.pop` (`popLast`, in place on an exclusive array that is empty or whose last element is a
scalar) and of an exchange of two elements by `Array.swap` (`swapTwo`, in place on an exclusive
array) and by `Array.swapIfInBounds` (`swapIfTwo`, in place on an exclusive array when both indices
are below the size, the array kept otherwise), which the array route of `ArrayCall` certifies, and
so the bodies of `Vector.pop`, `Vector.swap` and `Vector.swapIfInBounds` (`vecPop`, `vecSwap`,
`vecSwapIf`), whose size proofs are erased.
-/

namespace CertiLeanTest.Certify.ArrayCall

/-- The update of an array: one call of `Array.set`. -/
def setAt (xs : Array Nat) (i v : Nat) (h : i < xs.size) : Array Nat := xs.set i v h

/-- The update of an array at a `USize` index: one call of `Array.uset`. -/
def usetAt (xs : Array Nat) (i : USize) (v : Nat) (h : i.toNat < xs.size) : Array Nat :=
  xs.uset i v h

/-- An array without its last element: one call of `Array.pop`. -/
def popLast (xs : Array Nat) : Array Nat := xs.pop

/-- Two elements of an array exchanged: one call of `Array.swap`. -/
def swapTwo (xs : Array Nat) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) : Array Nat :=
  xs.swap i j hi hj

/-- Two elements of an array exchanged when both indices are below the size: one call of
`Array.swapIfInBounds`. -/
def swapIfTwo (xs : Array Nat) (i j : Nat) : Array Nat := xs.swapIfInBounds i j

/-- The body of `Vector.swapIfInBounds`: one call of `Array.swapIfInBounds` under the size
proof. -/
def vecSwapIf {α : Type} {n : Nat} (xs : Vector α n) (i j : Nat) : Vector α n :=
  ⟨xs.toArray.swapIfInBounds i j, by simp⟩

/-- The body of `Vector.pop`: one call of `Array.pop` under the size proof. -/
def vecPop {α : Type} {n : Nat} (xs : Vector α n) : Vector α (n - 1) := ⟨xs.toArray.pop, by simp⟩

/-- The body of `Vector.swap`: one call of `Array.swap` under the size proof. -/
def vecSwap {α : Type} {n : Nat} (xs : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) :
    Vector α n :=
  ⟨xs.toArray.swap i j (by simp [hi]) (by simp [hj]), by simp⟩

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.setAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? setAt

/-- The claim of `setAt`: the generated function, which calls the external `lean_array_fset`,
refines its body at the source model with the `Array` calls under the array tie, at every ghost;
the source step of `Array.set` is the write in place on an exclusive array over a scalar element,
so the claim is silent at a shared array or a pointer element. -/
example : CertiLean.EndToEnd.ArrayCallRefines setAt.certified.program
    setAt.certified.function setAt.certified.declaration setAt.certified.code :=
  setAt.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.usetAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? usetAt

/-- The claim of `usetAt`: the generated function, which calls the external `lean_array_uset` on
the `size_t` index, refines its body at the source model with the `Array` calls under the array
tie, at every ghost; the source step of `Array.uset` is the write in place on an exclusive array
over a scalar element, so the claim is silent at a shared array or a pointer element. -/
example : CertiLean.EndToEnd.ArrayCallRefines usetAt.certified.program
    usetAt.certified.function usetAt.certified.declaration usetAt.certified.code :=
  usetAt.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.popLast.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.pop` steps only in place (count one, empty or a scalar last element)
-/
#guard_msgs (drop warning, all) in
certilean? popLast

/-- The claim of `popLast`: the generated function, which calls the external `lean_array_pop`,
refines its body at the source model with the `Array` calls under the array tie, at every ghost;
the source step of `Array.pop` is the pop in place on an exclusive array that is empty or whose
last element is a scalar, so the claim is silent at a shared array or a pointer element. -/
example : CertiLean.EndToEnd.ArrayCallRefines popLast.certified.program
    popLast.certified.function popLast.certified.declaration popLast.certified.code :=
  popLast.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.swapTwo.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.swap` steps only in place (count one)
-/
#guard_msgs (drop warning, all) in
certilean? swapTwo

/-- The claim of `swapTwo`: the generated function, which calls the external `lean_array_fswap`,
refines its body at the source model with the `Array` calls under the array tie, at every ghost;
the source step of `Array.swap` is the exchange in place on an exclusive array, so the claim is
silent at a shared array. -/
example : CertiLean.EndToEnd.ArrayCallRefines swapTwo.certified.program
    swapTwo.certified.function swapTwo.certified.declaration swapTwo.certified.code :=
  swapTwo.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.vecPop.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.pop` steps only in place (count one, empty or a scalar last element)
-/
#guard_msgs (drop warning, all) in
certilean? vecPop

/-- The claim of `vecPop`, the body of `Vector.pop`: the generated function, which calls the
external `lean_array_pop`, refines its body at the source model with the `Array` calls under the
array tie, at every ghost (the size proof is erased). -/
example : CertiLean.EndToEnd.ArrayCallRefines vecPop.certified.program
    vecPop.certified.function vecPop.certified.declaration vecPop.certified.code :=
  vecPop.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.vecSwap.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.swap` steps only in place (count one)
-/
#guard_msgs (drop warning, all) in
certilean? vecSwap

/-- The claim of `vecSwap`, the body of `Vector.swap`: the generated function, which calls the
external `lean_array_fswap`, refines its body at the source model with the `Array` calls under
the array tie, at every ghost (the bound and size proofs are erased). -/
example : CertiLean.EndToEnd.ArrayCallRefines vecSwap.certified.program
    vecSwap.certified.function vecSwap.certified.declaration vecSwap.certified.code :=
  vecSwap.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.swapIfTwo.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.swapIfInBounds` steps in bounds only in place (count one)
-/
#guard_msgs (drop warning, all) in
certilean? swapIfTwo

/-- The claim of `swapIfTwo`: the generated function, which calls the external `lean_array_swap`,
refines its body at the source model with the `Array` calls under the array tie, at every ghost;
the source step of `Array.swapIfInBounds` is the exchange in place on an exclusive array when both
indices are below its size and keeps the state otherwise, so the claim is silent at a shared array
with both indices below its size. -/
example : CertiLean.EndToEnd.ArrayCallRefines swapIfTwo.certified.program
    swapIfTwo.certified.function swapIfTwo.certified.declaration swapIfTwo.certified.code :=
  swapIfTwo.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.vecSwapIf.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.swapIfInBounds` steps in bounds only in place (count one)
-/
#guard_msgs (drop warning, all) in
certilean? vecSwapIf

/-- The claim of `vecSwapIf`, the body of `Vector.swapIfInBounds`: the generated function, which
calls the external `lean_array_swap`, refines its body at the source model with the `Array` calls
under the array tie, at every ghost (the size proof is erased). -/
example : CertiLean.EndToEnd.ArrayCallRefines vecSwapIf.certified.program
    vecSwapIf.certified.function vecSwapIf.certified.declaration vecSwapIf.certified.code :=
  vecSwapIf.certified.refines

end CertiLeanTest.Certify.ArrayCall
