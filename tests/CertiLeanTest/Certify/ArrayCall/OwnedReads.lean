/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict

/-!
# Reads that return an array element with one more reference on the array route

A body that reads an element by `Array.getInternal`, `Array.uget` or `Array.get!Internal`, which
return it with one more reference, has a program that defines an owned read: the array route of
`ArrayCall` certifies it at `counted = true` (`pushGet`, `pushUget`, `pushBang`), and so the body of
`Array.swapAt`, which reads by `Array.getInternal`, writes by `Array.set` and returns the pair
(`swapIn`; `vectorSwapIn` with the body of `Vector.swapAt`).
-/

namespace CertiLeanTest.Certify.ArrayCall

/-- An element of an array, pushed onto the array: the array is owned, so the compiler reads the
element by `Array.getInternal` (`lean_array_fget`), which returns it with one more reference, and
the body has no count step. -/
def pushGet (xs : Array Nat) (i : Fin xs.size) : Array Nat := xs.push xs[i]

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.pushGet.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? pushGet

/-- The claim of `pushGet`: the generated function, which calls the externals `lean_array_fget`
and `lean_array_push`, refines its body at the source model with the `Array` calls under the
array tie and the counts, at every ghost: the program defines an owned read, so the array route
is counted. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines pushGet.certified.program
    pushGet.certified.function pushGet.certified.declaration pushGet.certified.code :=
  pushGet.certified.refines

/-- The same at a `USize` index: the compiler reads the element by `Array.uget`
(`lean_array_uget`), which returns it with one more reference. -/
def pushUget (xs : Array Nat) (i : {i : USize // i.toNat < xs.size}) : Array Nat :=
  xs.push (xs.uget i.1 i.2)

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.pushUget.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? pushUget

/-- The claim of `pushUget`: the generated function, which calls the externals `lean_array_uget`
on the `size_t` index and `lean_array_push`, refines its body at the source model with the `Array`
calls under the array tie and the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines pushUget.certified.program
    pushUget.certified.function pushUget.certified.declaration pushUget.certified.code :=
  pushUget.certified.refines

/-- The same with a default value: the compiler reads the element by `Array.get!Internal`
(`lean_array_get`), which tests the index and returns the element with one more reference. -/
def pushBang (xs : Array Nat) (i : Nat) : Array Nat := xs.push xs[i]!

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.pushBang.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? pushBang

/-- The claim of `pushBang`: the generated function, which calls the externals `lean_array_get` on
the default value and `lean_array_push`, refines its body at the source model with the `Array`
calls under the array tie and the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines pushBang.certified.program
    pushBang.certified.function pushBang.certified.declaration pushBang.certified.code :=
  pushBang.certified.refines

/-- A swap of an element of an array, with the body of `Array.swapAt`: the element is read by
`Array.getInternal` (`lean_array_fget`), which returns it with one more reference, the array is
written by `Array.set`, and the pair is a constructor. The type parameter and the proof are
erased parameters of the compiled body. -/
@[inline] def swapIn (xs : Array α) (i : Nat) (v : α) (hi : i < xs.size := by get_elem_tactic) :
    α × Array α :=
  let e := xs[i]
  let xs' := xs.set i v
  (e, xs')

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.swapIn.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? swapIn

/-- The claim of `swapIn`: the generated function, which calls the externals `lean_array_fget`
and `lean_array_fset` and allocates the pair, refines its body at the source model with the
`Array` calls under the array tie and the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines swapIn.certified.program
    swapIn.certified.function swapIn.certified.declaration swapIn.certified.code :=
  swapIn.certified.refines

/-- The same swap at a vector, with the body of `Vector.swapAt`: a vector is represented by its
array, so the compiled body is that of `swapIn`, with the length as one more parameter, borrowed
and unused. -/
@[inline] def vectorSwapIn (xs : Vector α n) (i : Nat) (x : α)
    (hi : i < n := by get_elem_tactic) : α × Vector α n :=
  let a := xs.toArray.swapAt i x (by simpa using hi)
  ⟨a.fst, a.snd, by simp [a]⟩

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.vectorSwapIn.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? vectorSwapIn

end CertiLeanTest.Certify.ArrayCall
