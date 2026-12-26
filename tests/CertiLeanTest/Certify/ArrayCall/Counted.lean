/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.EarlierDecision
import CertiLeanTest.Certify.Verdict

/-!
# Calls of array externs beside comparisons, releases and copies

A body that reads an element of an array, tests the index by `Nat.decLt`, a comparison of
the contract registry, and returns the element or `0` (`getOr`) is no body of the array route,
whose profile has no contract of the comparison: the contract module route at the reads of the
`Array` table certifies it with the counts (`EndToEnd.CountedContractArrayModuleCallRefines`).
The same route certifies a body that reads the last element by `xs[xs.size - 1]!` (`lastOf`, the
body of `Array.back!`), whose read `Array.get!InternalBorrowed` (`lean_array_get_borrowed`) also
takes the `Inhabited` default: its contract admits the reads below the size.
A body that releases an array (`dec`) passes neither
`ContractLine.check` nor `ContractLine.checkCounted`, and the array route does not take it; the
counted route certifies it (`sizeOfPushed`).
The array route certifies `n` copies of `false` by `Array.replicate` (`falses`, the external
`lean_mk_array`) and `n` copies of a string (`copies`), whose source step increments the heap
element `n - 1` times (`lean_inc_ref_n`), at 1 to 65,537 copies; both claims hold with the counts,
and so does that of the value of a forced thunk (`forcedGet`).
-/

namespace CertiLeanTest.Certify.ArrayCall

/-- An element of an array at an index below its size, else `0`: the bound test calls `Nat.decLt`
and the read increments the element (`inc`), a count step. -/
def getOr (xs : Array Nat) (i : Nat) : Nat := if h : i < xs.size then xs[i] else 0

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ArrayCall.getOr.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? getOr

/-- The last element of an array, read by `xs[xs.size - 1]!` (the body of `Array.back!`): the
compiler reads it by `Array.get!InternalBorrowed` (`lean_array_get_borrowed`), whose first value
is the `Inhabited` default, after the Nat subtraction, and increments it (`inc`), a count step. -/
def lastOf (xs : Array Nat) : Nat := xs[xs.size - 1]!

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ArrayCall.lastOf.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? lastOf

/-- The size of an array after a push: the body releases the pushed array (`dec`). -/
def sizeOfPushed (xs : Array Nat) (a : Nat) : Nat := (xs.push a).size

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayCall.sizeOfPushed (witness hole, without node checks): let _x.3 := Array.push ◾ xs.1 a.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes sizeOfPushed

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean sizeOfPushed

example := (sizeOfPushed.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- `n` copies of `false`: one call of `Array.replicate` on a boxed scalar element. -/
def falses (n : Nat) : Array Bool := Array.replicate n false

/-- `n` copies of a string: one call of `Array.replicate` on a heap element, which the call
increments `n - 1` times. -/
def copies (n : Nat) (s : String) : Array String := Array.replicate n s

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.falses.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.replicate` steps on a heap element only at 1 to 65,537 copies
-/
#guard_msgs (drop warning, all) in
certilean? falses

/-- The claim of `falses`: the generated function, which calls the external `lean_mk_array`,
refines its body at the source model with the `Array` calls under the array tie and the counts,
at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines falses.certified.program
    falses.certified.function falses.certified.declaration falses.certified.code :=
  falses.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.copies.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.replicate` steps on a heap element only at 1 to 65,537 copies
-/
#guard_msgs (drop warning, all) in
certilean? copies

/-- The claim of `copies`: the generated function, which calls the external `lean_mk_array` on a
heap element, refines its body at the source model with the `Array` calls under the array tie and
the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines copies.certified.program
    copies.certified.function copies.certified.declaration copies.certified.code :=
  copies.certified.refines

/-- The value of a thunk: one call of `Thunk.get` (`lean_thunk_get_own`), which returns the value
of a forced thunk with one more reference. The step of `Thunk.get` in the table reads a forced
thunk only (`Source.Model.ArrayOp.thunkGet`), so the claim covers the runs whose thunk is forced;
a thunk that is not forced runs its closure, which no step of the table does. -/
def forcedGet (t : Thunk Nat) : Nat := t.get

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.forcedGet.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Thunk.get` steps only on a forced thunk
-/
#guard_msgs (drop warning, all) in
certilean? forcedGet

/-- The claim of `forcedGet`: the generated function, which calls the external
`lean_thunk_get_own`, refines its body at the source model with the `Array` calls under the tie of
the array route and the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines forcedGet.certified.program
    forcedGet.certified.function forcedGet.certified.declaration forcedGet.certified.code :=
  forcedGet.certified.refines

end CertiLeanTest.Certify.ArrayCall
