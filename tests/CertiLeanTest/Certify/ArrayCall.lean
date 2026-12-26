/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.EarlierDecision
import CertiLeanTest.Certify.Verdict

/-!
# Calls of array externs on the array route of `certilean`

The source model `Source.Model.prims` has no rule for an array extern, so the body validator
under the profile of the callee route (`BodyProfile.dispatcher`) keeps a hole at a call of one.
The array route takes a body whose holes all call `Array.mkEmpty`, `Array.emptyWithCapacity`,
`Array.push` or `Array.size`: it searches the body again under `BodyProfile.array`, whose `arrayCall` node checks
the calls of the table against the definitions of the program at their C names
(`ArrayCallees.ofNodup`), and `refines` states `ArrayCallRefines`, the claim at the source model
with the `Array` calls (`Source.Model.prims.withArrayCalls`) under the array tie
(`Closing.Input.CalleeEntryReady.arrayCallRefines`), where the call of an operation is its step:
`Array.mkEmpty` allocates an empty array at a fresh address, `Array.push` appends to it and
`Array.size` returns its size; the C function of every operation is an `EF_external` call under
its contract (`lean_array_get_size` for `Array.size`).

These pins record the verdict of the literals `#[a]` and `#[a, b]`, of a call of `Array.size`, of
a read of an element that the body only reads (`Array.getInternalBorrowed`, whose erased proof
argument is its last), of an update by `Array.set` (in place on an exclusive array whose old
element is a scalar), of the same update at a `USize` index by `Array.uset` (`usetAt`) and of
the unboxed size `Array.usize` (a `USize` result), of a pop by `Array.pop` (`popLast`, in
place on an exclusive array that is empty or whose last element is a scalar) and of an exchange
of two elements by `Array.swap` (`swapTwo`, in place on an exclusive array) and by
`Array.swapIfInBounds` (`swapIfTwo`, in place on an exclusive array when both indices are below
the size, the array kept otherwise), which the array route certifies, and so the bodies of
`Vector.pop`, `Vector.swap` and `Vector.swapIfInBounds` (`vecPop`, `vecSwap`, `vecSwapIf`), whose
size proofs are erased. A body that
reads an element by `Array.getInternalBorrowed` and returns it increments it (`inc`): the array
route certifies it at `counted = true` and `refines` states
`CountedArrayCallRefines` (`getAt`), and the same at a `USize` index, read by
`Array.ugetBorrowed` (`ugetAt`). A body that also tests the index by `Nat.decLt`, a comparison of
the contract registry, and returns the element or `0` (`getOr`) is no body of the array route,
whose profile has no contract of the comparison: the contract module route at the reads of the
`Array` table certifies it with the counts (`EndToEnd.CountedContractArrayModuleCallRefines`).
The same route certifies a body that reads the last element by `xs[xs.size - 1]!` (`lastOf`, the
body of `Array.back!`), whose read `Array.get!InternalBorrowed` (`lean_array_get_borrowed`) also
takes the `Inhabited` default: its contract admits the reads below the size.
A body that reads an element by `Array.getInternal`, `Array.uget` or
`Array.get!Internal`, which return it with one more reference, has a program that defines an owned
read: the array route certifies it at `counted = true` (`pushGet`, `pushUget`, `pushBang`), and so
the body of
`Array.swapAt`, which reads by `Array.getInternal`, writes by `Array.set` and returns the pair
(`swapIn`; `vectorSwapIn` with the body of `Vector.swapAt`). A body that releases an
array (`dec`) passes neither
`ContractLine.check` nor `ContractLine.checkCounted`, and the array route does not take it; the
counted route certifies it (`sizeOfPushed`).
The array route certifies `n` copies of `false` by `Array.replicate` (`falses`, the external
`lean_mk_array`) and `n` copies of a string (`copies`), whose source step increments the heap
element `n - 1` times (`lean_inc_ref_n`), at 1 to 65,537 copies; both claims hold with the counts.

The examples at the end check, by kernel evaluation, that the name lookup of the node finds
`Array.mkEmpty`, `Array.push`, `Array.size`, `Array.getInternalBorrowed`, `Array.set`,
`Array.usize`, `Array.ugetBorrowed`, `Array.uset`, `Array.get!InternalBorrowed`, `Array.pop` and
`Array.swap`, `Thunk.get`, `Array.swapIfInBounds` and `Array.get!Internal` and not `Array.set!`,
and that the profile of the callee route has no callees of the table, so its node rejects every
`let`.
-/

namespace CertiLeanTest.Certify.ArrayCall

/-- The literal `#[a]`. -/
def single (a : Nat) : Array Nat := #[a]

/-- The literal `#[a, b]`. -/
def pair (a b : Nat) : Array Nat := #[a, b]

/-- The size of an array: one call of `Array.size`. -/
def count (xs : Array Nat) : Nat := xs.size

/-- The size of an element of an array of arrays: the body only reads the element, so the
compiler reads it by `Array.getInternalBorrowed` (no count changes), then one call of
`Array.size`. -/
def innerSize (xs : Array (Array Nat)) (i : Fin xs.size) : Nat := xs[i].size

/-- The update of an array: one call of `Array.set`. -/
def setAt (xs : Array Nat) (i v : Nat) (h : i < xs.size) : Array Nat := xs.set i v h

/-- The update of an array at a `USize` index: one call of `Array.uset`. -/
def usetAt (xs : Array Nat) (i : USize) (v : Nat) (h : i.toNat < xs.size) : Array Nat :=
  xs.uset i v h

/-- The unboxed size of an array: one call of `Array.usize`, whose result is a `USize`. -/
def sizeU (xs : Array Nat) : USize := xs.usize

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
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.pair.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``pair

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.single.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? single

/-- The claim of `#[a]`: the generated function refines its body at the source model with the
`Array` calls under the array tie, at every ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines single.certified.program single.certified.function
    single.certified.declaration single.certified.code :=
  single.certified.refines

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.count.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? count

/-- The claim of `count`: the generated function, which calls the external `lean_array_get_size`,
refines its body at the source model with the `Array` calls under the array tie, at every
ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines count.certified.program count.certified.function
    count.certified.declaration count.certified.code :=
  count.certified.refines

/-- The program of `count` defines the C function of no operation on strings
(`ArrayCall.definesOps` at `stringOp`, evaluated by the kernel). -/
theorem countDefinesNoStrings :
    ¬ CertiLean.Tactic.Certify.ArrayCall.StringsDefined count.certified.program := by
  rw [CertiLean.Tactic.Certify.ArrayCall.StringsDefined,
    CertiLean.Tactic.Certify.ArrayCall.definesOps_iff]
  decide +kernel

open Lean.Compiler.LCNF CertiLean CertiLean.EmitC.Simulation
  CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Tactic.Certify.ArrayCall in
/-- The claim of `count` needs the array tie alone: the generated function runs from every caller
world whose array objects are tied to memory, whatever its strings, to such a world
(`ArrayCallRefinesAt.arrays`), at every ghost. -/
example (ghost : MpzGhost) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped count.certified.declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.closeCalls [count.certified.declaration]))
          count.certified.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.closeCalls [count.certified.declaration]))
          .empty entryState count.certified.code (.returned result bodyState) →
      ClightCallRunAt ArrayTie count.certified.program
        (EndToEnd.arrayRuntime count.certified.program ghost) EndToEnd.dispatcherIds
        count.certified.function (GeneratedValueType · count.certified.declaration.type)
        (nonvoidEntries count.certified.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  (count.certified.refines ghost).arrays countDefinesNoStrings

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.innerSize.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? innerSize

/-- The claim of `innerSize`: the generated function, which calls the externals
`lean_array_fget_borrowed` and `lean_array_get_size`, refines its body at the source model with
the `Array` calls under the array tie, at every ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines innerSize.certified.program
    innerSize.certified.function innerSize.certified.declaration innerSize.certified.code :=
  innerSize.certified.refines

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
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.sizeU.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? sizeU

/-- The claim of `sizeU`: the generated function, which calls the external `lean_array_size`,
refines its body at the source model with the `Array` calls under the array tie, at every
ghost. -/
example : CertiLean.EndToEnd.ArrayCallRefines sizeU.certified.program
    sizeU.certified.function sizeU.certified.declaration sizeU.certified.code :=
  sizeU.certified.refines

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

/-- An element of an array, returned: the compiler reads it by `Array.getInternalBorrowed`, then
increments it (`inc`), so the body has a count step. -/
def getAt (xs : Array Nat) (i : Fin xs.size) : Nat := xs[i]

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.getAt.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? getAt

/-- The claim of `getAt`: the generated function, which calls the external
`lean_array_fget_borrowed` and increments the element it returns, refines its body at the source
model with the `Array` calls under the array tie and the counts, at every ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines getAt.certified.program
    getAt.certified.function getAt.certified.declaration getAt.certified.code :=
  getAt.certified.refines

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

/-- An element of an array at a `USize` index, returned: the compiler reads it by
`Array.ugetBorrowed`, then increments it (`inc`), so the body has a count step. -/
def ugetAt (xs : Array Nat) (i : USize) (h : i.toNat < xs.size) : Nat := xs.uget i h

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.ArrayCall.ugetAt.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? ugetAt

/-- The claim of `ugetAt`: the generated function, which calls the external
`lean_array_uget_borrowed` on the `size_t` index and increments the element it returns, refines
its body at the source model with the `Array` calls under the array tie and the counts, at every
ghost. -/
example : CertiLean.EndToEnd.CountedArrayCallRefines ugetAt.certified.program
    ugetAt.certified.function ugetAt.certified.declaration ugetAt.certified.code :=
  ugetAt.certified.refines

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

section Validator

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The name lookup of the `arrayCall` node finds the operation of `Array.mkEmpty`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.mkEmpty = some .mkEmpty := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.push`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.push = some .push := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.size`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.size = some .size := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.getInternalBorrowed`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.getInternalBorrowed =
    some .getBorrowed := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.set`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.set = some .set := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.usize`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.usize = some .usize := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.ugetBorrowed`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.ugetBorrowed = some .ugetBorrowed := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.uset`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.uset = some .uset := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.get!InternalBorrowed`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.get!InternalBorrowed =
    some .getBangBorrowed := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.pop`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.pop = some .pop := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.swap`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.swap = some .swap := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Thunk.get`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Thunk.get = some .thunkGet := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.swapIfInBounds`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.swapIfInBounds = some .swapIfInBounds := by
  decide +kernel

/-- The name lookup of the `arrayCall` node finds the operation of `Array.get!Internal`. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.get!Internal = some .getBang := by
  decide +kernel

/-- `Array.set!` is outside the table: the `arrayCall` node finds no operation for it. -/
example : CertiLean.Source.Model.ArrayOp.ofName? ``Array.set! = none := by
  decide +kernel

/-- The name of `single` is no name of an operation of the table: the premise `notArray` of
`CalleeEntryReady.arrayCallRunAt` at `single`. -/
example : ``single ∉
    CertiLean.Source.Model.ArrayOp.all.map CertiLean.Source.Model.ArrayOp.name := by
  decide +kernel

/-- The profile of the callee route has no callees of the table: its `arrayCall` node rejects
every `let`. -/
example (program : CertiLean.CompCert.V318.Concrete.CheckedProgram)
    (globals : CertiLean.GlobalInfo)
    (callee : GeneratedCallee program (CertiLean.EndToEnd.dispatcher program))
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (declaration : Lean.Compiler.LCNF.LetDecl .impure) (next : Lean.Compiler.LCNF.Code .impure) :
    (BodyProfile.dispatcher program globals).checkArrayCall callee P declaration next = false :=
  rfl

end Validator

end CertiLeanTest.Certify.ArrayCall
