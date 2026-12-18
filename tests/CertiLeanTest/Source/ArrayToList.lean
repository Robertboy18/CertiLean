/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Claim.ArrayToList
import CertiLean.Runtime.Contract.ArrayReplicate

/-!
# Boxed arrays for `lean_array_to_list`

An instance of the array premise `BoxedArray` of `ArrayToListRuntimeLayer.holds_of_externalCall`:
the array that the model of `lean_mk_array` (`arrayReplicate_model`) makes from a size and a boxed
element below the small-`Nat` bound holds the boxed entries `List.replicate size k`, for every
memory, size and element.
-/

namespace CertiLeanTest.Source.ArrayToList

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.Source.Claim

/-- **Boxed arrays from the array representation.** An array that represents the boxes
`lean_box(k)` of the entries of `ks` by `arrayRep valueRep` holds the boxed entries `ks`, for every
list of entries below the small-`Nat` bound and every memory. -/
theorem boxedArray_of_arrayRep {memory : Memory.State} {block : Block} {ks : List Nat}
    (rep : (arrayRep valueRep).holds memory (ks.map fun k => .long (taggedWord k))
      (.pointer block Offset.zero))
    (small : ∀ k ∈ ks, k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
    BoxedArray memory block ks := by
  obtain ⟨_, capacity, elements, same, fields, length, slots, all⟩ := rep
  cases same
  have equal : elements = ks.map fun k => .long (taggedWord k) :=
    List.ext_getElem length fun i h h' => all i h' h
  rw [List.length_map] at fields
  exact ⟨⟨capacity, fields⟩, equal ▸ slots, small⟩

/-- The array of `lean_mk_array(lean_box(size), lean_box(k))` in its model holds the boxed
entries `List.replicate size k`. -/
theorem replicate_boxedArray (memory : Memory.State) {size k : Nat}
    (small : size < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (smallK : k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (fits : arrayDataOffset + 8 * size < UInt64.size) :
    ∃ finalMemory, BoxedArray finalMemory memory.nextBlock (List.replicate size k) := by
  obtain ⟨finalMemory, -, -, rep, -⟩ := arrayReplicate_model memory small smallK fits
  exact ⟨finalMemory, boxedArray_of_arrayRep (by rwa [List.map_replicate])
    fun _ member => (List.eq_of_mem_replicate member) ▸ smallK⟩

end CertiLeanTest.Source.ArrayToList
