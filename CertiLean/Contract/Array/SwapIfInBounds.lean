/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Swap

/-!
# The contract of `lean_array_swap`

`Array.swapIfInBounds` is `lean_array_swap` (lean.h:1217), a static inline function of `lean.h`
whose body the LP64 header does not hold, so a program that calls it through its prototype calls
an external. On two scalar indices it reads the size of the array (`m_size`): if both indices are
below it, it is `lean_array_uswap` (lean.h:1204), the call of `lean_array_fswap`
(`Contract.ArraySwapInPlace`); otherwise it returns the array and writes nothing. This module
states its calls as a contract, in the style of `Contract.Entry`, on these two branches: the
in-place swap of an exclusive array (`m_rc = 1`), and every array with an index at or above its
size. An index object that is no scalar (a big number) and a shared array with both indices
below its size (copied by the runtime) are outside the contract: such a call has no admitted
result.

* `ArraySwapIfInBounds`: the rule; `arraySwapIfInBoundsEntry`: the registry entry of
  `lean_object * lean_array_swap(lean_object *, lean_object *, lean_object *)` with that rule.
* `ArraySwapIfInBounds.cases`: a call on an array is the in-place swap when both indices are
  below its size, and otherwise returns the array and keeps the memory.
* `ArraySwapIfInBounds.result_rep`: **the meaning of the rule**: if the argument represents `xs`
  by `arrayRep E` and the stores keep `E`, the result represents
  `(xs.toArray.swapIfInBounds i j).toList`, for every element representation `E`.
* `arraySwapIfInBoundsModel`, `arraySwapIfInBounds_model`: a model implementation that reads the
  size and then swaps (`arraySwapModel`) or returns the array, and its non-vacuity on every array
  and two indices below `2 ^ 63` that, when both are below the size, is exclusive with two
  writable slots holding values of type `lean_object *`.
* The contract row of `arraySwapIfInBoundsEntry` for `Array.swapIfInBounds` (`@[contract_row]`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields arrayRep MemRep taggedWord_injective)

/-- The calls of
`lean_object * lean_array_swap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j)` that the
contract admits: the in-place swap of `lean_array_fswap` (`ArraySwapInPlace`), or `a` points to
offset 0 of an array object of size `size` and capacity `capacity` (`ArrayFields`), `i` and `j`
are the scalar objects (`lean_box`) of two indices below `2 ^ 63` one of which is at or above
`size`, the final memory is the memory and the result is `a`. -/
def ArraySwapIfInBounds (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ArraySwapInPlace arguments memory result finalMemory ∨
    ∃ block size capacity i j,
      arguments = [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)] ∧
      ArrayFields memory block size capacity ∧ i < Source.Model.bound ∧
      j < Source.Model.bound ∧ (size ≤ i ∨ size ≤ j) ∧ finalMemory = memory ∧
      result = .pointer block Offset.zero

/-- The registry entry of
`lean_object * lean_array_swap(lean_object *, lean_object *, lean_object *)`, with the rule
`ArraySwapIfInBounds` at every ghost. -/
def arraySwapIfInBoundsEntry : Entry where
  spec :=
    ⟨"lean_array_swap",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArraySwapIfInBounds

namespace ArraySwapIfInBounds

variable {memory finalMemory : Memory.State} {result : Value}

/-- **The two branches of a call.** On the array at `block` of size `size` and two indices below
`2 ^ 63`, a call is the in-place swap (`ArraySwapInPlace`) when both indices are below `size`,
and otherwise it returns the array and keeps the memory. -/
theorem cases {block : Block} {size capacity i j : Nat}
    (call : ArraySwapIfInBounds [.pointer block Offset.zero, .long (taggedWord i),
      .long (taggedWord j)] memory result finalMemory)
    (fields : ArrayFields memory block size capacity) (hi : i < Source.Model.bound)
    (hj : j < Source.Model.bound) :
    (i < size ∧ j < size ∧ ArraySwapInPlace [.pointer block Offset.zero, .long (taggedWord i),
      .long (taggedWord j)] memory result finalMemory) ∨
      ((size ≤ i ∨ size ≤ j) ∧ finalMemory = memory ∧ result = .pointer block Offset.zero) := by
  rcases call with inPlace | ⟨block', size', capacity', i', j', same, fields', hi', hj', out, rfl,
    rfl⟩
  · obtain ⟨block', size', capacity', i', j', x, y, middle, same, fields', hi', hj', -⟩ :=
      id inPlace
    obtain ⟨rfl, tagI, tagJ⟩ : block = block' ∧ taggedWord i = taggedWord i' ∧
        taggedWord j = taggedWord j' := by
      simpa using same
    obtain rfl := fields.size_eq fields'
    have small : ∀ k, k < size → k < Source.Model.bound := by
      intro k hk
      obtain ⟨-, -, -, le, fits⟩ := fields
      have bound : Source.Model.bound = 2 ^ 63 := rfl
      have words : UInt64.size = 2 ^ 64 := rfl
      unfold arrayDataOffset at fits
      omega
    obtain rfl := taggedWord_injective hi (small i' hi') tagI
    obtain rfl := taggedWord_injective hj (small j' hj') tagJ
    exact .inl ⟨hi', hj', inPlace⟩
  · obtain ⟨rfl, tagI, tagJ⟩ : block = block' ∧ taggedWord i = taggedWord i' ∧
        taggedWord j = taggedWord j' := by
      simpa using same
    obtain rfl := fields.size_eq fields'
    obtain rfl := taggedWord_injective hi hi' tagI
    obtain rfl := taggedWord_injective hj hj' tagJ
    exact .inr ⟨out, rfl, rfl⟩

/-- **A call represents the list of `Array.swapIfInBounds`.** If the array argument represents
`xs` by `arrayRep E`, the indices `i` and `j` are below `2 ^ 63` and the stores keep `E` (every
entry a value represents in `memory` it represents in `finalMemory`), the result represents
`(xs.toArray.swapIfInBounds i j).toList` by `arrayRep E` in `finalMemory`, for every element
representation `E`. -/
theorem result_rep {B : Type} {E : MemRep B} {a : Value} {xs : List B} {i j : Nat}
    (call : ArraySwapIfInBounds [a, .long (taggedWord i), .long (taggedWord j)] memory result
      finalMemory)
    (array : (arrayRep E).holds memory xs a) (hi : i < Source.Model.bound)
    (hj : j < Source.Model.bound)
    (keeps : ∀ {z w}, E.holds memory z w → E.holds finalMemory z w) :
    (arrayRep E).holds finalMemory (xs.toArray.swapIfInBounds i j).toList result := by
  have holds := array
  obtain ⟨block, capacity, elements, rfl, fields, -, -, -⟩ := array
  rcases call.cases fields hi hj with ⟨hi', hj', inPlace⟩ | ⟨out, rfl, rfl⟩
  · have swapped : (xs.toArray.swapIfInBounds i j).toList = (xs.set i xs[j]).set j xs[i] := by
      simp [Array.swapIfInBounds_def, hi', hj']
    rw [swapped]
    exact inPlace.result_rep holds hi' hj' keeps
  · have kept : (xs.toArray.swapIfInBounds i j).toList = xs := by
      rw [Array.swapIfInBounds_def]
      split
      · split
        · rename_i below below'
          simp only [List.size_toArray] at below below'
          omega
        · rfl
      · rfl
    rw [kept]
    exact holds

end ArraySwapIfInBounds

/-- A model implementation of `lean_array_swap`: on a pointer to an array and two words `wi` and
`wj`, it reads the size word (`m_size`, at offset 8); if `wi / 2` and `wj / 2` (`lean_unbox`) are
below it, it is `arraySwapModel`, and otherwise the result is the array pointer and the memory is
kept. -/
def arraySwapIfInBoundsModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block offset, .long wi, .long wj] =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          if wi.toNat / 2 < size.toNat ∧ wj.toNat / 2 < size.toNat then
            arraySwapModel memory [.pointer block offset, .long wi, .long wj]
          else some (.pointer block offset, memory)
      | _ => none
  | _ => none

/-- **NON-VACUITY of `ArraySwapIfInBounds`.** On every array object (`ArrayFields`) and two
indices below `2 ^ 63` such that, when both are below its size, the array is exclusive
(`m_rc = 1`) and the two slots are writable and hold values of type `lean_object *`, the model
implementation `arraySwapIfInBoundsModel` returns a result and a final memory, and the rule
admits them. -/
theorem arraySwapIfInBounds_model {memory : Memory.State} {block : Block}
    {size capacity i j : Nat} (fields : ArrayFields memory block size capacity)
    (hi : i < Source.Model.bound) (hj : j < Source.Model.bound)
    (inPlace : i < size → j < size → ∃ x y,
      memory.load .int32 block 0 = some (.int Word32.one) ∧
      memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) = some x ∧
      memory.load .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) = some y ∧
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x ∧
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) y ∧
      memory.validAccess .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) .writable = true ∧
      memory.validAccess .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) .writable = true) :
    ∃ result finalMemory,
      arraySwapIfInBoundsModel memory [.pointer block Offset.zero, .long (taggedWord i),
          .long (taggedWord j)] = some (result, finalMemory) ∧
        ArraySwapIfInBounds [.pointer block Offset.zero, .long (taggedWord i),
          .long (taggedWord j)] memory result finalMemory := by
  have unboxI : (taggedWord i).toNat / 2 = i := by
    rw [MpzGhost.taggedWord_toNat hi]
    omega
  have unboxJ : (taggedWord j).toNat / 2 = j := by
    rw [MpzGhost.taggedWord_toNat hj]
    omega
  have sized := fields.2.1
  have sizeNat : (UInt64.ofNat size).toNat = size := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    unfold arrayDataOffset at fits
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  by_cases inBounds : i < size ∧ j < size
  · obtain ⟨x, y, exclusive, slotI, slotJ, canonicalX, canonicalY, writableI, writableJ⟩ :=
      inPlace inBounds.1 inBounds.2
    obtain ⟨result, finalMemory, modeled, call⟩ :=
      arraySwap_model fields inBounds.1 inBounds.2 exclusive slotI slotJ canonicalX canonicalY
        writableI writableJ
    refine ⟨result, finalMemory, ?_, .inl call⟩
    simp only [arraySwapIfInBoundsModel, sized, sizeNat, unboxI, unboxJ]
    rw [ite_eq_left inBounds]
    exact modeled
  · refine ⟨.pointer block Offset.zero, memory, ?_,
      .inr ⟨block, size, capacity, i, j, rfl, fields, hi, hj, by omega, rfl, rfl⟩⟩
    simp only [arraySwapIfInBoundsModel, sized, sizeNat, unboxI, unboxJ]
    rw [ite_eq_right inBounds]

/-! The contract row of `lean_array_swap`: the entry `arraySwapIfInBoundsEntry`, met by
`arraySwapIfInBoundsModel` (`arraySwapIfInBounds_model`), for `Array.swapIfInBounds`. -/
attribute [contract_row "lean_array_swap" arraySwapIfInBounds_model Array.swapIfInBounds]
  arraySwapIfInBoundsEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
