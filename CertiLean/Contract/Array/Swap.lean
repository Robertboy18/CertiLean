/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract
public import CertiLean.Simulation.Contract.Row
public import CertiLean.Source.Claim.ArrayRep

/-!
# The contract of `lean_array_fswap`

`Array.swap` is `lean_array_fswap` (lean.h:1213), a static inline function of `lean.h` whose body
the LP64 header does not hold, so a program that calls it through its prototype calls an external.
It is `lean_array_uswap(a, lean_unbox(i), lean_unbox(j))` (lean.h:1204): it makes the array
exclusive (`lean_ensure_exclusive_array`, lean.h:1153), exchanges the slots `i` and `j` and returns
the array; no reference count changes. This module states its calls as a contract, in the style of
`Contract.Entry`, on the branch that writes in place: on an exclusive array (`m_rc = 1`) and two
indices below its size, the call stores the old word of slot `j` into slot `i`, then the old word
of slot `i` into slot `j`, and returns the array itself, whatever its elements are. A shared array
(copied by the runtime) is outside the contract: such a call has no admitted result.

* `ArraySwapInPlace`: the rule; `arraySwapEntry`: the registry entry of
  `lean_object * lean_array_fswap(lean_object *, lean_object *, lean_object *)` with that rule.
* `ArraySwapInPlace.after`: the array after a call: its fields, `m_rc`, access, the slots other
  than `i` and `j`, the allocation frontier and every other block kept, and the words of the slots
  `i` and `j` exchanged.
* `ArraySwapInPlace.result_rep`: **the meaning of the rule**: if the argument represents `xs` by
  `arrayRep E` and the stores keep `E`, the result represents `xs` with the entries `i` and `j`
  exchanged, for every element representation `E`.
* `arraySwapModel`, `arraySwap_model`: a model implementation that reads both slots and stores
  them back exchanged, and its non-vacuity on every exclusive array with two writable slots below
  its size that hold values of type `lean_object *`.
* The contract row of `arraySwapEntry` for `Array.swap` (`@[contract_row]`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields arrayRep MemRep taggedWord_injective)

/-- The calls of
`lean_object * lean_array_fswap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j)` that the
contract admits, the branch that writes in place: `a` points to offset 0 of an array object of
size `size` and capacity `capacity` (`ArrayFields`) whose `m_rc` (the `int32` at 0) is 1, `i` and
`j` are the scalar objects (`lean_box`) of two indices below `size` whose slots hold the values
`x` and `y` of type `lean_object *`, and the final memory is the memory after the store of `y`
into slot `i` and then of `x` into slot `j`. The result is `a`. -/
def ArraySwapInPlace (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity i j x y middle,
    arguments = [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)] ∧
    ArrayFields memory block size capacity ∧ i < size ∧ j < size ∧
    memory.load .int32 block 0 = some (.int Word32.one) ∧
    memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) = some x ∧
    memory.load .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) = some y ∧
    Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x ∧
    Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) y ∧
    memory.store .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) y = some middle ∧
    middle.store .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) x = some finalMemory ∧
    result = .pointer block Offset.zero

/-- The registry entry of
`lean_object * lean_array_fswap(lean_object *, lean_object *, lean_object *)`, with the rule
`ArraySwapInPlace` at every ghost. -/
def arraySwapEntry : Entry where
  spec :=
    ⟨"lean_array_fswap",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArraySwapInPlace

namespace ArraySwapInPlace

variable {memory finalMemory : Memory.State} {result : Value}

/-- A store into a slot of an array keeps its fields, its `m_rc` and its other slots. -/
private theorem store_slot {memory stored : Memory.State} {block : Block}
    {size capacity index : Nat} {value : Value} (fields : ArrayFields memory block size capacity)
    (store : memory.store .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) value =
      some stored) :
    ArrayFields stored block size capacity ∧
      stored.load .int32 block 0 = memory.load .int32 block 0 ∧
      ∀ k, k ≠ index → stored.load .int64 block ((arrayDataOffset + 8 * k : Nat) : Int) =
        memory.load .int64 block ((arrayDataOffset + 8 * k : Nat) : Int) := by
  obtain ⟨⟨carrier, headed⟩, sized, held, le, fits⟩ := fields
  have kept : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24 →
        stored.load chunk block offset = memory.load chunk block offset := by
    intro chunk offset below
    exact Memory.State.load_store_other_same_block store
      (Or.inr (by simp [arrayDataOffset] at below ⊢; omega))
  refine ⟨⟨⟨carrier, ?_⟩, ?_, ?_, le, fits⟩, kept .int32 0 (by simp [Memory.chunkSize]),
    fun k ne => ?_⟩
  · rw [kept .int32 4 (by simp [Memory.chunkSize])]
    exact headed
  · rw [kept .int64 8 (by simp [Memory.chunkSize])]
    exact sized
  · rw [kept .int64 16 (by simp [Memory.chunkSize])]
    exact held
  · rcases Nat.lt_or_gt_of_ne ne with lower | higher
    · exact Memory.State.load_store_other_same_block store
        (Or.inr (by simp [Memory.chunkSize]; omega))
    · exact Memory.State.load_store_other_same_block store
        (Or.inl (by simp [Memory.chunkSize]; omega))

/-- **The array after a call.** On the array at `block` of size `size` and capacity `capacity`
and two indices below the size, the call returns the array and leaves an array of the same size
and capacity whose slots other than `i` and `j` are kept and whose slots `i` and `j` hold the old
words of the slots `j` and `i`; `m_rc`, every access permission of the block and the allocation
frontier are kept, and every other block agrees. -/
theorem after {block : Block} {size capacity i j : Nat}
    (call : ArraySwapInPlace [.pointer block Offset.zero, .long (taggedWord i),
      .long (taggedWord j)] memory result finalMemory)
    (fields : ArrayFields memory block size capacity) (hi : i < size) (hj : j < size) :
    result = .pointer block Offset.zero ∧ ArrayFields finalMemory block size capacity ∧
      finalMemory.load .int32 block 0 = memory.load .int32 block 0 ∧
      (∀ chunk offset permission, finalMemory.validAccess chunk block offset permission =
        memory.validAccess chunk block offset permission) ∧
      (∀ k, k ≠ i → k ≠ j →
        finalMemory.load .int64 block ((arrayDataOffset + 8 * k : Nat) : Int) =
          memory.load .int64 block ((arrayDataOffset + 8 * k : Nat) : Int)) ∧
      finalMemory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) =
        memory.load .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) ∧
      finalMemory.load .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) =
        memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) ∧
      finalMemory.nextBlock = memory.nextBlock ∧
      ∀ other, other ≠ block → memory.AgreesAt finalMemory other := by
  obtain ⟨block', size', capacity', i', j', x, y, middle, same, fields', hi', hj', -, loadI, loadJ,
    canonicalX, canonicalY, storeI, storeJ, rfl⟩ := call
  obtain ⟨rfl, tagI, tagJ⟩ : block = block' ∧ taggedWord i = taggedWord i' ∧
      taggedWord j = taggedWord j' := by
    simpa using same
  obtain rfl := fields.size_eq fields'
  have small : ∀ k, k < size →
      k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 := by
    intro k hk
    obtain ⟨-, -, -, le, fits⟩ := fields
    have bound : CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 = 2 ^ 63 :=
      rfl
    have words : UInt64.size = 2 ^ 64 := rfl
    unfold arrayDataOffset at fits
    omega
  obtain rfl := taggedWord_injective (small i hi) (small i' hi') tagI
  obtain rfl := taggedWord_injective (small j hj) (small j' hj') tagJ
  obtain ⟨fieldsMiddle, countMiddle, othersMiddle⟩ := store_slot fields storeI
  obtain ⟨fieldsFinal, countFinal, othersFinal⟩ := store_slot fieldsMiddle storeJ
  have stored : ∀ {earlier later : Memory.State} {k : Nat} {v : Value},
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) v →
      earlier.store .int64 block ((arrayDataOffset + 8 * k : Nat) : Int) v = some later →
      later.load .int64 block ((arrayDataOffset + 8 * k : Nat) : Int) = some v :=
    fun canonical store => by
      rw [Memory.State.load_store_same store, Memory.decode_encode_of_canonical (by rfl) canonical]
  refine ⟨rfl, fieldsFinal, countFinal.trans countMiddle, fun chunk offset permission =>
    (Memory.State.validAccess_store storeJ _ _ _ _).trans
      (Memory.State.validAccess_store storeI _ _ _ _),
    fun k ne ne' => (othersFinal k ne').trans (othersMiddle k ne), ?_, ?_,
    (Memory.State.nextBlock_store storeJ).trans (Memory.State.nextBlock_store storeI),
    fun other ne => (Memory.State.store_agreesAt_of_ne ne storeI).trans
      (Memory.State.store_agreesAt_of_ne ne storeJ)⟩
  · by_cases equal : i = j
    · subst equal
      rw [stored canonicalX storeJ, loadI]
    · rw [othersFinal i equal, stored canonicalY storeI, loadJ]
  · rw [stored canonicalX storeJ, loadI]

/-- **A swap represents the list with two entries exchanged.** If the array argument represents
`xs` by `arrayRep E`, the indices `i` and `j` are below its length and the stores keep `E` (every
entry a value represents in `memory` it represents in `finalMemory`), the result represents
`(xs.set i xs[j]).set j xs[i]` by `arrayRep E` in `finalMemory`, for every element
representation `E`. -/
theorem result_rep {B : Type} {E : MemRep B} {a : Value} {xs : List B} {i j : Nat}
    (call : ArraySwapInPlace [a, .long (taggedWord i), .long (taggedWord j)] memory result
      finalMemory)
    (array : (arrayRep E).holds memory xs a) (hi : i < xs.length) (hj : j < xs.length)
    (keeps : ∀ {z w}, E.holds memory z w → E.holds finalMemory z w) :
    (arrayRep E).holds finalMemory ((xs.set i xs[j]).set j xs[i]) result := by
  obtain ⟨block, capacity, elements, rfl, fields, length, slots, all⟩ := array
  obtain ⟨rfl, fields', -, -, others, slotI, slotJ, -, -⟩ := call.after fields hi hj
  have hi' : i < elements.length := length ▸ hi
  have hj' : j < elements.length := length ▸ hj
  refine ⟨block, capacity, (elements.set i elements[j]).set j elements[i], rfl,
    by simpa using fields', by simp [length], fun k hk => ?_, fun k hx he => ?_⟩
  · simp only [List.length_set] at hk
    by_cases kj : k = j
    · subst kj
      rw [List.getElem_set_self, slotJ, slots i hi']
    · by_cases ki : k = i
      · subst ki
        rw [List.getElem_set_ne (Ne.symm kj), List.getElem_set_self, slotI, slots j hj']
      · rw [List.getElem_set_ne (Ne.symm kj), List.getElem_set_ne (Ne.symm ki),
          others k ki kj]
        exact slots k hk
  · simp only [List.length_set] at hx he
    by_cases kj : k = j
    · subst kj
      simp only [List.getElem_set_self]
      exact keeps (all i hi hi')
    · by_cases ki : k = i
      · subst ki
        simp only [List.getElem_set_ne (Ne.symm kj), List.getElem_set_self]
        exact keeps (all j hj hj')
      · simp only [List.getElem_set_ne (Ne.symm kj), List.getElem_set_ne (Ne.symm ki)]
        exact keeps (all k hx he)

end ArraySwapInPlace

/-- A model implementation of `lean_array_fswap` on its in-place branch: on a pointer to an array
and two words `wi` and `wj`, it reads the slots of `wi / 2` and `wj / 2` (`lean_unbox`) and stores
the word of the second into the first, then the word of the first into the second; the result is
the array pointer. -/
def arraySwapModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block offset, .long wi, .long wj] =>
      match memory.load .int64 block ((arrayDataOffset + 8 * (wi.toNat / 2) : Nat) : Int),
          memory.load .int64 block ((arrayDataOffset + 8 * (wj.toNat / 2) : Nat) : Int) with
      | some x, some y =>
          (memory.store .int64 block ((arrayDataOffset + 8 * (wi.toNat / 2) : Nat) : Int) y).bind
            fun middle =>
              (middle.store .int64 block ((arrayDataOffset + 8 * (wj.toNat / 2) : Nat) : Int)
                x).map fun final => (.pointer block offset, final)
      | _, _ => none
  | _ => none

/-- **NON-VACUITY of `ArraySwapInPlace`.** On every exclusive array object (`ArrayFields`,
`m_rc = 1`) and two indices below its size whose slots are writable and hold values of type
`lean_object *`, the model implementation `arraySwapModel` returns a result and a final memory,
and the rule admits them. -/
theorem arraySwap_model {memory : Memory.State} {block : Block} {size capacity i j : Nat}
    {x y : Value} (fields : ArrayFields memory block size capacity) (hi : i < size)
    (hj : j < size) (exclusive : memory.load .int32 block 0 = some (.int Word32.one))
    (slotI : memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) = some x)
    (slotJ : memory.load .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) = some y)
    (canonicalX :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (canonicalY :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) y)
    (writableI :
      memory.validAccess .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) .writable = true)
    (writableJ :
      memory.validAccess .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) .writable = true) :
    ∃ result finalMemory,
      arraySwapModel memory [.pointer block Offset.zero, .long (taggedWord i),
          .long (taggedWord j)] = some (result, finalMemory) ∧
        ArraySwapInPlace [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)]
          memory result finalMemory := by
  have small : ∀ k, k < size → k < Source.Model.bound := by
    intro k hk
    obtain ⟨-, -, -, le, fits⟩ := fields
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    have words : UInt64.size = 2 ^ 64 := rfl
    unfold arrayDataOffset at fits
    omega
  have unboxI : (taggedWord i).toNat / 2 = i := by
    rw [MpzGhost.taggedWord_toNat (small i hi)]
    omega
  have unboxJ : (taggedWord j).toNat / 2 = j := by
    rw [MpzGhost.taggedWord_toNat (small j hj)]
    omega
  obtain ⟨middle, storeI⟩ := Memory.State.store_exists_of_validAccess memory .int64 block _ y
    writableI
  obtain ⟨final, storeJ⟩ := Memory.State.store_exists_of_validAccess middle .int64 block _ x
    (by rw [Memory.State.validAccess_store storeI]; exact writableJ)
  refine ⟨.pointer block Offset.zero, final, ?_, block, size, capacity, i, j, x, y, middle, rfl,
    fields, hi, hj, exclusive, slotI, slotJ, canonicalX, canonicalY, storeI, storeJ, rfl⟩
  simp only [arraySwapModel, unboxI, unboxJ, slotI, slotJ, storeI, storeJ, Option.bind_some,
    Option.map_some]

/-! The contract row of `lean_array_fswap`: the entry `arraySwapEntry`, met by `arraySwapModel`
(`arraySwap_model`), for `Array.swap`. -/
attribute [contract_row "lean_array_fswap" arraySwap_model Array.swap] arraySwapEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
