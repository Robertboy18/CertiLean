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
# The contract of `lean_array_pop`

`Array.pop` is `lean_array_pop` (lean.h:1192), a static inline function of `lean.h` whose body the
LP64 header does not hold, so a program that calls it through its prototype calls an external. It
makes the array exclusive (`lean_ensure_exclusive_array`, lean.h:1153) and returns it at once when
`m_size` is 0; otherwise it stores `m_size - 1` into `m_size`, releases the old last element
(`lean_dec`) and returns the array. This module states its calls as a contract, in the style of
`Contract.Entry`, on the branch that writes in place and releases nothing: on an exclusive array
(`m_rc = 1`) that is empty or whose last slot holds a scalar object (`lean_dec` of a scalar does
nothing), the call returns the array itself, its size word lowered by one when it is not 0. A
shared array (copied by the runtime) or a last element that is a pointer (whose count the call
decrements) is outside the contract: such a call has no admitted result.

* `ArrayPopInPlace`: the rule; `arrayPopEntry`: the registry entry of
  `lean_object * lean_array_pop(lean_object *)` with that rule.
* `ArrayPopInPlace.after`: the array after a call: its fields at the size `size - 1`, `m_rc`,
  access, the slots below `size - 1`, the allocation frontier and every other block kept.
* `ArrayPopInPlace.result_rep`: **the meaning of the rule**: if the argument represents `xs` by
  `arrayRep E` and the store keeps `E`, the result represents `xs.dropLast`, for every element
  representation `E`.
* `arrayPopModel`, `arrayPop_model`: a model implementation that reads `m_size` and stores
  `m_size - 1` when it is not 0, and its non-vacuity on every exclusive array that is empty or
  whose last slot holds a scalar object.
* The contract row of `arrayPopEntry` for `Array.pop` (`@[contract_row]`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields arrayRep MemRep)

/-- The calls of `lean_object * lean_array_pop(lean_obj_arg a)` that the contract admits, the
branch that writes in place: `a` points to offset 0 of an array object of size `size` and capacity
`capacity` (`ArrayFields`) whose `m_rc` (the `int32` at 0) is 1, and either `size` is 0 and the
memory is kept, or the last slot `size - 1` holds a scalar object and the final memory is the
memory after the store of `size - 1` into `m_size` (offset 8). The result is `a`. -/
def ArrayPopInPlace (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity, arguments = [.pointer block Offset.zero] ∧
    ArrayFields memory block size capacity ∧
    memory.load .int32 block 0 = some (.int Word32.one) ∧
    (size = 0 ∧ finalMemory = memory ∨
      ∃ old, 0 < size ∧
        memory.load .int64 block ((arrayDataOffset + 8 * (size - 1) : Nat) : Int) =
          some (.long (taggedWord old)) ∧
        memory.store .int64 block 8 (.long (UInt64.ofNat (size - 1))) = some finalMemory) ∧
    result = .pointer block Offset.zero

/-- The registry entry of `lean_object * lean_array_pop(lean_object *)`, with the rule
`ArrayPopInPlace` at every ghost. -/
def arrayPopEntry : Entry where
  spec :=
    ⟨"lean_array_pop", [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayPopInPlace

namespace ArrayPopInPlace

variable {memory finalMemory : Memory.State} {result : Value}

/-- **The array after a call.** On the array at `block` of size `size` and capacity `capacity`,
the call returns the array and leaves an array of size `size - 1` and the same capacity whose
slots below `size - 1` are kept; `m_rc`, every access permission of the block and the allocation
frontier are kept, and every other block agrees. -/
theorem after {block : Block} {size capacity : Nat}
    (call : ArrayPopInPlace [.pointer block Offset.zero] memory result finalMemory)
    (fields : ArrayFields memory block size capacity) :
    result = .pointer block Offset.zero ∧ ArrayFields finalMemory block (size - 1) capacity ∧
      finalMemory.load .int32 block 0 = memory.load .int32 block 0 ∧
      (∀ chunk offset permission, finalMemory.validAccess chunk block offset permission =
        memory.validAccess chunk block offset permission) ∧
      (∀ i < size - 1, finalMemory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) =
        memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int)) ∧
      finalMemory.nextBlock = memory.nextBlock ∧
      ∀ other, other ≠ block → memory.AgreesAt finalMemory other := by
  obtain ⟨block', size', capacity', same, fields', -, branch, rfl⟩ := call
  obtain rfl : block = block' := by simpa using same
  obtain rfl := fields.size_eq fields'
  obtain rfl := fields.capacity_eq fields'
  rcases branch with ⟨rfl, rfl⟩ | ⟨-, -, -, store⟩
  · exact ⟨rfl, by simpa using fields, rfl, fun _ _ _ => rfl, fun _ _ => rfl, rfl,
      fun other _ => Memory.State.AgreesAt.refl _ other⟩
  obtain ⟨⟨carrier, headed⟩, -, held, le, fits⟩ := fields
  have kept : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8 →
        finalMemory.load chunk block offset = memory.load chunk block offset :=
    fun _ _ below => Memory.State.load_store_other_same_block store (Or.inr below)
  have above : ∀ (offset : Int), 16 ≤ offset →
      finalMemory.load .int64 block offset = memory.load .int64 block offset :=
    fun _ high => Memory.State.load_store_other_same_block store
      (Or.inl (by simp [Memory.chunkSize]; omega))
  refine ⟨rfl, ⟨⟨carrier, ?_⟩, ?_, ?_, by omega, fits⟩, kept .int32 0 (by simp [Memory.chunkSize]),
    fun _ _ _ => Memory.State.validAccess_store store _ _ _ _,
    fun _ _ => above _ (by simp [arrayDataOffset]; omega), Memory.State.nextBlock_store store,
    fun _ ne => Memory.State.store_agreesAt_of_ne ne store⟩
  · rw [kept .int32 4 (by simp [Memory.chunkSize])]
    exact headed
  · rw [Memory.State.load_store_same store,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat (size - 1))) (by rfl) trivial]
  · rw [above 16 (Int.le_refl _)]
    exact held

/-- **A pop represents the list without its last entry.** If the array argument represents `xs`
by `arrayRep E` and the store keeps `E` (every entry a value represents in `memory` it represents
in `finalMemory`), the result represents `xs.dropLast` by `arrayRep E` in `finalMemory`, for every
element representation `E`. -/
theorem result_rep {B : Type} {E : MemRep B} {a : Value} {xs : List B}
    (call : ArrayPopInPlace [a] memory result finalMemory)
    (array : (arrayRep E).holds memory xs a)
    (keeps : ∀ {z w}, E.holds memory z w → E.holds finalMemory z w) :
    (arrayRep E).holds finalMemory xs.dropLast result := by
  obtain ⟨block, capacity, elements, rfl, fields, length, slots, all⟩ := array
  obtain ⟨rfl, fields', -, -, below, -, -⟩ := call.after fields
  refine ⟨block, capacity, elements.dropLast, rfl, by simpa using fields', by simp [length], ?_, ?_⟩
  · intro i hi
    simp only [List.length_dropLast] at hi
    rw [below i (by omega), List.getElem_dropLast]
    exact slots i (by omega)
  · intro i hx he
    rw [List.getElem_dropLast, List.getElem_dropLast]
    exact keeps (all i (by simp at hx; omega) (by simp at he; omega))

end ArrayPopInPlace

/-- A model implementation of `lean_array_pop` on its in-place branch: on a pointer to an array it
reads `m_size` at offset 8 and, when it is not 0, stores `m_size - 1` there; the result is the
array pointer. -/
def arrayPopModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block offset] =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          if size.toNat = 0 then some (.pointer block offset, memory)
          else (memory.store .int64 block 8 (.long (UInt64.ofNat (size.toNat - 1)))).map
            fun final => (.pointer block offset, final)
      | _ => none
  | _ => none

/-- **NON-VACUITY of `ArrayPopInPlace`.** On every exclusive array object (`ArrayFields`,
`m_rc = 1`) whose size word is writable and which is empty or whose last slot holds a scalar
object, the model implementation `arrayPopModel` returns a result and a final memory, and the
rule admits them. -/
theorem arrayPop_model {memory : Memory.State} {block : Block} {size capacity : Nat}
    (fields : ArrayFields memory block size capacity)
    (exclusive : memory.load .int32 block 0 = some (.int Word32.one))
    (last : 0 < size → ∃ old,
      memory.load .int64 block ((arrayDataOffset + 8 * (size - 1) : Nat) : Int) =
        some (.long (taggedWord old)))
    (sizeWritable : memory.validAccess .int64 block 8 .writable = true) :
    ∃ result finalMemory,
      arrayPopModel memory [.pointer block Offset.zero] = some (result, finalMemory) ∧
        ArrayPopInPlace [.pointer block Offset.zero] memory result finalMemory := by
  have sized : (UInt64.ofNat size).toNat = size := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    unfold arrayDataOffset at fits
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  rcases Nat.eq_zero_or_pos size with rfl | positive
  · exact ⟨.pointer block Offset.zero, memory, by simp [arrayPopModel, fields.2.1], block, 0,
      capacity, rfl, fields, exclusive, Or.inl ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨old, slot⟩ := last positive
  obtain ⟨final, store⟩ := Memory.State.store_exists_of_validAccess memory .int64 block 8
    (.long (UInt64.ofNat (size - 1))) sizeWritable
  refine ⟨.pointer block Offset.zero, final, ?_, block, size, capacity, rfl, fields, exclusive,
    Or.inr ⟨old, positive, slot, store⟩, rfl⟩
  simp [arrayPopModel, fields.2.1, sized, store, Nat.pos_iff_ne_zero.mp positive]

/-! The contract row of `lean_array_pop`: the entry `arrayPopEntry`, met by `arrayPopModel`
(`arrayPop_model`), for `Array.pop`. -/
attribute [contract_row "lean_array_pop" arrayPop_model Array.pop] arrayPopEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
