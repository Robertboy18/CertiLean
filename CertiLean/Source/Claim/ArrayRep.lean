/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Header.Constants
public import CertiLean.Runtime.Concrete.Alloc
public import CertiLean.Source.Claim.Represent

/-!
# Array objects in memory

The LP64 layout of `lean_array_object` (lean.h:224-229): the header at 0 (`m_rc` at 0, the
carrier of `m_cs_sz`, `m_other` and `m_tag` at 4), `m_size` at 8, `m_capacity` at 16 and the
element pointers `m_data` from `arrayDataOffset = 24`, one 8-byte slot each.

* `ArrayFields memory block size capacity`: a header carrier with `m_tag = LeanArray` and
  `m_other = 0`, as `lean_alloc_array` sets them (lean.h:1033-1039), and any `m_cs_sz`, which the
  allocator sets; `m_size = size`, `m_capacity = capacity`, `size ≤ capacity`, and the object size
  `24 + 8 * capacity` fits in 64 bits. `ArrayFields.size_eq` and `ArrayFields.capacity_eq`: the
  fields determine the size and the capacity.
* `ArraySlots memory block elements`: slot `i` holds the `i`-th of `elements`.
* `arrayRep E`: a list `xs` as an array object whose elements represent the entries of `xs` by
  `E`, a representation for every element representation `E` (`MemRep`), the memory side of
  `Source.Model.ArrayRep`; `valueRep`, the value itself, is the element representation of a
  polymorphic array.
* `arrayAllocationMemory memory capacity`: a model of the array that `lean_alloc_array 0
  capacity` returns, and `arrayAllocationMemory_exists`: it exists for every capacity whose object
  size fits in 64 bits, with the fields of an empty array, `m_rc = 1` and writable slots
  (`ArrayWritable`); `arrayRep_nil`: such an array represents `[]` by every `arrayRep E`.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- `sizeof(lean_array_object)` on LP64 (lean.h:224-229), the offset of `m_data`. -/
def arrayDataOffset : Nat := 24

/-- The fields of the array object at offset 0 of `block`: at 4 a carrier with `m_other = 0` and
`m_tag = LeanArray` (`LeanHeader.constants.arrayTag`) over some `m_cs_sz`, `m_size = size` at 8
and `m_capacity = capacity` at 16, with `size ≤ capacity` and an object size
`arrayDataOffset + 8 * capacity` that fits in 64 bits. -/
def ArrayFields (memory : Memory.State) (block : Block) (size capacity : Nat) : Prop :=
  (∃ carrier, memory.load .int32 block 4 =
      some (.int (setHeaderTagOther carrier LeanHeader.constants.arrayTag 0))) ∧
    memory.load .int64 block 8 = some (.long (UInt64.ofNat size)) ∧
    memory.load .int64 block 16 = some (.long (UInt64.ofNat capacity)) ∧
    size ≤ capacity ∧ arrayDataOffset + 8 * capacity < UInt64.size

/-- Slot `i` of `m_data`, the 8 bytes at `arrayDataOffset + 8 * i` of `block`, holds the `i`-th
of `elements`. -/
def ArraySlots (memory : Memory.State) (block : Block) (elements : List Concrete.Value) : Prop :=
  ∀ i (h : i < elements.length),
    memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) = some elements[i]

/-- The array fields of a block determine its size. -/
theorem ArrayFields.size_eq {memory : Memory.State} {block : Block} {size size' capacity
    capacity' : Nat} (fields : ArrayFields memory block size capacity)
    (fields' : ArrayFields memory block size' capacity') : size = size' := by
  obtain ⟨-, sized, -, le, fits⟩ := fields
  obtain ⟨-, sized', -, le', fits'⟩ := fields'
  rw [sized] at sized'
  have same := congrArg UInt64.toNat (Value.long.inj (Option.some.inj sized'))
  unfold arrayDataOffset at fits fits'
  rwa [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at same

/-- The array fields of a block determine its capacity. -/
theorem ArrayFields.capacity_eq {memory : Memory.State} {block : Block} {size size' capacity
    capacity' : Nat} (fields : ArrayFields memory block size capacity)
    (fields' : ArrayFields memory block size' capacity') : capacity = capacity' := by
  obtain ⟨-, -, held, -, fits⟩ := fields
  obtain ⟨-, -, held', -, fits'⟩ := fields'
  rw [held] at held'
  have same := congrArg UInt64.toNat (Value.long.inj (Option.some.inj held'))
  unfold arrayDataOffset at fits fits'
  rwa [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at same

/-- The slots of a block determine its elements, given their number. -/
theorem ArraySlots.unique {memory : Memory.State} {block : Block}
    {elements elements' : List Concrete.Value} (slots : ArraySlots memory block elements)
    (slots' : ArraySlots memory block elements') (length : elements.length = elements'.length) :
    elements = elements' :=
  List.ext_getElem length fun i h h' => Option.some.inj ((slots i h).symm.trans (slots' i h'))

/-- The list `xs` as an array object: a pointer to offset 0 of a block with the array fields of
size `xs.length` (`ArrayFields`) whose slots hold `xs.length` elements (`ArraySlots`), the `i`-th
of which represents the `i`-th entry of `xs` by `E`. -/
def arrayRep {B : Type} (E : MemRep B) : MemRep (List B) where
  holds memory xs v := ∃ block capacity elements, v = .pointer block Offset.zero ∧
    ArrayFields memory block xs.length capacity ∧ elements.length = xs.length ∧
    ArraySlots memory block elements ∧
    ∀ i (hx : i < xs.length) (he : i < elements.length), E.holds memory xs[i] elements[i]
  functional := by
    rintro memory xs ys v ⟨block, c, elements, rfl, fields, length, slots, all⟩
      ⟨block', c', elements', same, fields', length', slots', all'⟩
    simp only [Value.pointer.injEq, and_true] at same
    subst block'
    have lengths := fields.size_eq fields'
    obtain rfl := slots.unique slots' (by omega)
    exact List.ext_getElem lengths fun i hx hy =>
      E.functional memory _ _ _ (all i hx (by omega)) (all' i hy (by omega))

/-- The element representation of a polymorphic array: the element value itself. -/
def valueRep : MemRep Concrete.Value where
  holds _ b v := v = b
  functional _ _ _ _ h h' := h.symm.trans h'

/-- The size word and the `capacity` slots of `block` are writable. -/
def ArrayWritable (memory : Memory.State) (block : Block) (capacity : Nat) : Prop :=
  memory.validAccess .int64 block 8 .writable = true ∧
    ∀ i < capacity,
      memory.validAccess .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) .writable = true

/-- An array with the fields of size 0 represents `[]` by `arrayRep E`, for every `E`. -/
theorem arrayRep_nil {B : Type} (E : MemRep B) {memory : Memory.State} {block : Block}
    {capacity : Nat} (fields : ArrayFields memory block 0 capacity) :
    (arrayRep E).holds memory [] (.pointer block Offset.zero) :=
  ⟨block, capacity, [], rfl, fields, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- `sizeof(lean_array_object) + sizeof(void*) * capacity`, the byte size that `lean_alloc_array`
requests (lean.h:1034). -/
def arrayAllocationBytes (capacity : Nat) : Int := ((arrayDataOffset + 8 * capacity : Nat) : Int)

/-- A model of the memory after `lean_alloc_array 0 capacity` (lean.h:1033-1039), the array of
`lean_mk_empty_array_with_capacity`: CompCert's `malloc` of `arrayAllocationBytes capacity` bytes
(which, like `lean_alloc_small_object` without `LEAN_MIMALLOC`, keeps the size in the word at
`-8`), then `m_rc = 1` at 0, the carrier with `m_cs_sz = 0`, `m_other = 0` and
`m_tag = LeanArray` at 4 (`lean_set_st_header`, lean.h:820-828), `m_size = 0` at 8 and
`m_capacity = capacity` at 16. -/
def arrayAllocationMemory (memory : Memory.State) (capacity : Nat) : Option Memory.State :=
  (memory.malloc (arrayAllocationBytes capacity)).bind fun allocated =>
    (allocated.store .int32 memory.nextBlock 0 (.int Word32.one)).bind fun counted =>
      (counted.store .int32 memory.nextBlock 4
          (.int (setHeaderTagOther (sizeFieldCarrier 0) LeanHeader.constants.arrayTag 0))).bind
        fun headed =>
          (headed.store .int64 memory.nextBlock 8 (.long 0)).bind fun sized =>
            sized.store .int64 memory.nextBlock 16 (.long (UInt64.ofNat capacity))

/-- **NON-VACUITY of `ArrayFields`, `ArrayWritable` and `arrayRep`.** For every memory and every
capacity whose object size fits in 64 bits, `arrayAllocationMemory` returns a memory in which the
fresh block `memory.nextBlock` is valid and has the fields of an empty array of that capacity,
`m_rc = 1`, and a writable size word and slots. The allocation is `Memory.State.malloc`, which always succeeds:
this is existence in the model, not a proof that the runtime allocator succeeds. -/
theorem arrayAllocationMemory_exists (memory : Memory.State) {capacity : Nat}
    (fits : arrayDataOffset + 8 * capacity < UInt64.size) :
    ∃ finalMemory, arrayAllocationMemory memory capacity = some finalMemory ∧
      ArrayFields finalMemory memory.nextBlock 0 capacity ∧
      finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) ∧
      ArrayWritable finalMemory memory.nextBlock capacity ∧
      finalMemory.validBlock memory.nextBlock := by
  obtain ⟨allocated, mallocEquation⟩ :=
    memory.malloc_exists (arrayAllocationBytes capacity) (Int.natCast_nonneg _)
  have writable : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 0 ≤ offset →
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ arrayAllocationBytes capacity →
      Memory.aligned chunk offset = true →
      allocated.validAccess chunk memory.nextBlock offset .writable = true := by
    intro chunk offset nonnegative inside alignment
    rw [Memory.State.validAccess_malloc mallocEquation]
    exact memory.allocate_validAccess (-8) _ chunk offset .writable (by omega) inside alignment
  have bytes : arrayAllocationBytes capacity = 24 + 8 * (capacity : Int) := by
    simp [arrayAllocationBytes, arrayDataOffset]
  obtain ⟨counted, countedStore⟩ :=
    allocated.store_exists_of_validAccess .int32 memory.nextBlock 0 (.int Word32.one)
      (writable .int32 0 (Int.le_refl _) (by simp [Memory.chunkSize, bytes]; omega) (by decide))
  obtain ⟨headed, headedStore⟩ :=
    counted.store_exists_of_validAccess .int32 memory.nextBlock 4
      (.int (setHeaderTagOther (sizeFieldCarrier 0) LeanHeader.constants.arrayTag 0))
      (by
        rw [Memory.State.validAccess_store countedStore]
        exact writable .int32 4 (by decide) (by simp [Memory.chunkSize, bytes]; omega) (by decide))
  obtain ⟨sized, sizedStore⟩ :=
    headed.store_exists_of_validAccess .int64 memory.nextBlock 8 (.long 0)
      (by
        rw [Memory.State.validAccess_store headedStore, Memory.State.validAccess_store countedStore]
        exact writable .int64 8 (by decide) (by simp [Memory.chunkSize, bytes]; omega) (by decide))
  obtain ⟨finalMemory, capacityStore⟩ :=
    sized.store_exists_of_validAccess .int64 memory.nextBlock 16 (.long (UInt64.ofNat capacity))
      (by
        rw [Memory.State.validAccess_store sizedStore, Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore]
        exact writable .int64 16 (by decide) (by simp [Memory.chunkSize, bytes]; omega)
          (by decide))
  have access : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      finalMemory.validAccess chunk memory.nextBlock offset .writable =
        allocated.validAccess chunk memory.nextBlock offset .writable := by
    intro chunk offset
    rw [Memory.State.validAccess_store capacityStore, Memory.State.validAccess_store sizedStore,
      Memory.State.validAccess_store headedStore, Memory.State.validAccess_store countedStore]
  have int32Read : ∀ word : UInt32,
      Memory.decode .int32 (Memory.encode .int32 (.int word)) = .int word := fun word =>
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
      (chunk := .int32) (value := .int word) (by rfl) (by rfl)
  have int64Read : ∀ word : UInt64,
      Memory.decode .int64 (Memory.encode .int64 (.long word)) = .long word := fun word =>
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
      (chunk := .int64) (value := .long word) (by rfl) trivial
  refine ⟨finalMemory, ?_, ⟨⟨sizeFieldCarrier 0, ?_⟩, ?_, ?_, Nat.zero_le _, fits⟩, ?_, ⟨?_, ?_⟩,
    ?_⟩
  · simp only [arrayAllocationMemory, mallocEquation, countedStore, headedStore, sizedStore,
      capacityStore, Option.bind_some]
  · rw [Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block sizedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same headedStore, int32Read]
  · rw [Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same sizedStore, int64Read]
    rfl
  · rw [Memory.State.load_store_same capacityStore, int64Read]
  · rw [Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block sizedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block headedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same countedStore, int32Read]
  · rw [access]
    exact writable .int64 8 (by decide) (by simp [Memory.chunkSize, bytes]; omega) (by decide)
  · intro i below
    rw [access]
    exact writable .int64 _ (by omega)
      (by simp [Memory.chunkSize, bytes, arrayDataOffset]; omega)
      (by simp [Memory.aligned, Memory.chunkAlignment, arrayDataOffset])
  · show memory.nextBlock.toNat < finalMemory.nextBlock.toNat
    rw [Memory.State.nextBlock_store capacityStore, Memory.State.nextBlock_store sizedStore,
      Memory.State.nextBlock_store headedStore, Memory.State.nextBlock_store countedStore,
      Memory.State.nextBlock_malloc mallocEquation, FrontendHelpers.positiveSucc_toNat]
    omega

end CertiLean.Source.Claim
