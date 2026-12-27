/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Lemmas
public import CertiLean.Runtime.Box
public import CertiLean.Runtime.Concrete.Layout

import all CertiLean.Runtime.Box

/-!
# Concrete allocation images

The Lean heap in CompCert memory at allocation: the memory image of
`lean_alloc_ctor`, the allocating scalar boxes, and the observable boundary of the
runtime functions that allocate one object (MPZ naturals, strings and other
runtime objects).
-/

@[expose] public section

/-!
## Concrete `lean_alloc_ctor` memory image

The pinned 4.37.0 runtime is built with `LEAN_MIMALLOC` (`config.h:10`). The
`lean_object` header (`lean.h:179-184`) is the 32-bit `m_rc` at offset 0 and
one 32-bit carrier at offset 4 holding `m_cs_sz` in bits 0-15, `m_other` in
bits 16-23 and `m_tag` in bits 24-31. `lean_alloc_ctor(tag, num_objs,
scalar_sz)` (`lean.h:864-869`) does the following.

* It calls `lean_alloc_ctor_memory(sz)` with
  `sz = sizeof(lean_ctor_object) + 8 * num_objs + scalar_sz`
  (`constructorAllocationBytes`).
* `lean_alloc_ctor_memory` (`lean.h:550-571`) obtains the object from
  `lean_alloc_small_object(sz)` (`lean.h:527-540`), which rounds `sz` up to
  `sz1 = lean_align(sz, LEAN_OBJECT_SIZE_DELTA)` (`constructorBlockBytes`;
  `LEAN_OBJECT_SIZE_DELTA = 8` at `lean.h:49`) and initializes the 16-bit
  `m_cs_sz` with `sz1` (`lean.h:517-518` and `lean.h:539`). When `sz1 > sz`
  it then stores 0 in the last 8-byte word of the object (`lean.h:554-566`).
* `lean_set_st_header` (`lean.h:820-828`) stores the reference count 1 in
  `m_rc` and assigns `m_tag` and `m_other`; under `LEAN_MIMALLOC` it keeps
  `m_cs_sz`.

`ConstructorAllocationMemory` is this sequence in CompCert memory, with the
allocator modeled by CompCert's own `malloc` (`Memory.State.malloc`, CompCert
3.18 `extcall_malloc_sem`): the object is a fresh block with bounds
`[-8, sz1)` whose word at `-8` holds `sz1` (`constructorBlockMemory`),
followed by the stores of `lean_set_st_header`. The module proves the facts
the constructor refinement uses: the block is valid with bounds `[-8, sz1)`,
the reference count, the header word and the tag read back, the last word
reads 0 when `sz1 > sz`, existing blocks are unchanged, and the allocation
frontier advances exactly once.
-/

/- `simp` closes `a ≤ a` with `Std.le_refl`, whose `Std.Refl` instance Lean finds through the type's
`Std.LinearOrderPackage` (`Std.instReflLeOfIsPreorder`, at `Int` and the fixed-width integers), and so names
`Std.LawfulOrderOrd`, `Std.LawfulOrderBEq` and four more Std order classes. This module's `simp` calls close it
with the type's own `le_refl` (`Int.le_refl`, `UInt32.le_refl`, ..., also `@[simp]`) instead. -/
attribute [-simp] Std.le_refl

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Bytes passed as the scalar-size argument of `lean_alloc_ctor`. -/
def constructorScalarBytes (usizeFields scalarBytes : Nat) : Nat :=
  8 * usizeFields + scalarBytes

/--
The size `sz = sizeof(lean_ctor_object) + 8 * num_objs + scalar_sz` that
`lean_alloc_ctor` passes to `lean_alloc_ctor_memory` (`lean.h:866`) on the
pinned LP64 runtime, with `num_objs = objectFields` and
`scalar_sz = constructorScalarBytes usizeFields scalarBytes`.
-/
def constructorAllocationBytes
    (objectFields usizeFields scalarBytes : Nat) : Int :=
  Int.ofNat
    (8 + 8 * objectFields +
      constructorScalarBytes usizeFields scalarBytes)

/--
`lean_align(size, LEAN_OBJECT_SIZE_DELTA)` (`lean.h:498-500`, with
`LEAN_OBJECT_SIZE_DELTA = 8` at `lean.h:49`):
`(size / 8) * 8 + 8 * (size % 8 != 0)`.
-/
def alignObjectSize (size : Int) : Int :=
  size / 8 * 8 + 8 * (if size % 8 = 0 then 0 else 1)

/--
The size `sz1 = lean_align(sz, LEAN_OBJECT_SIZE_DELTA)` of the object that
`lean_alloc_ctor_memory` returns for `sz = constructorAllocationBytes …`
(`lean.h:552-553`). `lean_alloc_small_object` stores it in `m_cs_sz`.
-/
def constructorBlockBytes
    (objectFields usizeFields scalarBytes : Nat) : Int :=
  alignObjectSize
    (constructorAllocationBytes objectFields usizeFields scalarBytes)

/--
The 32-bit carrier at offset 4 after `lean_alloc_small_object` initializes
`m_cs_sz` (bits 0-15) with `blockBytes` (`lean.h:539`). The model writes the
whole carrier with bits 16-31 (`m_other` and `m_tag`) zero;
`lean_set_st_header` assigns both before `lean_alloc_ctor` returns.
-/
def sizeFieldCarrier (blockBytes : Int) : UInt32 :=
  Memory.insertBitfield 0 16 (UInt32.ofNat 0)
    (UInt32.ofNat blockBytes.toNat)

/--
The carrier at offset 4 after `lean_set_st_header` assigns `m_other = other`
(bits 16-23) and `m_tag = tag` (bits 24-31) in `carrier`. Bits 0-15
(`m_cs_sz`) are those of `carrier` (`lean.h:820-828`, `LEAN_MIMALLOC`).
-/
def setHeaderTagOther (carrier : UInt32) (tag other : Nat) : UInt32 :=
  Memory.insertBitfield 24 8
    (Memory.insertBitfield 16 8 carrier (UInt32.ofNat other))
    (UInt32.ofNat tag)

/--
The header word at offset 4 of an initialized constructor:
`m_cs_sz = blockBytes`, `m_other = objectFields`, and `m_tag = tag`.
-/
def packedConstructorHeader
    (tag objectFields : Nat) (blockBytes : Int) : UInt32 :=
  setHeaderTagOther (sizeFieldCarrier blockBytes) tag objectFields

/-- Extracting the tag byte from the packed header returns the inserted tag. -/
private theorem extractBitfield_insert_highByte
    (carrier inserted : UInt32) :
    Memory.extractBitfield .i32 .unsigned 24 8
        (Memory.insertBitfield 24 8 carrier inserted) =
      UInt32.ofBitVec
        (FixedWidth.zeroExtend 8 inserted.toBitVec) := by
  apply UInt32.toBitVec_inj.mp
  simp only [Memory.extractBitfield, Memory.insertBitfield,
    UInt32.toBitVec_ofBitVec, FixedWidth.zeroExtend,
    FixedWidth.unsignedShiftRight, FixedWidth.bitOr,
    FixedWidth.shiftLeft, FixedWidth.bitAnd, FixedWidth.bitNot]
  ext index indexFits
  by_cases lowByte : index < 8
  · have shiftedFits : 24 + index < 32 := by omega
    have shiftedNotLow : ¬ 24 + index < 24 := by omega
    have maskLow : (255#32)[index]'indexFits = true := by
      rw [← BitVec.getLsbD_eq_getElem indexFits, BitVec.getLsbD_ofNat,
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp [indexFits, lowByte]
    simp only [reduceCtorEq, or_true, ↓reduceIte, Int.reduceToNat, BitVec.truncate_eq_setWidth,
      Nat.add_one_sub_one, BitVec.getElem_setWidth, lowByte, BitVec.getLsbD_eq_getElem, indexFits,
      BitVec.getElem_ushiftRight, shiftedFits, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      shiftedNotLow, decide_false, Bool.not_false, Nat.add_sub_cancel_left, Bool.true_and,
      BitVec.getElem_and, BitVec.getElem_not, maskLow, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.or_false]
  · simp only [reduceCtorEq, or_true, ↓reduceIte, Int.reduceToNat, BitVec.truncate_eq_setWidth,
      Nat.add_one_sub_one, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, lowByte, decide_false,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      Nat.add_sub_cancel_left, Bool.false_and, Bool.and_false, BitVec.getLsbD_and,
      BitVec.getLsbD_not, Bool.not_and, Bool.not_not, Bool.false_or]

/-- The tag byte of the carrier after `lean_set_st_header` is the assigned tag. -/
theorem extractBitfield_setHeaderTagOther
    (carrier : UInt32) (tag other : Nat)
    (tagFits : tag < 256) :
    Memory.extractBitfield .i32 .unsigned 24 8
        (setHeaderTagOther carrier tag other) =
      UInt32.ofNat tag := by
  rw [setHeaderTagOther, extractBitfield_insert_highByte]
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_ofNat', FixedWidth.zeroExtend]
  simpa using
    (BitVec.setWidth_ofNat_of_le_of_lt
      (v := 32) (w := 8) (x := tag) (by omega) tagFits)

/-- Extracting the tag byte from the packed header returns the inserted tag. -/
theorem extractBitfield_packedConstructorHeader
    (tag objectFields : Nat) (blockBytes : Int)
    (tagFits : tag < 256) :
    Memory.extractBitfield .i32 .unsigned 24 8
        (packedConstructorHeader tag objectFields blockBytes) =
      UInt32.ofNat tag :=
  extractBitfield_setHeaderTagOther _ tag objectFields tagFits

/-- `lean_align` rounds up. -/
theorem le_alignObjectSize (size : Int) :
    size ≤ alignObjectSize size := by
  unfold alignObjectSize
  split <;> omega

/-- `lean_align` returns a multiple of `LEAN_OBJECT_SIZE_DELTA`. -/
theorem alignObjectSize_emod (size : Int) :
    alignObjectSize size % 8 = 0 := by
  unfold alignObjectSize
  split <;> omega

/-- The constructor block contains the requested bytes. -/
theorem constructorAllocationBytes_le_blockBytes
    (objectFields usizeFields scalarBytes : Nat) :
    constructorAllocationBytes objectFields usizeFields scalarBytes ≤
      constructorBlockBytes objectFields usizeFields scalarBytes :=
  le_alignObjectSize _

/-- Every constructor request covers the eight-byte object header. -/
theorem eight_le_constructorAllocationBytes
    (objectFields usizeFields scalarBytes : Nat) :
    8 ≤ constructorAllocationBytes objectFields usizeFields scalarBytes := by
  simp [constructorAllocationBytes]
  omega

/--
The memory after `lean_alloc_ctor_memory(size)` returns (`lean.h:550-571`,
`LEAN_MIMALLOC`) with the allocator modeled by CompCert's `malloc`
(`Memory.State.malloc`): a fresh block with bounds `[-8, alignObjectSize size)`
whose word at `-8` holds `alignObjectSize size`, whose carrier at offset 4 is
`sizeFieldCarrier (alignObjectSize size)` and, when
`alignObjectSize size > size`, whose last word (at offset
`alignObjectSize size - 8`) is 0. `exists_constructorBlockMemory` shows that
it is `some` for every `size ≥ 8`.
-/
def constructorBlockMemory (memory : Memory.State) (size : Int) :
    Option Memory.State :=
  let blockBytes := alignObjectSize size
  ((memory.malloc blockBytes).bind fun allocated =>
      allocated.store .int32 memory.nextBlock 4
        (.int (sizeFieldCarrier blockBytes))).bind fun sized =>
    if size < blockBytes then
      sized.store .int64 memory.nextBlock (blockBytes - 8) (.long 0)
    else
      some sized

/-- The `malloc` and the stores of `constructorBlockMemory`. -/
private theorem constructorBlockMemory_stores
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory) :
    ∃ mallocMemory sized,
      memory.malloc (alignObjectSize size) = some mallocMemory ∧
      mallocMemory.store .int32 memory.nextBlock 4
          (.int (sizeFieldCarrier (alignObjectSize size))) = some sized ∧
        ((size < alignObjectSize size ∧
            sized.store .int64 memory.nextBlock
              (alignObjectSize size - 8) (.long 0) = some blockMemory) ∨
          (¬ size < alignObjectSize size ∧ blockMemory = sized)) := by
  simp only [constructorBlockMemory, Option.bind_eq_some_iff] at allocated
  obtain ⟨sized, ⟨mallocMemory, mallocEquation, sizedStore⟩, rest⟩ := allocated
  refine ⟨mallocMemory, sized, mallocEquation, sizedStore, ?_⟩
  by_cases padded : size < alignObjectSize size
  · rw [ite_eq_left padded] at rest
    exact .inl ⟨padded, rest⟩
  · rw [ite_eq_right padded] at rest
    exact .inr ⟨padded, (Option.some.inj rest).symm⟩

/-- A constructor block memory exists for every size covering the header. -/
theorem exists_constructorBlockMemory
    (memory : Memory.State) (size : Int) (large : 8 ≤ size) :
    ∃ blockMemory, constructorBlockMemory memory size = some blockMemory := by
  have lower := le_alignObjectSize size
  have multiple := alignObjectSize_emod size
  obtain ⟨mallocMemory, mallocEquation⟩ :=
    memory.malloc_exists (alignObjectSize size) (by omega)
  have sizeWritable :
      mallocMemory.validAccess .int32 memory.nextBlock 4 .writable = true := by
    rw [Memory.State.validAccess_malloc mallocEquation]
    exact
      memory.allocate_validAccess (-8) (alignObjectSize size) .int32 4
        .writable (by omega)
        (by simp [Memory.chunkSize]; omega)
        (by decide)
  obtain ⟨sized, sizedStore⟩ :=
    mallocMemory.store_exists_of_validAccess .int32 memory.nextBlock 4
      (.int (sizeFieldCarrier (alignObjectSize size))) sizeWritable
  by_cases padded : size < alignObjectSize size
  · have lastWritable :
        sized.validAccess .int64 memory.nextBlock
            (alignObjectSize size - 8) .writable = true := by
      rw [Memory.State.validAccess_store sizedStore,
        Memory.State.validAccess_malloc mallocEquation]
      exact
        memory.allocate_validAccess (-8) (alignObjectSize size) .int64
          (alignObjectSize size - 8) .writable (by omega)
          (by simp [Memory.chunkSize])
          (by
            simp [Memory.aligned, Memory.chunkAlignment]
            omega)
    obtain ⟨blockMemory, lastStore⟩ :=
      sized.store_exists_of_validAccess .int64 memory.nextBlock
        (alignObjectSize size - 8) (.long 0) lastWritable
    refine ⟨blockMemory, ?_⟩
    simp only [constructorBlockMemory, mallocEquation, sizedStore,
      Option.bind_some, ite_eq_left padded, lastStore]
  · refine ⟨sized, ?_⟩
    simp only [constructorBlockMemory, mallocEquation, sizedStore,
      Option.bind_some, ite_eq_right padded]

/-- `constructorBlockMemory` creates exactly one block. -/
theorem constructorBlockMemory_nextBlock
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory) :
    blockMemory.nextBlock =
      FrontendHelpers.positiveSucc memory.nextBlock := by
  obtain ⟨mallocMemory, sized, mallocEquation, sizedStore, rest⟩ :=
    constructorBlockMemory_stores allocated
  rcases rest with ⟨-, lastStore⟩ | ⟨-, rfl⟩
  · rw [Memory.State.nextBlock_store lastStore,
      Memory.State.nextBlock_store sizedStore,
      Memory.State.nextBlock_malloc mallocEquation]
  · rw [Memory.State.nextBlock_store sizedStore,
      Memory.State.nextBlock_malloc mallocEquation]

/-- `constructorBlockMemory` preserves every block that existed before. -/
theorem constructorBlockMemory_preservesExistingBlocks
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory) :
    memory.PreservesExistingBlocks blockMemory := by
  obtain ⟨mallocMemory, sized, mallocEquation, sizedStore, rest⟩ :=
    constructorBlockMemory_stores allocated
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  have afterSize :=
    (Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh
      sizedStore
  rcases rest with ⟨-, lastStore⟩ | ⟨-, rfl⟩
  · exact afterSize.store fresh lastStore
  · exact afterSize

/-- `constructorBlockMemory` has the access permissions of the bare allocation. -/
theorem constructorBlockMemory_validAccess
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory)
    (chunk : Clight.MemoryChunk) (block : Block) (offset : Int)
    (permission : Memory.Permission) :
    blockMemory.validAccess chunk block offset permission =
      (memory.allocate (-8) (alignObjectSize size)).1.validAccess chunk block
        offset permission := by
  obtain ⟨mallocMemory, sized, mallocEquation, sizedStore, rest⟩ :=
    constructorBlockMemory_stores allocated
  rcases rest with ⟨-, lastStore⟩ | ⟨-, rfl⟩
  · rw [Memory.State.validAccess_store lastStore,
      Memory.State.validAccess_store sizedStore,
      Memory.State.validAccess_malloc mallocEquation]
  · rw [Memory.State.validAccess_store sizedStore,
      Memory.State.validAccess_malloc mallocEquation]

/-- `constructorBlockMemory` has the current permissions of the bare allocation. -/
theorem constructorBlockMemory_currentPermission
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory) :
    blockMemory.currentPermission =
      (memory.allocate (-8) (alignObjectSize size)).1.currentPermission := by
  obtain ⟨mallocMemory, sized, mallocEquation, sizedStore, rest⟩ :=
    constructorBlockMemory_stores allocated
  rcases rest with ⟨-, lastStore⟩ | ⟨-, rfl⟩
  · rw [Memory.State.currentPermission_store lastStore,
      Memory.State.currentPermission_store sizedStore,
      Memory.State.currentPermission_malloc mallocEquation]
  · rw [Memory.State.currentPermission_store sizedStore,
      Memory.State.currentPermission_malloc mallocEquation]

/-- The carrier at offset 4 of `constructorBlockMemory` holds `m_cs_sz`. -/
theorem constructorBlockMemory_sizeFieldRead
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory)
    (large : 8 ≤ size) :
    blockMemory.load .int32 memory.nextBlock 4 =
      some (.int (sizeFieldCarrier (alignObjectSize size))) := by
  obtain ⟨mallocMemory, sized, mallocEquation, sizedStore, rest⟩ :=
    constructorBlockMemory_stores allocated
  have sizedRead :
      sized.load .int32 memory.nextBlock 4 =
        some (.int (sizeFieldCarrier (alignObjectSize size))) := by
    rw [Memory.State.load_store_same sizedStore]
    rw [Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.signedIntType)
      (chunk := .int32)
      (value := .int (sizeFieldCarrier (alignObjectSize size)))
      (by rfl) (by rfl)]
  rcases rest with ⟨padded, lastStore⟩ | ⟨-, rfl⟩
  · have multiple := alignObjectSize_emod size
    rw [Memory.State.load_store_other_same_block lastStore
      (by right; simp [Memory.chunkSize]; omega)]
    exact sizedRead
  · exact sizedRead

/-- The word at byte `-8` of `constructorBlockMemory` is the block size, `malloc`'s size word. -/
theorem constructorBlockMemory_sizeWordRead
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory)
    (large : 8 ≤ size) :
    blockMemory.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (alignObjectSize size))) := by
  obtain ⟨mallocMemory, sized, mallocEquation, sizedStore, rest⟩ :=
    constructorBlockMemory_stores allocated
  have sizedRead :
      sized.load .int64 memory.nextBlock (-8) =
        some (.long (Offset.ofInt (alignObjectSize size))) := by
    rw [Memory.State.load_store_other_same_block sizedStore
      (by right; simp [Memory.chunkSize])]
    exact Memory.State.load_malloc mallocEquation
  rcases rest with ⟨-, lastStore⟩ | ⟨-, rfl⟩
  · have lower := le_alignObjectSize size
    rw [Memory.State.load_store_other_same_block lastStore
      (by right; simp [Memory.chunkSize]; omega)]
    exact sizedRead
  · exact sizedRead

/--
When `lean_align` rounds the size up, the last word of `constructorBlockMemory`
is 0 (`lean.h:554-566`).
-/
theorem constructorBlockMemory_lastWordRead
    {memory blockMemory : Memory.State}
    {size : Int}
    (allocated : constructorBlockMemory memory size = some blockMemory)
    (padded : size < alignObjectSize size) :
    blockMemory.load .int64 memory.nextBlock (alignObjectSize size - 8) =
      some (.long 0) := by
  obtain ⟨mallocMemory, sized, mallocEquation, sizedStore, rest⟩ :=
    constructorBlockMemory_stores allocated
  rcases rest with ⟨-, lastStore⟩ | ⟨unpadded, -⟩
  · rw [Memory.State.load_store_same lastStore]
    rw [Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.uint64Type)
      (chunk := .int64)
      (value := .long 0)
      (by rfl) trivial]
  · exact absurd padded unpadded

/--
For a size that is already a multiple of `LEAN_OBJECT_SIZE_DELTA`,
`constructorBlockMemory` is the `malloc` with `m_cs_sz` initialized.
-/
theorem constructorBlockMemory_of_aligned
    (memory : Memory.State) {size : Int}
    (aligned : alignObjectSize size = size) :
    constructorBlockMemory memory size =
      (memory.malloc size).bind fun allocated =>
        allocated.store .int32 memory.nextBlock 4
          (.int (sizeFieldCarrier size)) := by
  simp only [constructorBlockMemory, aligned, Int.lt_irrefl, ite_false]
  cases (memory.malloc size).bind (fun allocated =>
      allocated.store .int32 memory.nextBlock 4
        (.int (sizeFieldCarrier size))) <;>
    rfl

/--
The stores of `lean_alloc_ctor` (`lean.h:864-869`) after
`lean_alloc_ctor_memory` returned the block `constructorBlockMemory`:
`lean_set_st_header` (`lean.h:820-828`) stores the reference count 1 in
`m_rc` at offset 0, then assigns `m_tag` and `m_other` in the 32-bit carrier
at offset 4. A Clight bitfield assignment loads the carrier and stores it with
the field inserted; `packedHeaderStore` stores the carrier with both fields
inserted, keeping `m_cs_sz`.
-/
structure ConstructorAllocationMemoryCore
    (memory referenceCountMemory finalMemory : Memory.State)
    (tag objectFields usizeFields scalarBytes : Nat) : Prop where
  referenceCountStore :
    (constructorBlockMemory memory
        (constructorAllocationBytes objectFields usizeFields
          scalarBytes)).bind
      (fun blockMemory =>
        blockMemory.store .int32 memory.nextBlock 0 (.int Word32.one)) =
      some referenceCountMemory
  packedHeaderStore :
    ∃ carrier,
      referenceCountMemory.load .int32 memory.nextBlock 4 =
          some (.int carrier) ∧
        referenceCountMemory.store .int32 memory.nextBlock 4
            (.int (setHeaderTagOther carrier tag objectFields)) =
          some finalMemory

/--
The concrete memory transition performed by `lean_alloc_ctor` (`lean.h:864-869`
under `LEAN_MIMALLOC`): `lean_alloc_ctor_memory` followed by
`lean_set_st_header`. The allocator is CompCert's `malloc`, whose size word sits
at byte `-8` of the block; mimalloc's own metadata is outside CompCert memory, and
the represented object bytes are exact.
`ConstructorAllocationMemory.exists_stores` restates it with the header word
`packedConstructorHeader tag objectFields (constructorBlockBytes …)`.
-/
def ConstructorAllocationMemory
    (memory finalMemory : Memory.State)
    (tag objectFields usizeFields scalarBytes : Nat) : Prop :=
  ∃ referenceCountMemory,
    ConstructorAllocationMemoryCore memory referenceCountMemory finalMemory
      tag objectFields usizeFields scalarBytes

namespace ConstructorAllocationMemoryCore

/-- The block memory that the reference-count store starts from. -/
theorem exists_blockMemory
    {memory referenceCountMemory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (core :
      ConstructorAllocationMemoryCore memory referenceCountMemory finalMemory
        tag objectFields usizeFields scalarBytes) :
    ∃ blockMemory,
      constructorBlockMemory memory
          (constructorAllocationBytes objectFields usizeFields scalarBytes) =
        some blockMemory ∧
        blockMemory.store .int32 memory.nextBlock 0 (.int Word32.one) =
          some referenceCountMemory :=
  Option.bind_eq_some_iff.mp core.referenceCountStore

end ConstructorAllocationMemoryCore

namespace ConstructorAllocationMemory

/--
The transition is the block of `constructorBlockMemory`, the store of the
reference count 1 at offset 0, and the store of the header word
`packedConstructorHeader tag objectFields (constructorBlockBytes …)` at
offset 4.
-/
theorem exists_stores
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    ∃ blockMemory referenceCountMemory,
      constructorBlockMemory memory
          (constructorAllocationBytes objectFields usizeFields scalarBytes) =
        some blockMemory ∧
        blockMemory.store .int32 memory.nextBlock 0 (.int Word32.one) =
          some referenceCountMemory ∧
        referenceCountMemory.store .int32 memory.nextBlock 4
            (.int
              (packedConstructorHeader tag objectFields
                (constructorBlockBytes objectFields usizeFields
                  scalarBytes))) =
          some finalMemory := by
  rcases transition with ⟨referenceCountMemory, core⟩
  obtain ⟨blockMemory, allocated, referenceCountStore⟩ :=
    core.exists_blockMemory
  obtain ⟨carrier, carrierRead, headerStore⟩ := core.packedHeaderStore
  rw [Memory.State.load_store_other_same_block referenceCountStore
      (by left; simp [Memory.chunkSize]),
    constructorBlockMemory_sizeFieldRead allocated
      (eight_le_constructorAllocationBytes _ _ _)] at carrierRead
  simp only [Option.some.injEq, Value.int.injEq] at carrierRead
  subst carrierRead
  exact ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩

/-- The fresh allocation always has enough writable space for both words. -/
theorem exists_transition
    (memory : Memory.State)
    (tag objectFields usizeFields scalarBytes : Nat) :
    ∃ finalMemory,
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes := by
  have large := eight_le_constructorAllocationBytes objectFields usizeFields
    scalarBytes
  have lower := constructorAllocationBytes_le_blockBytes objectFields
    usizeFields scalarBytes
  obtain ⟨blockMemory, allocated⟩ :=
    exists_constructorBlockMemory memory
      (constructorAllocationBytes objectFields usizeFields scalarBytes) large
  have headerWritable :
      ∀ offset : Int, 0 ≤ offset → offset + 4 ≤ 8 →
        Memory.aligned .int32 offset = true →
        blockMemory.validAccess .int32 memory.nextBlock offset .writable =
          true := by
    intro offset nonnegative inside aligned
    rw [constructorBlockMemory_validAccess allocated]
    exact
      memory.allocate_validAccess (-8)
        (constructorBlockBytes objectFields usizeFields scalarBytes)
        .int32 offset .writable (by omega)
        (by simp [Memory.chunkSize]; omega)
        aligned
  obtain ⟨referenceCountMemory, referenceCountStore⟩ :=
    blockMemory.store_exists_of_validAccess .int32 memory.nextBlock 0
      (.int Word32.one) (headerWritable 0 (by decide) (by decide) (by decide))
  have packedHeaderWritable :
      referenceCountMemory.validAccess .int32 memory.nextBlock 4 .writable =
        true := by
    rw [Memory.State.validAccess_store referenceCountStore]
    exact headerWritable 4 (by decide) (by decide) (by decide)
  let carrier :=
    sizeFieldCarrier
      (constructorBlockBytes objectFields usizeFields scalarBytes)
  obtain ⟨finalMemory, packedHeaderStore⟩ :=
    referenceCountMemory.store_exists_of_validAccess .int32 memory.nextBlock 4
      (.int (setHeaderTagOther carrier tag objectFields))
      packedHeaderWritable
  refine ⟨finalMemory, referenceCountMemory, ?_, carrier, ?_, packedHeaderStore⟩
  · simp only [allocated, Option.bind_some, referenceCountStore]
  · rw [Memory.State.load_store_other_same_block referenceCountStore
        (by left; simp [Memory.chunkSize])]
    exact constructorBlockMemory_sizeFieldRead allocated large

/-- The complete allocator transition preserves all pre-existing blocks. -/
theorem preservesExistingBlocks
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  exact
    (((constructorBlockMemory_preservesExistingBlocks allocated).store fresh
      referenceCountStore).store fresh headerStore)

/-- Header initialization advances the CompCert allocation frontier once. -/
theorem nextBlock
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    finalMemory.nextBlock =
      FrontendHelpers.positiveSucc memory.nextBlock := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  rw [Memory.State.nextBlock_store headerStore,
    Memory.State.nextBlock_store referenceCountStore,
    constructorBlockMemory_nextBlock allocated]

/-- The fresh constructor block is valid after initialization. -/
theorem validBlock
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    finalMemory.validBlock memory.nextBlock := by
  have allocatedValid :=
    memory.allocate_validBlock_new (-8)
      (constructorBlockBytes objectFields usizeFields scalarBytes)
  unfold Memory.State.validBlock at allocatedValid ⊢
  rw [transition.nextBlock]
  exact allocatedValid

/--
Every access permission on the fresh block is that of a bare allocation with
bounds `[-8, constructorBlockBytes)`.
-/
theorem validAccess_nextBlock
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes)
    (chunk : Clight.MemoryChunk) (offset : Int)
    (permission : Memory.Permission) :
    finalMemory.validAccess chunk memory.nextBlock offset permission =
      (memory.allocate (-8)
        (constructorBlockBytes objectFields usizeFields scalarBytes)).1.validAccess
          chunk memory.nextBlock offset permission := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  rw [Memory.State.validAccess_store headerStore,
    Memory.State.validAccess_store referenceCountStore,
    constructorBlockMemory_validAccess allocated]
  rfl

/--
The fresh block has bounds `[-8, constructorBlockBytes)`: the current
permission at `offset` is `freeable` inside `[-8, constructorBlockBytes)` and
absent outside.
-/
theorem currentPermission_nextBlock
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes)
    (offset : Int) :
    finalMemory.currentPermission memory.nextBlock offset =
      if -8 ≤ offset ∧
          offset < constructorBlockBytes objectFields usizeFields scalarBytes
      then some .freeable
      else none := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  rw [Memory.State.currentPermission_store headerStore,
    Memory.State.currentPermission_store referenceCountStore,
    constructorBlockMemory_currentPermission allocated]
  unfold constructorBlockBytes
  simp only [Memory.State.allocate, Memory.updateBlock, ↓reduceIte]

/-- The fresh block has freeable current permission on `[-8, constructorBlockBytes)`. -/
theorem rangePermission_nextBlock
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    finalMemory.rangePermission .current memory.nextBlock (-8)
        (constructorBlockBytes objectFields usizeFields scalarBytes) .freeable =
      true := by
  have lower :=
    Int.le_trans (eight_le_constructorAllocationBytes objectFields usizeFields scalarBytes)
      (constructorAllocationBytes_le_blockBytes objectFields usizeFields scalarBytes)
  apply
    (finalMemory.rangePermission_eq_true_iff .current memory.nextBlock (-8) _ .freeable
      (by omega)).mpr
  intro offset lowerBound below
  simp [Memory.State.hasPermission, Memory.State.permissionAt,
    transition.currentPermission_nextBlock, lowerBound, below]

/--
Every object-field slot in the fresh constructor remains writable after the
reference-count and packed-header stores.
-/
theorem objectFieldWritable
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes)
    (index : Nat)
    (inside : index < objectFields) :
    finalMemory.validAccess .int64 memory.nextBlock
        (Int.ofNat (8 + 8 * index)) .writable =
      true := by
  rw [transition.validAccess_nextBlock]
  have lower := constructorAllocationBytes_le_blockBytes objectFields
    usizeFields scalarBytes
  exact
    memory.allocate_validAccess (-8)
      (constructorBlockBytes objectFields usizeFields scalarBytes)
      .int64 (Int.ofNat (8 + 8 * index)) .writable
      (Int.le_trans (by decide) (Int.natCast_nonneg _))
      (by
        simp [constructorAllocationBytes, constructorScalarBytes,
          Memory.chunkSize] at lower ⊢
        omega)
      (by
        simp [Memory.aligned, Memory.chunkAlignment])

/--
Every aligned typed access contained in the fresh constructor's scalar suffix
remains writable after the reference-count and packed-header stores.
-/
theorem scalarSuffixWritable
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes)
    (chunk : Clight.MemoryChunk)
    (offset : Nat)
    (inside :
      offset + Memory.chunkSize chunk ≤
        constructorScalarBytes usizeFields scalarBytes)
    (aligned :
      Memory.aligned chunk
        (Int.ofNat (8 + 8 * objectFields + offset)) =
      true) :
    finalMemory.validAccess chunk memory.nextBlock
        (Int.ofNat (8 + 8 * objectFields + offset)) .writable =
      true := by
  rw [transition.validAccess_nextBlock]
  have lower := constructorAllocationBytes_le_blockBytes objectFields
    usizeFields scalarBytes
  exact
    memory.allocate_validAccess (-8)
      (constructorBlockBytes objectFields usizeFields scalarBytes)
      chunk (Int.ofNat (8 + 8 * objectFields + offset)) .writable
      (Int.le_trans (by decide) (Int.natCast_nonneg _))
      (by
        have bound :
            8 + 8 * objectFields + offset + Memory.chunkSize chunk ≤
              8 + 8 * objectFields +
                constructorScalarBytes usizeFields scalarBytes := by
          omega
        simp [constructorAllocationBytes] at lower ⊢
        omega)
      aligned

/-- The reference count of the fresh constructor is 1. -/
theorem referenceCountRead
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  rw [Memory.State.load_store_other_same_block headerStore
      (by right; simp [Memory.chunkSize]),
    Memory.State.load_store_same referenceCountStore]
  rw [Memory.decode_encode_of_canonical
    (type := ProjectionHeaderClight.signedIntType)
    (chunk := .int32)
    (value := .int Word32.one)
    (by rfl) (by rfl)]

/-- The word at byte `-8` of the fresh constructor block is its size `constructorBlockBytes …`. -/
theorem sizeWordRead
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    finalMemory.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (constructorBlockBytes objectFields usizeFields scalarBytes))) := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  rw [Memory.State.load_store_other_same_block headerStore
      (by right; simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block referenceCountStore
      (by right; simp [Memory.chunkSize])]
  exact constructorBlockMemory_sizeWordRead allocated
    (eight_le_constructorAllocationBytes objectFields usizeFields scalarBytes)

/--
The header word of the fresh constructor is
`packedConstructorHeader tag objectFields (constructorBlockBytes …)`:
`m_cs_sz` is the block size, `m_other` the object-field count and `m_tag` the
tag.
-/
theorem headerRead
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    finalMemory.load .int32 memory.nextBlock 4 =
      some
        (.int
          (packedConstructorHeader tag objectFields
            (constructorBlockBytes objectFields usizeFields scalarBytes))) := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  rw [Memory.State.load_store_same headerStore]
  rw [Memory.decode_encode_of_canonical
    (type := ProjectionHeaderClight.signedIntType)
    (chunk := .int32)
    (value :=
      .int
        (packedConstructorHeader tag objectFields
          (constructorBlockBytes objectFields usizeFields scalarBytes)))
    (by rfl) (by rfl)]

/--
When `constructorBlockBytes` exceeds `constructorAllocationBytes`, the last
word of the fresh constructor is 0 (`lean.h:554-566`).
-/
theorem lastWordRead
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes)
    (padded :
      constructorAllocationBytes objectFields usizeFields scalarBytes <
        constructorBlockBytes objectFields usizeFields scalarBytes) :
    finalMemory.load .int64 memory.nextBlock
        (constructorBlockBytes objectFields usizeFields scalarBytes - 8) =
      some (.long 0) := by
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  have large := eight_le_constructorAllocationBytes objectFields usizeFields
    scalarBytes
  have multiple :=
    alignObjectSize_emod
      (constructorAllocationBytes objectFields usizeFields scalarBytes)
  unfold constructorBlockBytes at padded ⊢
  rw [Memory.State.load_store_other_same_block headerStore
      (by left; simp [Memory.chunkSize]; omega),
    Memory.State.load_store_other_same_block referenceCountStore
      (by left; simp [Memory.chunkSize]; omega)]
  exact constructorBlockMemory_lastWordRead allocated padded

/-- The initialized packed header exposes exactly the source constructor tag. -/
theorem tagRead
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes)
    (tagFits : tag < 256) :
    Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
      memory.nextBlock Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat tag)) := by
  have loaded := transition.headerRead
  unfold Memory.dereference
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
    ProjectionHeaderClight.signedIntType]
  have rangeValid :
      Memory.bitfieldRangeValid .i32 24 8 = true := by
    decide
  have valueSignedness :
      Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by
    decide
  have packedOffset :
      Int.ofNat (Offset.ofInt 4).toNat = 4 := by
    apply Offset.intOfNat_toNat_ofInt
    · decide
    · have bound : 4 < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (by decide))
      exact Int.ofNat_lt.mpr bound
  simp [rangeValid, valueSignedness, Memory.bitfieldCarrierChunk,
    Layout.packedHeaderOffset]
  change
    (match
        finalMemory.load .int32 memory.nextBlock
          (Int.ofNat (Offset.ofInt 4).toNat) with
      | some (Value.int carrier) =>
          some
            (Value.int
              (Memory.extractBitfield .i32 .unsigned 24 8 carrier))
      | _ => none) =
      some (Value.int (UInt32.ofNat tag))
  rw [packedOffset, loaded]
  simp [extractBitfield_packedConstructorHeader tag objectFields _ tagFits]

end ConstructorAllocationMemory

/--
`ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes memory
block`: every aligned access of any chunk inside the `size_t` and scalar
suffix of a constructor block with `objectFields` object fields (the
`constructorScalarBytes usizeFields scalarBytes` bytes from byte
`8 + 8 * objectFields`) is writable in `memory`.
`ConstructorAllocationMemory.scalarSuffixWritable` proves it for the fresh
block of `lean_alloc_ctor`.
-/
def ConstructorScalarSuffixWritable
    (objectFields usizeFields scalarBytes : Nat)
    (memory : Memory.State) (block : Block) : Prop :=
  ∀ (chunk : Clight.MemoryChunk) (offset : Nat),
    offset + Memory.chunkSize chunk ≤
        constructorScalarBytes usizeFields scalarBytes →
      Memory.aligned chunk (Int.ofNat (8 + 8 * objectFields + offset)) =
          true →
        memory.validAccess chunk block
            (Int.ofNat (8 + 8 * objectFields + offset)) .writable =
          true

namespace ConstructorScalarSuffixWritable

/-- Memories that agree at the block have the same writable suffix. -/
theorem ofAgreesAt
    {objectFields usizeFields scalarBytes : Nat}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (writable :
      ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes
        earlierMemory block)
    (agreement : earlierMemory.AgreesAt laterMemory block) :
    ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes
      laterMemory block := by
  intro chunk offset inside aligned
  rw [← agreement.validAccess]
  exact writable chunk offset inside aligned

/-- A store keeps every writable suffix. -/
theorem ofStore
    {objectFields usizeFields scalarBytes : Nat}
    {memory storedMemory : Memory.State}
    {block storedBlock : Block}
    {storedChunk : Clight.MemoryChunk}
    {storedOffset : Int}
    {storedValue : Value}
    (writable :
      ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes
        memory block)
    (stored :
      memory.store storedChunk storedBlock storedOffset storedValue =
        some storedMemory) :
    ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes
      storedMemory block := by
  intro chunk offset inside aligned
  rw [Memory.State.validAccess_store stored]
  exact writable chunk offset inside aligned

/-- A Clight assignment keeps every writable suffix. -/
theorem ofAssign
    {objectFields usizeFields scalarBytes : Nat}
    {memory assignedMemory : Memory.State}
    {block assignedBlock : Block}
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (writable :
      ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes
        memory block)
    (assignment :
      Memory.assign composites type memory assignedBlock offset bitfield
        value assignedMemory) :
    ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes
      assignedMemory block := by
  intro chunk start inside aligned
  rw [Memory.validAccess_assignLocation assignment]
  exact writable chunk start inside aligned

end ConstructorScalarSuffixWritable

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Concrete memory images of allocating scalar boxes

On the pinned LP64 runtime, `lean_box_uint64`, `lean_box_usize`,
`lean_box_float`, and `lean_box_float32` (`lean.h:3247-3281`) call
`lean_alloc_ctor(0, 0, 8)` (respectively `lean_alloc_ctor(0, 0, 4)` for
`float32`) and then store one typed scalar at byte offset eight. The request
is `sz = 16` (`sz = 12` for `float32`) and the block has `sz1 = 16` bytes in
every case; for `float32` the last word (offset 8) is zeroed before the
four-byte payload store. The header word is `0x00000010` (`m_cs_sz = 16`,
`m_other = 0`, `m_tag = 0`). This module follows that sequence in CompCert
memory and packages the resulting preservation, frontier, size, header, and
payload-readback facts.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- The four scalar representations whose Lean boxing helper allocates. -/
inductive AllocatingBoxedScalar where
  | uint64 (value : UInt64)
  | usize (value : UInt64)
  | float (bits : UInt64)
  | float32 (bits : UInt32)
  deriving Repr

namespace AllocatingBoxedScalar

/-- Compiler helper-table row implemented by this allocating scalar. -/
def boxingType :
    AllocatingBoxedScalar → Correspondence.ScalarBoxingType
  | .uint64 _ => .uint64
  | .usize _ => .usize
  | .float _ => .float
  | .float32 _ => .float32

/-- Source scalar represented by one allocating box. -/
def sourceScalar : AllocatingBoxedScalar → Runtime.Scalar
  | .uint64 value => .uint64 value
  | .usize value => .usize value
  | .float bits => .floatBits bits
  | .float32 bits => .float32Bits bits

/-- CompCert value written by the corresponding helper. -/
def targetValue : AllocatingBoxedScalar → Value
  | .uint64 value => .long value
  | .usize value => .long value
  | .float bits => .float bits
  | .float32 bits => .single bits

/-- Typed CompCert store used by the corresponding helper. -/
def memoryChunk : AllocatingBoxedScalar → Clight.MemoryChunk
  | .uint64 _ => .int64
  | .usize _ => .int64
  | .float _ => .float64
  | .float32 _ => .float32

/-- Clight scalar type used to read the stored payload. -/
def clightType : AllocatingBoxedScalar → Clight.CType
  | .uint64 _ => ProjectionHeaderClight.uint64Type
  | .usize _ => ProjectionHeaderClight.uint64Type
  | .float _ => ProjectionHeaderClight.float64Type
  | .float32 _ => ProjectionHeaderClight.float32Type

/-- Abstract machine-word slots occupied by the boxed scalar. -/
def usizeFields : AllocatingBoxedScalar → Nat
  | .usize _ => 1
  | _ => 0

/-- Abstract byte-suffix width occupied by the boxed scalar. -/
def scalarBytes : AllocatingBoxedScalar → Nat
  | .uint64 _ => 8
  | .usize _ => 0
  | .float _ => 8
  | .float32 _ => 4

/-- The typed payload starts immediately after the eight-byte object header. -/
def payloadOffset : Int :=
  8

/--
The payload chunk of an allocating box has as many bytes as its constructor's scalar area
`8 * usizeFields + scalarBytes`: 8 for `UInt64`, `USize` and `Float`, 4 for `Float32`.
-/
@[simp]
theorem chunkSize_eq (scalar : AllocatingBoxedScalar) :
    Memory.chunkSize scalar.memoryChunk =
      constructorScalarBytes scalar.usizeFields scalar.scalarBytes := by
  cases scalar <;>
    rfl

/-- The payload chunk of an allocating box is aligned at the payload offset 8. -/
@[simp]
theorem payloadAligned (scalar : AllocatingBoxedScalar) :
    Memory.aligned scalar.memoryChunk payloadOffset = true := by
  cases scalar <;>
    simp [memoryChunk, payloadOffset, Memory.aligned,
      Memory.chunkAlignment]

/-- The Clight payload type of an allocating box is read and written by value with its chunk. -/
@[simp]
theorem accessMode_eq (scalar : AllocatingBoxedScalar) :
    accessMode scalar.clightType =
      .byValue scalar.memoryChunk := by
  cases scalar <;>
    rfl

/-- The CompCert value written by the boxing helper is canonical (`Scalar.CanonicalFor`) for the payload type. -/
@[simp]
theorem canonical (scalar : AllocatingBoxedScalar) :
    Scalar.CanonicalFor scalar.clightType scalar.targetValue := by
  cases scalar <;>
    trivial

/-- The abstract allocated object is the source runtime's boxed scalar. -/
theorem initialObject_eq (scalar : AllocatingBoxedScalar) :
    Runtime.HeapObject.initialBoxedScalar .little scalar.sourceScalar =
      {
        header := {
          references := .singleThreaded 1
          tag := 0
          other := 0
        }
        payload :=
          match scalar with
          | .uint64 value =>
              .constructor [] []
                ((Runtime.Scalar.uint64 value).storedBytesLE?.getD [])
          | .usize value =>
              .constructor [] [value] []
          | .float bits =>
              .constructor [] []
                ((Runtime.Scalar.floatBits bits).storedBytesLE?.getD [])
          | .float32 bits =>
              .constructor [] []
                ((Runtime.Scalar.float32Bits bits).storedBytesLE?.getD [])
      } := by
  cases scalar <;>
    rfl

/-- The little-endian source object of an allocating box has constructor tag 0. -/
@[simp]
theorem initialObject_tag (scalar : AllocatingBoxedScalar) :
    (Runtime.HeapObject.initialBoxedScalar .little scalar.sourceScalar).header.tag =
      0 := by
  cases scalar <;>
    rfl

/-- Every allocating scalar box has an empty object-field prefix. -/
theorem initialObject_objectFields_eq
    (scalar : AllocatingBoxedScalar)
    {objectFields : List Runtime.Value}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload :
      (Runtime.HeapObject.initialBoxedScalar .little scalar.sourceScalar).payload =
        .constructor objectFields usizeFields scalarBytes) :
    objectFields = [] := by
  rw [scalar.initialObject_eq] at payload
  cases scalar <;>
    injection payload with objectFields_eq <;>
    exact objectFields_eq.symm

/-- Every allocating box occupies `sz1 = lean_align(sz, 8) = 16` bytes. -/
theorem blockBytes_eq (scalar : AllocatingBoxedScalar) :
    constructorBlockBytes 0 scalar.usizeFields scalar.scalarBytes = 16 := by
  cases scalar <;>
    simp only [usizeFields, scalarBytes] <;>
    decide

/-- The header word of every allocating box is `0x00000010`. -/
theorem header_eq (scalar : AllocatingBoxedScalar) :
    packedConstructorHeader 0 0
        (constructorBlockBytes 0 scalar.usizeFields scalar.scalarBytes) =
      0x00000010 := by
  rewrite [blockBytes_eq]
  apply UInt32.toBitVec_inj.mp
  simp only [packedConstructorHeader, setHeaderTagOther, sizeFieldCarrier, Memory.insertBitfield,
    UInt32.toBitVec_ofBitVec, FixedWidth.zeroExtend, FixedWidth.shiftLeft, FixedWidth.bitOr,
    FixedWidth.bitAnd, FixedWidth.bitNot]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit16 : ∀ j, Nat.testBit 16 j = decide (4 = j) := by
    intro j
    rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_two_pow]
  simp only [Int.reduceToNat, BitVec.truncate_eq_setWidth, UInt32.toBitVec_ofNat,
    UInt32.toBitVec_ofNat', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, Nat.zero_testBit, Nat.sub_zero, hi, bit16]
  by_cases h4 : 4 = i
  · subst h4
    decide
  · simp only [h4, decide_false, Bool.and_false, Bool.false_and, Bool.or_false]

end AllocatingBoxedScalar

/--
Fresh-block transition performed by one allocating scalar boxing helper:
constructor-header initialization followed by its typed payload store.
-/
def BoxedScalarAllocationMemory
    (memory finalMemory : Memory.State)
    (scalar : AllocatingBoxedScalar) : Prop :=
  ∃ headerMemory,
    ConstructorAllocationMemory memory headerMemory 0 0
        scalar.usizeFields scalar.scalarBytes ∧
      headerMemory.store scalar.memoryChunk memory.nextBlock
          AllocatingBoxedScalar.payloadOffset scalar.targetValue =
        some finalMemory

namespace BoxedScalarAllocationMemory

/-- Every allocating scalar helper has an exact concrete memory transition. -/
theorem exists_transition
    (memory : Memory.State)
    (scalar : AllocatingBoxedScalar) :
    ∃ finalMemory,
      BoxedScalarAllocationMemory memory finalMemory scalar := by
  obtain ⟨headerMemory, header⟩ :=
    ConstructorAllocationMemory.exists_transition memory 0 0
      scalar.usizeFields scalar.scalarBytes
  have writable :
      headerMemory.validAccess scalar.memoryChunk memory.nextBlock
          AllocatingBoxedScalar.payloadOffset .writable =
        true := by
    simpa [AllocatingBoxedScalar.payloadOffset] using
      ConstructorAllocationMemory.scalarSuffixWritable
        header scalar.memoryChunk 0
        (by
          simpa only [Nat.zero_add] using
            Nat.le_of_eq scalar.chunkSize_eq)
        (by
          simpa [AllocatingBoxedScalar.payloadOffset] using
            scalar.payloadAligned)
  obtain ⟨finalMemory, payloadStore⟩ :=
    headerMemory.store_exists_of_validAccess scalar.memoryChunk
      memory.nextBlock AllocatingBoxedScalar.payloadOffset
      scalar.targetValue writable
  exact
    ⟨finalMemory, headerMemory, header, payloadStore⟩

/-- The complete helper transition preserves every pre-existing block. -/
theorem preservesExistingBlocks
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    memory.PreservesExistingBlocks finalMemory := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  exact
    (ConstructorAllocationMemory.preservesExistingBlocks header).store fresh
      payloadStore

/-- The fresh boxed-scalar block is valid after its payload store. -/
theorem validBlock
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    finalMemory.validBlock memory.nextBlock := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  unfold Memory.State.validBlock
  rw [Memory.State.nextBlock_store payloadStore]
  exact ConstructorAllocationMemory.validBlock header

/-- A complete allocating box advances the CompCert frontier exactly once. -/
theorem nextBlock
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    finalMemory.nextBlock =
      FrontendHelpers.positiveSucc memory.nextBlock := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  rw [Memory.State.nextBlock_store payloadStore]
  exact ConstructorAllocationMemory.nextBlock header

/-- The exact typed payload written by the helper reads back unchanged. -/
theorem payloadRead
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    finalMemory.load scalar.memoryChunk memory.nextBlock
        AllocatingBoxedScalar.payloadOffset =
      some scalar.targetValue := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  rw [Memory.State.load_store_same payloadStore]
  exact
    congrArg some
      (Memory.decode_encode_of_canonical
        scalar.accessMode_eq scalar.canonical)

/-- The header word of a fresh boxed scalar is `0x00000010`. -/
theorem headerRead
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    finalMemory.load .int32 memory.nextBlock 4 =
      some (.int 0x00000010) := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  rw [Memory.State.load_store_other_same_block payloadStore
      (by right; simp [AllocatingBoxedScalar.payloadOffset, Memory.chunkSize]),
    header.headerRead, scalar.header_eq]

/--
A fresh boxed scalar has bounds `[-8, 16)`: the current permission at `offset`
is `freeable` inside `[-8, 16)` and absent outside.
-/
theorem currentPermission_nextBlock
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar)
    (offset : Int) :
    finalMemory.currentPermission memory.nextBlock offset =
      if -8 ≤ offset ∧ offset < 16 then some .freeable else none := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  rw [Memory.State.currentPermission_store payloadStore,
    header.currentPermission_nextBlock, scalar.blockBytes_eq]

/-- A fresh boxed scalar has freeable current permission on `[-8, 16)`. -/
theorem rangePermission_nextBlock
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    finalMemory.rangePermission .current memory.nextBlock (-8) 16 .freeable = true := by
  apply
    (finalMemory.rangePermission_eq_true_iff .current memory.nextBlock (-8) 16 .freeable
      (by decide)).mpr
  intro offset lowerBound below
  simp [Memory.State.hasPermission, Memory.State.permissionAt,
    transition.currentPermission_nextBlock, lowerBound, below]

/-- The word at byte `-8` of a fresh boxed scalar is its block size 16. -/
theorem sizeWordRead
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    finalMemory.load .int64 memory.nextBlock (-8) = some (.long (Offset.ofInt 16)) := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  rw [Memory.State.load_store_other_same_block payloadStore
      (by right; simp [AllocatingBoxedScalar.payloadOffset, Memory.chunkSize]),
    header.sizeWordRead, scalar.blockBytes_eq]

/-- The payload store leaves the tag-zero constructor header readable. -/
theorem tagRead
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
      memory.nextBlock Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8)
      (.int Word32.zero) := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  have headerRead :=
    ConstructorAllocationMemory.tagRead header (by decide)
  unfold Memory.dereference at headerRead ⊢
  simp only [
    Memory.dereferenceLocation, Memory.State.loadPointer_eq,
    ProjectionHeaderClight.signedIntType,
    Memory.bitfieldRangeValid,
    Memory.bitfieldValueSignedness,
    Memory.bitfieldCarrierChunk,
    Layout.packedHeaderOffset
  ] at headerRead ⊢
  rw [Memory.State.load_store_other_same_block payloadStore] at *
  · have zero_eq : UInt32.ofNat 0 = Word32.zero := by
      decide
    simpa only [zero_eq] using headerRead
  · right
    have packedOffset :
        Int.ofNat (Offset.ofInt 4).toNat = 4 := by
      apply Offset.intOfNat_toNat_ofInt
      · decide
      · have bound : 4 < 2 ^ 64 :=
          Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
            (Nat.pow_le_pow_right (by decide) (by decide))
        exact Int.ofNat_lt.mpr bound
    rw [packedOffset]
    simp [AllocatingBoxedScalar.payloadOffset, Memory.chunkSize]

end BoxedScalarAllocationMemory

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Relation for one allocating scalar box

Ordinary constructor allocation reserves but does not initialize its scalar
suffix. The specialized scalar-boxing helpers do initialize that suffix.
This module therefore records the stronger payload fact only for blocks known
to have been produced by one of those helpers.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
One concrete block is the exact tag-zero representation of an allocating
source scalar. The payload field uses the helper-specific typed load.
-/
structure BoxedScalarRelation
    (scalar : AllocatingBoxedScalar)
    (memory : Memory.State)
    (block : Block) : Prop where
  validBlock :
    memory.validBlock block
  tagRead :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8)
      (.int Word32.zero)
  payloadRead :
    memory.load scalar.memoryChunk block
        AllocatingBoxedScalar.payloadOffset =
      some scalar.targetValue

namespace BoxedScalarRelation

/-- A completed helper allocation establishes the exact boxed-scalar relation. -/
theorem ofAllocation
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    BoxedScalarRelation scalar finalMemory memory.nextBlock where
  validBlock := transition.validBlock
  tagRead := transition.tagRead
  payloadRead := transition.payloadRead

end BoxedScalarRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Observable memory boundary for one runtime-object allocation

Several Lean runtime helpers create exactly one fresh object whose private
layout is not read by the surrounding generated Clight. The compiler proof
observes the fresh pointer, preservation of every existing block, and the
single-step allocation frontier.

Runtime-specific layers may strengthen the contents of the new block without
changing this reusable world-extension boundary.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The observable CompCert-memory effect of creating one fresh object. -/
structure ObjectAllocationMemory
    (memory finalMemory : Memory.State) : Prop where
  preservesExistingBlocks :
    memory.PreservesExistingBlocks finalMemory
  freshBlockValid :
    finalMemory.validBlock memory.nextBlock
  nextBlock :
    finalMemory.nextBlock =
      FrontendHelpers.positiveSucc memory.nextBlock

namespace ObjectAllocationMemory

/--
The one-object boundary is inhabited: a fresh CompCert block of one byte (`memory.allocate 0 1`),
with no object header or contents, meets it. This shows only that `ObjectAllocationMemory` is
satisfiable at every memory, not that an allocation of the runtime meets it: the size and the
contents of a runtime object are outside this shared interface, in the runtime layers.
-/
theorem exists_transition
    (memory : Memory.State) :
    ∃ finalMemory,
      ObjectAllocationMemory memory finalMemory := by
  let finalMemory := (memory.allocate 0 1).1
  refine ⟨finalMemory, ?_⟩
  exact {
    preservesExistingBlocks :=
      (Memory.State.PreservesExistingBlocks.refl memory).allocate 0 1
    freshBlockValid := by
      simpa [finalMemory] using
        memory.allocate_validBlock_new 0 1
    nextBlock := by
      simp [finalMemory, Memory.State.allocate]
  }

end ObjectAllocationMemory

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## MPZ and string allocations

`ObjectAllocationMemory` is also the observable boundary of the two other one-object
allocations. `lean_cstr_to_nat` returns an immediate value below the Lean64 small-natural bound
and above it creates one arbitrary-precision object, whose private GMP payload depends on the
selected runtime build; `lean_mk_string_unchecked` creates one fresh string object, whose
bytes, byte count, character count and returned pointer the string runtime layer records
separately. Generated Clight observes only the fresh object pointer and the allocation
frontier, so both use `ObjectAllocationMemory` and `ObjectAllocationMemory.exists_transition`.
-/

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Runtime.AllocatingBoxedScalar.boxingType
