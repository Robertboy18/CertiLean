/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRange
public import CertiLean.Runtime.Concrete.Alloc
public import CertiLean.Runtime.Concrete.Indexed

/-!
# String objects in CompCert memory

The memory effect of `lean_mk_string_unchecked(s, sz, len)` on the LP64 layout of
`lean_string_object` (`lean.h:239-245`, Lean 4.37): `m_rc` at offset 0, the carrier of `m_cs_sz`,
`m_other` and `m_tag` at offset 4, `m_size` at 8, `m_capacity` at 16, `m_length` at 24 and
`m_data` from 32.

`lean_mk_string_unchecked` is compiled C++ (`object.cpp`, not installed). Read by hand, its
machine code in `object.cpp.o` of the 4.37 `lib/lean/libleanrt.a` (offsets `0x6ff0-0x7065`)
computes `rsz = sz + 1`, panics when `32 + rsz` overflows, calls `mi_malloc(32 + rsz)` (the inlined
`lean_alloc_string(rsz, rsz, len)`, `lean.h:1432-1439`), writes the 8-byte word
`0xf900000000000001` at offset 0 (`m_rc = 1`, `m_cs_sz = 0`, `m_other = 0`,
`m_tag = LeanString`), `rsz` at 8 and 16 and `len` at 24, calls `memcpy(o + 32, s, sz)` and
writes the byte 0 at `32 + sz`. `stringAllocationMemory` models this sequence in CompCert's
memory model. The model writes the 8-byte header word as its two 4-byte halves, the same bytes;
`memcpy` copies the memory cells (`Memory.State.loadBytes`, `Memory.State.storeBytes`).

The model covers less than the C++ function:

* **A successful allocation.** The allocator is CompCert's own `malloc` (`Memory.State.malloc`),
  as for closures (`closureAllocationMemory`). It always succeeds
  (`Memory.State.malloc_exists`), so the model assumes that `mi_malloc` succeeds; an allocation
  failure of the real allocator is not modeled.
* **A source readable before the call.** The theorems about the copied bytes assume a source
  block that is valid before the call (`exists_stringAllocationMemory`,
  `stringAllocationMemory_dataRead`). The definition reads the source after the allocation and
  the header stores, so for a source that is not readable before the call (undefined behavior
  in C) it can still return a memory: from `Memory.empty` with `source = Memory.empty.nextBlock`,
  `sourceOffset = 0`, `byteCount = 1` and `length = 0` it copies a cell of the fresh block's own
  `m_rc` (`tests/CertiLeanTest/Decide/StringAllocation.lean` checks this case).
* **No refinement proof.** That the machine code of `lean_mk_string_unchecked` refines
  `stringAllocationMemory` is not proved: the reading of the machine code above is the only link
  between the runtime and the model, and the refinement is an open obligation of the trusted
  runtime.

* `stringDataOffset`, `stringHeaderWord`, `stringHeaderWord_eq`, `stringAllocationBytes`: the
  layout and the header word (`tests/CertiLeanTest/Decide/StringAllocation.lean` checks the
  member offsets against `LeanHeader.constants`, the bytes of the 8-byte header store and the
  tag byte);
* `stringAllocationMemory`: the model of `lean_mk_string_unchecked`: the fresh block, the stores
  and the copy;
* `exists_stringAllocationMemory`: in the model, it returns from every memory whose source bytes
  are readable from a valid block, for every byte count whose allocation size fits in 64 bits
  and every length;
* `stringAllocationMemory_objectAllocationMemory`: it is a one-object allocation
  (`ObjectAllocationMemory`), the boundary of the string runtime layer;
* `stringAllocationMemory_headerReads`, `_dataRead`, `_terminatorRead`: the initialized header,
  fields and bytes.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- `sizeof(lean_string_object)` on LP64 (`lean.h:239-245`), the offset of `m_data`. -/
def stringDataOffset : Nat := 32

/-- The carrier at offset 4 of a fresh string: `m_cs_sz = 0`, `m_other = 0` and
`m_tag = LeanString` (`LeanHeader.constants.stringTag`, `lean.h:124`). -/
def stringHeaderWord : UInt32 :=
  setHeaderTagOther (sizeFieldCarrier 0) LeanHeader.constants.stringTag 0

/-- The upper half of the word `0xf900000000000001` that `lean_mk_string_unchecked` writes at
offset 0 is `stringHeaderWord`. -/
theorem stringHeaderWord_eq : stringHeaderWord = 0xf9000000 := by
  decide

/-- The size `sizeof(lean_string_object) + (byteCount + 1)` that `lean_mk_string_unchecked`
passes to `mi_malloc` for `byteCount` bytes (the capacity `byteCount + 1` holds the NUL). -/
def stringAllocationBytes (byteCount : Nat) : Int :=
  ((stringDataOffset + (byteCount + 1) : Nat) : Int)

/--
The model of the memory after `lean_mk_string_unchecked(s, byteCount, length)` returns, where `s`
points to offset `sourceOffset` of `source`: a fresh `malloc` block (`Memory.State.malloc`, which
always succeeds: a successful `mi_malloc` is assumed) with bounds
`[-8, stringAllocationBytes byteCount)` and the size word at `-8`, with `m_rc = 1`, the header
word `stringHeaderWord`, `m_size = m_capacity = byteCount + 1` and `m_length = length`, then
the `byteCount` cells of `s` copied to `m_data` and the byte 0 after them. That the machine code
refines this model is not proved (see the module documentation).

It is `none` when `32 + (byteCount + 1)` does not fit in 64 bits, where the call does not
return (the machine code panics with `lean_internal_panic_overflow` or, for
`byteCount = 2^64 - 1`, copies `2^64 - 1` bytes into a 32-byte block), and when the source
cells are not readable in the memory after the header stores. The source is read after the
allocation, so the model describes the call only for a source that is readable before it (the
premises `valid` and `readable` of `exists_stringAllocationMemory`): for a source block that is
not valid before the call, such as `memory.nextBlock`, it can read cells of the fresh block and
return a memory.
-/
def stringAllocationMemory (memory : Memory.State) (source : Block) (sourceOffset : Int)
    (byteCount length : Nat) : Option Memory.State :=
  if stringDataOffset + (byteCount + 1) < UInt64.size then
    (memory.malloc (stringAllocationBytes byteCount)).bind fun allocated =>
      (allocated.store .int32 memory.nextBlock 0 (.int Word32.one)).bind fun counted =>
        (counted.store .int32 memory.nextBlock 4 (.int stringHeaderWord)).bind fun headed =>
          (headed.store .int64 memory.nextBlock 8 (.long (UInt64.ofNat (byteCount + 1)))).bind
            fun sized =>
              (sized.store .int64 memory.nextBlock 16
                  (.long (UInt64.ofNat (byteCount + 1)))).bind fun capacityStored =>
                (capacityStored.store .int64 memory.nextBlock 24
                    (.long (UInt64.ofNat length))).bind fun lengthStored =>
                  (lengthStored.loadBytes source sourceOffset (byteCount : Int)).bind
                    fun cells =>
                      (lengthStored.storeBytes memory.nextBlock (stringDataOffset : Int)
                          cells).bind fun copied =>
                        copied.store .int8Unsigned memory.nextBlock
                          ((stringDataOffset + byteCount : Nat) : Int) (.int 0)
  else
    none

/-- The size check, the `malloc`, the five stores, the copy and the final store of
`stringAllocationMemory`. -/
theorem stringAllocationMemory_stores {memory finalMemory : Memory.State} {source : Block}
    {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    stringDataOffset + (byteCount + 1) < UInt64.size ∧
    ∃ blockMemory counted headed sized capacityStored lengthStored cells copied,
      memory.malloc (stringAllocationBytes byteCount) = some blockMemory ∧
      blockMemory.store .int32 memory.nextBlock 0 (.int Word32.one) = some counted ∧
      counted.store .int32 memory.nextBlock 4 (.int stringHeaderWord) = some headed ∧
      headed.store .int64 memory.nextBlock 8 (.long (UInt64.ofNat (byteCount + 1))) =
        some sized ∧
      sized.store .int64 memory.nextBlock 16 (.long (UInt64.ofNat (byteCount + 1))) =
        some capacityStored ∧
      capacityStored.store .int64 memory.nextBlock 24 (.long (UInt64.ofNat length)) =
        some lengthStored ∧
      lengthStored.loadBytes source sourceOffset (byteCount : Int) = some cells ∧
      lengthStored.storeBytes memory.nextBlock (stringDataOffset : Int) cells = some copied ∧
      copied.store .int8Unsigned memory.nextBlock ((stringDataOffset + byteCount : Nat) : Int)
        (.int 0) = some finalMemory := by
  unfold stringAllocationMemory at allocated
  split at allocated
  · rename_i fits
    simp only [Option.bind_eq_some_iff] at allocated
    obtain ⟨blockMemory, mallocEquation, counted, countedStore, headed, headedStore, sized,
      sizedStore, capacityStored, capacityStore, lengthStored, lengthStore, cells, loaded,
      copied, copyStore, terminatorStore⟩ := allocated
    exact ⟨fits, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells,
      copied, mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore,
      loaded, copyStore, terminatorStore⟩
  · contradiction

/-- Every naturally aligned access inside a fresh string block is writable. -/
private theorem stringBlock_writable (memory : Memory.State) (byteCount : Nat)
    (chunk : Clight.MemoryChunk) (offset : Int) (nonnegative : 0 ≤ offset)
    (inside : offset + Int.ofNat (Memory.chunkSize chunk) ≤ stringAllocationBytes byteCount)
    (alignment : Memory.aligned chunk offset = true) :
    (memory.allocate (-8) (stringAllocationBytes byteCount)).1.validAccess chunk
      memory.nextBlock offset .writable = true :=
  memory.allocate_validAccess (-8) (stringAllocationBytes byteCount) chunk offset .writable
    (by omega) inside alignment

/-- The range `[low, high)` inside a fresh string block is writable. -/
private theorem stringBlock_rangeWritable (memory : Memory.State) (byteCount : Nat)
    (low high : Int) (nonnegative : 0 ≤ low) (ordered : low ≤ high)
    (inside : high ≤ stringAllocationBytes byteCount) :
    (memory.allocate (-8) (stringAllocationBytes byteCount)).1.rangePermission .current
      memory.nextBlock low high .writable = true :=
  Memory.State.rangePermission_of_subrange _ .current _ (-8) (stringAllocationBytes byteCount)
    low high .writable (memory.allocate_rangePermission (-8) _ .writable)
    (by simp only [stringAllocationBytes]; omega) (by omega) inside ordered

/-- In CompCert's memory model, `stringAllocationMemory` returns from every memory in which its
`byteCount` source cells are readable from a valid block, for every `byteCount` with
`32 + (byteCount + 1) < 2^64` and every `length`. The allocation is `Memory.State.malloc`, which
always succeeds (`Memory.State.malloc_exists`): this is existence in the model, not a proof that
`mi_malloc` succeeds or that the machine code of `lean_mk_string_unchecked` refines the model. -/
theorem exists_stringAllocationMemory {memory : Memory.State} {source : Block}
    {sourceOffset : Int} {byteCount : Nat} {cells : List Memory.MemValue}
    (fits : stringDataOffset + (byteCount + 1) < UInt64.size)
    (valid : memory.validBlock source)
    (readable : memory.loadBytes source sourceOffset (byteCount : Int) = some cells)
    (length : Nat) :
    ∃ finalMemory,
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory := by
  have size : (33 : Int) + byteCount = stringAllocationBytes byteCount := by
    simp only [stringAllocationBytes, stringDataOffset]; omega
  obtain ⟨blockMemory, mallocEquation⟩ :=
    memory.malloc_exists (stringAllocationBytes byteCount) (by omega)
  have mallocStore := mallocEquation
  unfold Memory.State.malloc at mallocStore
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  obtain ⟨counted, countedStore⟩ :=
    blockMemory.store_exists_of_validAccess .int32 memory.nextBlock 0 (.int Word32.one)
      (by
        rw [Memory.State.validAccess_malloc mallocEquation]
        exact stringBlock_writable memory byteCount .int32 0 (by decide)
          (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega) (by decide))
  obtain ⟨headed, headedStore⟩ :=
    counted.store_exists_of_validAccess .int32 memory.nextBlock 4 (.int stringHeaderWord)
      (by
        rw [Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact stringBlock_writable memory byteCount .int32 4 (by decide)
          (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega) (by decide))
  obtain ⟨sized, sizedStore⟩ :=
    headed.store_exists_of_validAccess .int64 memory.nextBlock 8
      (.long (UInt64.ofNat (byteCount + 1)))
      (by
        rw [Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact stringBlock_writable memory byteCount .int64 8 (by decide)
          (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega) (by decide))
  obtain ⟨capacityStored, capacityStore⟩ :=
    sized.store_exists_of_validAccess .int64 memory.nextBlock 16
      (.long (UInt64.ofNat (byteCount + 1)))
      (by
        rw [Memory.State.validAccess_store sizedStore,
          Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact stringBlock_writable memory byteCount .int64 16 (by decide)
          (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega) (by decide))
  obtain ⟨lengthStored, lengthStore⟩ :=
    capacityStored.store_exists_of_validAccess .int64 memory.nextBlock 24
      (.long (UInt64.ofNat length))
      (by
        rw [Memory.State.validAccess_store capacityStore,
          Memory.State.validAccess_store sizedStore,
          Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact stringBlock_writable memory byteCount .int64 24 (by decide)
          (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega) (by decide))
  have preserved : memory.PreservesExistingBlocks lengthStored :=
    ((((Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh
      countedStore).store fresh headedStore).store fresh sizedStore).store fresh
        capacityStore |>.store fresh lengthStore
  have loaded : lengthStored.loadBytes source sourceOffset (byteCount : Int) = some cells := by
    rw [← preserved.loadBytes valid]
    exact readable
  have cellCount := Memory.State.length_of_loadBytes readable
  obtain ⟨copied, copyStore⟩ :=
    lengthStored.storeBytes_exists_of_rangePermission memory.nextBlock (stringDataOffset : Int)
      cells
      (by
        rw [Memory.State.rangePermission_store lengthStore,
          Memory.State.rangePermission_store capacityStore,
          Memory.State.rangePermission_store sizedStore,
          Memory.State.rangePermission_store headedStore,
          Memory.State.rangePermission_store countedStore,
          Memory.State.rangePermission_store mallocStore]
        exact stringBlock_rangeWritable memory byteCount _ _
          (by simp only [stringDataOffset]; omega)
          (by simp only [Int.ofNat_eq_natCast]; omega)
          (by simp only [stringDataOffset, Int.ofNat_eq_natCast, cellCount]; omega))
  obtain ⟨finalMemory, terminatorStore⟩ :=
    copied.store_exists_of_validAccess .int8Unsigned memory.nextBlock
      ((stringDataOffset + byteCount : Nat) : Int) (.int 0)
      (by
        rw [Memory.State.validAccess_storeBytes copyStore,
          Memory.State.validAccess_store lengthStore,
          Memory.State.validAccess_store capacityStore,
          Memory.State.validAccess_store sizedStore,
          Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact stringBlock_writable memory byteCount .int8Unsigned _ (by omega)
          (by simp only [Memory.chunkSize, stringDataOffset, Int.ofNat_eq_natCast]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment]))
  refine ⟨finalMemory, ?_⟩
  simp only [stringAllocationMemory, fits, ↓reduceIte, mallocEquation, countedStore,
    headedStore, sizedStore, capacityStore, lengthStore, loaded, copyStore, terminatorStore,
    Option.bind_some]

/-- The model `stringAllocationMemory` of `lean_mk_string_unchecked` creates exactly one block. -/
theorem stringAllocationMemory_nextBlock {memory finalMemory : Memory.State} {source : Block}
    {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    finalMemory.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
  obtain ⟨_, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells, copied,
    mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore, _,
    copyStore, terminatorStore⟩ := stringAllocationMemory_stores allocated
  rw [Memory.State.nextBlock_store terminatorStore, Memory.State.nextBlock_storeBytes copyStore,
    Memory.State.nextBlock_store lengthStore, Memory.State.nextBlock_store capacityStore,
    Memory.State.nextBlock_store sizedStore, Memory.State.nextBlock_store headedStore,
    Memory.State.nextBlock_store countedStore, Memory.State.nextBlock_malloc mallocEquation]

/-- The model `stringAllocationMemory` preserves every block that existed before. -/
theorem stringAllocationMemory_preservesExistingBlocks {memory finalMemory : Memory.State}
    {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨_, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells, copied,
    mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore, _,
    copyStore, terminatorStore⟩ := stringAllocationMemory_stores allocated
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  exact
    ((((((Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh
      countedStore).store fresh headedStore).store fresh sizedStore).store fresh
        capacityStore).store fresh lengthStore).storeBytes fresh copyStore |>.store fresh
          terminatorStore

/-- The model `stringAllocationMemory` is a one-object allocation: its memory effect refines
`ObjectAllocationMemory`, all that the `let` of a string literal uses of it. -/
theorem stringAllocationMemory_objectAllocationMemory {memory finalMemory : Memory.State}
    {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    ObjectAllocationMemory memory finalMemory where
  preservesExistingBlocks := stringAllocationMemory_preservesExistingBlocks allocated
  freshBlockValid := by
    have allocatedValid :=
      memory.allocate_validBlock_new (-8) (stringAllocationBytes byteCount)
    unfold Memory.State.validBlock at allocatedValid ⊢
    rw [stringAllocationMemory_nextBlock allocated]
    exact allocatedValid
  nextBlock := stringAllocationMemory_nextBlock allocated

/-- **The header of a fresh string**: `m_rc = 1`, the header word `stringHeaderWord`,
`m_size = m_capacity = byteCount + 1` and `m_length = length`. The copy and the terminator write
from `stringDataOffset` on, after the 32 header bytes, so each read is that of its own store. -/
theorem stringAllocationMemory_headerReads {memory finalMemory : Memory.State}
    {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) ∧
    finalMemory.load .int32 memory.nextBlock 4 = some (.int stringHeaderWord) ∧
    finalMemory.load .int64 memory.nextBlock 8 = some (.long (UInt64.ofNat (byteCount + 1))) ∧
    finalMemory.load .int64 memory.nextBlock 16 =
      some (.long (UInt64.ofNat (byteCount + 1))) ∧
    finalMemory.load .int64 memory.nextBlock 24 = some (.long (UInt64.ofNat length)) := by
  obtain ⟨_, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells, copied,
    mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore, _,
    copyStore, terminatorStore⟩ := stringAllocationMemory_stores allocated
  have header : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ (stringDataOffset : Int) →
      finalMemory.load chunk memory.nextBlock offset =
        lengthStored.load chunk memory.nextBlock offset := by
    intro chunk offset before
    rw [Memory.State.load_store_other_same_block terminatorStore
        (by simp only [stringDataOffset, Int.ofNat_eq_natCast] at before ⊢; omega),
      Memory.State.load_storeBytes_of_le copyStore before]
  have int32Read : ∀ word : UInt32,
      Memory.decode .int32 (Memory.encode .int32 (.int word)) = .int word := fun word =>
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
      (chunk := .int32) (value := .int word) (by rfl) (by rfl)
  have int64Read : ∀ word : UInt64,
      Memory.decode .int64 (Memory.encode .int64 (.long word)) = .long word := fun word =>
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
      (chunk := .int64) (value := .long word) (by rfl) trivial
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [header _ _ (by simp only [Memory.chunkSize, stringDataOffset, Int.ofNat_eq_natCast]; omega)]
  · rw [Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block sizedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block headedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same countedStore, int32Read]
  · rw [Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block sizedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same headedStore, int32Read]
  · rw [Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same sizedStore, int64Read]
  · rw [Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same capacityStore, int64Read]
  · rw [Memory.State.load_store_same lengthStore, int64Read]

/-- `m_data` of a fresh string holds the `byteCount` source cells, read in the memory before
the call. -/
theorem stringAllocationMemory_dataRead {memory finalMemory : Memory.State}
    {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory)
    (valid : memory.validBlock source) :
    finalMemory.loadBytes memory.nextBlock (stringDataOffset : Int) (byteCount : Int) =
      memory.loadBytes source sourceOffset (byteCount : Int) := by
  obtain ⟨_, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells, copied,
    mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore, loaded,
    copyStore, terminatorStore⟩ := stringAllocationMemory_stores allocated
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  have preserved : memory.PreservesExistingBlocks lengthStored :=
    ((((Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh
      countedStore).store fresh headedStore).store fresh sizedStore).store fresh
        capacityStore |>.store fresh lengthStore
  have copiedRead := Memory.State.loadBytes_storeBytes_same copyStore
  rw [Memory.State.length_of_loadBytes loaded] at copiedRead
  rw [Memory.State.loadBytes_store_of_le terminatorStore (by simp), copiedRead,
    preserved.loadBytes valid, loaded]

/-- The byte after `m_data`'s `byteCount` cells of a fresh string is 0. -/
theorem stringAllocationMemory_terminatorRead {memory finalMemory : Memory.State}
    {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    finalMemory.load .int8Unsigned memory.nextBlock ((stringDataOffset + byteCount : Nat) : Int) =
      some (.int 0) := by
  obtain ⟨_, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells, copied,
    mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore, _,
    copyStore, terminatorStore⟩ := stringAllocationMemory_stores allocated
  rw [Memory.State.load_store_same terminatorStore,
    Memory.decode_encode_of_canonical
      (type := .int .i8 .unsigned Clight.noAttr) (chunk := .int8Unsigned)
      (value := .int 0) (by rfl)
      (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend])]

end CertiLean.CompCert.V318.Concrete.Runtime
