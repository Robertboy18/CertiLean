/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.StoreStore
public import CertiLean.Runtime.Concrete.Alloc
public import CertiLean.Simulation.Contract

/-!
# The contracts of the object allocators

The `static inline` functions of `lean.h` that make an array, a scalar array or a thunk take their
memory from one of two functions of the runtime library, compiled C++ without a body in the header:

* `allocObjectEntry`: `lean_alloc_object(sz)` (`src/runtime/object.cpp`) for the objects of any
  size. It sets the field `m_cs_sz` of the header to 0.
* `allocSmallObjectEntry`: `lean_alloc_small_object_core(sz)` (`src/runtime/mimalloc.cpp`) for the
  sizes that are multiples of 8 up to `MI_SMALL_SIZE_MAX`, which is 1024. It sets `m_cs_sz` to the
  size.

Both contracts say that the result is a new block of the size, from CompCert's `malloc`
(`objectMemory`), as for the constructor objects (`ConstructorAllocationMemory`). The two functions
write no other field. In particular the bytes `m_other` and `m_tag`, in the word of the header that
holds `m_cs_sz`, keep what the memory had there, and a block that was used before has any value. So
both contracts admit every word `left` that was there (`Allocated`), and the runtime chooses it at
each call. The runtime stops the program when there is no memory, and CompCert's `malloc` always
succeeds: the contracts are about the calls that return.

* `Room`: a block with bytes that can be written.
* `Cell`: an object with one owner, its header word and the two words after the header.
* `Allocated`: the outcomes of an allocation. There is one for every word `left`
  (`Allocated.exists`), and `Allocated.fresh` is what all of them have.
* `allocObject_returns`, `allocSmallObject_returns`: the outcome that a runtime with the contract
  has, at every memory and every size in the domain.
-/

@[expose] public section

attribute [-simp] Std.le_refl

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-! ## New blocks -/

/-- The block has `size` bytes from its byte 0 on that can be written. -/
structure Room (memory : Memory.State) (block : Block) (size : Nat) : Prop where
  /-- The block is allocated. -/
  valid : memory.validBlock block
  /-- Every aligned place in it can be written. -/
  writable : ∀ (chunk : Clight.MemoryChunk) (offset : Nat), offset + Memory.chunkSize chunk ≤ size →
    Memory.aligned chunk offset = true → memory.validAccess chunk block offset .writable = true

/-- The object of the block has one owner, the word `header` at byte 4, and the words `first` and
`second` after the header. -/
structure Cell (memory : Memory.State) (block : Block) (size : Nat) (header : UInt32)
    (first second : Value) : Prop where
  /-- The block has the size of the object. -/
  room : Room memory block size
  /-- The count is 1. -/
  count : memory.load .int32 block 0 = some (.int 1)
  /-- The word with `m_cs_sz`, `m_other` and `m_tag`. -/
  word : memory.load .int32 block 4 = some (.int header)
  /-- The first word after the header. -/
  first : memory.load .int64 block 8 = some first
  /-- The second word after the header. -/
  second : memory.load .int64 block 16 = some second

variable {memory later : Memory.State} {block : Block} {size : Nat}

/-- A store of a word into the block keeps its bytes writable. -/
theorem Room.store (room : Room memory block size) (chunk : Clight.MemoryChunk) (offset : Nat)
    (value : Value) (inside : offset + Memory.chunkSize chunk ≤ size)
    (aligned : Memory.aligned chunk offset = true) :
    ∃ after, memory.store chunk block offset value = some after ∧ Room after block size := by
  obtain ⟨after, stored⟩ := memory.store_exists_of_validAccess chunk block offset value
    (room.writable chunk offset inside aligned)
  refine ⟨after, stored, ?_, fun chunk' offset' inside' aligned' => ?_⟩
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store stored]
    exact room.valid
  · rw [Memory.State.validAccess_store stored]
    exact room.writable chunk' offset' inside' aligned'

/-- The bytes stay writable in a memory with the same block. -/
theorem Room.agrees (room : Room memory block size) (agreement : memory.AgreesAt later block)
    (valid : later.validBlock block) : Room later block size :=
  ⟨valid, fun chunk offset inside aligned => by
    rw [← agreement.validAccess]
    exact room.writable chunk offset inside aligned⟩

/-- The object is one of every memory with the same block. -/
theorem Cell.agrees {header : UInt32} {first second : Value}
    (cell : Cell memory block size header first second) (agreement : memory.AgreesAt later block)
    (valid : later.validBlock block) : Cell later block size header first second :=
  ⟨cell.room.agrees agreement valid, by rw [← agreement.load]; exact cell.count,
    by rw [← agreement.load]; exact cell.word, by rw [← agreement.load]; exact cell.first,
    by rw [← agreement.load]; exact cell.second⟩

/-! ## The allocators -/

/-- The word of the header at byte 4 after an allocation that sets `m_cs_sz` (bits 0 to 15) to
`small`: `m_other` and `m_tag` (bits 16 to 31) are those of the word `left` that was there. -/
def allocatedWord (small : Nat) (left : UInt32) : UInt32 :=
  Memory.insertBitfield 0 16 left (UInt32.ofNat small)

/-- The memory after the allocation of an object of `size` bytes: CompCert's `malloc`, then `word`
as the word of the header at byte 4. -/
def objectMemory (memory : Memory.State) (size : Nat) (word : UInt32) : Option Memory.State :=
  (memory.malloc size).bind fun allocated =>
    allocated.store .int32 memory.nextBlock 4 (.int word)

/-- **Every memory has the allocation of every size** that has room for a header: a new block of
this size with the word of the header, and no other change. -/
theorem objectMemory_exists (memory : Memory.State) {size : Nat} (large : 8 ≤ size)
    (word : UInt32) :
    ∃ after, objectMemory memory size word = some after ∧
      memory.PreservesExistingBlocks after ∧ Room after memory.nextBlock size ∧
        after.load .int32 memory.nextBlock 4 = some (.int word) := by
  obtain ⟨allocated, taken⟩ := memory.malloc_exists size (Int.natCast_nonneg _)
  have fresh : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  have room : Room allocated memory.nextBlock size := by
    refine ⟨?_, fun chunk offset inside aligned => ?_⟩
    · unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_malloc taken, FrontendHelpers.positiveSucc_toNat]
      omega
    · rw [Memory.State.validAccess_malloc taken]
      exact memory.allocate_validAccess (-8) size chunk offset .writable (by omega)
        (by simp only [Int.ofNat_eq_natCast]; omega) aligned
  obtain ⟨after, stored, kept⟩ := room.store .int32 4 (.int word) large rfl
  refine ⟨after, ?_, (Memory.State.malloc_preservesExistingBlocks taken).store fresh stored, kept,
    ?_⟩
  · simp only [objectMemory, taken, Option.bind_some]
    exact stored
  · exact (Memory.State.load_store_same stored).trans (congrArg some
      (Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
        (chunk := .int32) (value := .int word) rfl rfl))

/-- The outcomes of the allocation of an object of `size` bytes that sets `m_cs_sz` to `small`: the
new block of that size, with any word `left` under the fields that the allocator does not write. -/
def Allocated (small size : Nat) (memory : Memory.State) (result : Value) (after : Memory.State) :
    Prop :=
  result = .pointer memory.nextBlock Offset.zero ∧
    ∃ left : UInt32, objectMemory memory size (allocatedWord small left) = some after

/-- **Every word that an allocation can find has an outcome**, at every memory and every size with
room for a header. -/
theorem Allocated.exists (memory : Memory.State) (large : 8 ≤ size) (small : Nat) (left : UInt32) :
    ∃ after, Allocated small size memory (.pointer memory.nextBlock Offset.zero) after ∧
      after.load .int32 memory.nextBlock 4 = some (.int (allocatedWord small left)) :=
  have ⟨after, made, _, _, word⟩ := objectMemory_exists memory large _
  ⟨after, ⟨rfl, left, made⟩, word⟩

/-- **What every outcome has**: a pointer to a new block with room for the object, whose word at
byte 4 has the field `m_cs_sz` and some other bits. The blocks that were there are kept. -/
theorem Allocated.fresh {small : Nat} {result : Value} {after : Memory.State}
    (made : Allocated small size memory result after) (large : 8 ≤ size) :
    result = .pointer memory.nextBlock Offset.zero ∧ memory.PreservesExistingBlocks after ∧
      Room after memory.nextBlock size ∧ ∃ left : UInt32,
        after.load .int32 memory.nextBlock 4 = some (.int (allocatedWord small left)) := by
  obtain ⟨rfl, left, made⟩ := made
  obtain ⟨_, same, kept, room, word⟩ := objectMemory_exists memory large (allocatedWord small left)
  obtain rfl := Option.some.inj (made.symm.trans same)
  exact ⟨rfl, kept, room, left, word⟩

/-- The contract of `lean_object * lean_alloc_object(size_t sz)`: at every size below `2 ^ 64` with
room for a header, a new block of that size, with `m_cs_sz = 0`. -/
def allocObjectEntry : Entry where
  spec := ⟨"lean_alloc_object", [ScalarClight.uint64Type],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ arguments memory result finalMemory :=
    ∃ size : Nat, arguments = [.long (UInt64.ofNat size)] ∧ 8 ≤ size ∧ size < UInt64.size ∧
      Allocated 0 size memory result finalMemory

/-- The contract of `lean_object * lean_alloc_small_object_core(unsigned sz)`: at every positive
multiple of 8 up to `MI_SMALL_SIZE_MAX = 1024`, a new block of that size, with `m_cs_sz = sz`. -/
def allocSmallObjectEntry : Entry where
  spec := ⟨"lean_alloc_small_object_core", [ScalarClight.uint32Type],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ arguments memory result finalMemory :=
    ∃ size : Nat, arguments = [.int (UInt32.ofNat size)] ∧ 8 ≤ size ∧ size ≤ 1024 ∧ size % 8 = 0 ∧
      Allocated size size memory result finalMemory

/-- **A runtime with the contract of `lean_alloc_object` returns a new object** at every memory and
every size in the domain, whatever word the allocation finds. -/
theorem allocObject_returns {runtime : Runtime.Interface} {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf [allocObjectEntry] runtime ghost) (memory : Memory.State)
    (large : 8 ≤ size) (fits : size < UInt64.size) :
    ∃ after, runtime.externalCall allocObjectEntry.external [.long (UInt64.ofNat size)] memory
        runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) after ∧
      memory.PreservesExistingBlocks after ∧ Room after memory.nextBlock size ∧ ∃ left : UInt32,
        after.load .int32 memory.nextBlock 4 = some (.int (allocatedWord 0 left)) := by
  obtain ⟨_, some, _⟩ := Allocated.exists memory large 0 0
  obtain ⟨_, after, ⟨size', same, -, small, made⟩, call⟩ :=
    contracts.outcome (entry := allocObjectEntry) (List.mem_singleton_self _)
      ⟨size, rfl, large, fits, some⟩
  have words := congrArg UInt64.toNat (Value.long.inj (List.cons.inj same).1)
  rw [UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' small] at words
  subst words
  obtain ⟨rfl, fresh⟩ := made.fresh large
  exact ⟨after, call, fresh⟩

/-- **A runtime with the contract of `lean_alloc_small_object_core` returns a new object** at every
memory and every size in the domain, whatever word the allocation finds. -/
theorem allocSmallObject_returns {runtime : Runtime.Interface} {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf [allocSmallObjectEntry] runtime ghost)
    (memory : Memory.State) (large : 8 ≤ size) (small : size ≤ 1024) (multiple : size % 8 = 0) :
    ∃ after, runtime.externalCall allocSmallObjectEntry.external [.int (UInt32.ofNat size)] memory
        runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) after ∧
      memory.PreservesExistingBlocks after ∧ Room after memory.nextBlock size ∧ ∃ left : UInt32,
        after.load .int32 memory.nextBlock 4 = some (.int (allocatedWord size left)) := by
  obtain ⟨_, some, _⟩ := Allocated.exists memory large size 0
  obtain ⟨_, after, ⟨size', same, -, small', -, made⟩, call⟩ :=
    contracts.outcome (entry := allocSmallObjectEntry) (List.mem_singleton_self _)
      ⟨size, rfl, large, small, multiple, some⟩
  have bound : UInt32.size = 2 ^ 32 := rfl
  have words := congrArg UInt32.toNat (Value.int.inj (List.cons.inj same).1)
  rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at words
  subst words
  obtain ⟨rfl, fresh⟩ := made.fresh large
  exact ⟨after, call, fresh⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
