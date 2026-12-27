/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.Alloc

/-!
# Closure objects in CompCert memory

The memory effect of `lean_alloc_closure` (`lean.h:985-994`, Lean 4.37, `LEAN_MIMALLOC`) on the
LP64 layout of `lean_closure_object` (`lean.h:251-257`): `m_rc` at offset 0, the carrier of
`m_cs_sz`, `m_other` and `m_tag` at offset 4, `m_fun` at 8, `m_arity` at 16, `m_num_fixed` at 18
and `m_objs[i]` at `24 + 8 * i`.

`lean_alloc_closure(fun, arity, num_fixed)` calls the exported `lean_alloc_object(24 + 8 *
num_fixed)`, which in the 4.37 `libleanrt.a` is `mi_malloc` followed by `m_cs_sz = 0` (an object
that is not small), then `lean_set_st_header(o, LeanClosure, 0)` (`m_rc = 1`, `m_tag = 245`,
`m_other = 0`) and the three field stores. The fixed-argument slots stay uninitialized. The
allocator is modeled by CompCert's own `malloc` (`Memory.State.malloc`, CompCert 3.18
`extcall_malloc_sem`): the block has bounds `[-8, 24 + 8 * num_fixed)` and its word at `-8` holds
the size.

* `closureAllocationBytes`, `closureArgumentOffset`, `closureHeaderWord`, `halfwordValue`;
* `closureAllocationMemory`: the fresh block and the stores of `lean_alloc_closure`;
* `exists_closureAllocationMemory`: it succeeds from every memory;
* `closureAllocationMemory_nextBlock`, `_validBlock`, `_preservesExistingBlocks`,
  `_validAccess`: one fresh block with bounds `[-8, closureAllocationBytes num_fixed)`, earlier
  blocks unchanged;
* `closureAllocationMemory_referenceCountRead`, `_headerRead`, `_tagRead`, `_functionRead`,
  `_arityRead`, `_fixedCountRead`: the initialized header and fields.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The offset of `m_objs[index]` in a `lean_closure_object` (`lean.h:256`) on LP64. -/
def closureArgumentOffset (index : Nat) : Int :=
  Int.ofNat (24 + 8 * index)

/--
The size `sizeof(lean_closure_object) + sizeof(void*) * num_fixed` that `lean_alloc_closure`
passes to `lean_alloc_object` (`lean.h:988`) on LP64. It is the offset of `m_objs[num_fixed]`,
one past the last fixed argument, because `m_objs` is the trailing array of the object.
-/
def closureAllocationBytes (numFixed : Nat) : Int :=
  closureArgumentOffset numFixed

/-- `LeanClosure` (`lean.h:120`), the tag of a closure object. -/
def closureTag : Nat := 245

/--
The carrier at offset 4 of a fresh closure: `m_cs_sz = 0` (written by `lean_alloc_object`),
`m_other = 0` and `m_tag = LeanClosure` (written by `lean_set_st_header`).
-/
def closureHeaderWord : UInt32 :=
  setHeaderTagOther (sizeFieldCarrier 0) closureTag 0

/-- The value of a `uint16_t` field assigned from the `unsigned` argument `value`. -/
def halfwordValue (value : Nat) : Value :=
  .int (UInt16.ofNat value).toUInt32

/--
The memory after `lean_alloc_closure(function, arity, numFixed)` returns: a fresh `malloc` block
(`Memory.State.malloc`) with bounds `[-8, closureAllocationBytes numFixed)` and the size word at
`-8`, with `m_rc = 1`, the header word `closureHeaderWord`, `m_fun = function`,
`m_arity = arity` and `m_num_fixed = numFixed` (both truncated to 16 bits as by the C
assignment). The upper 16 bits of the carrier, which `mi_malloc` leaves uninitialized and
`lean_alloc_object` keeps, are written by `lean_set_st_header`.
-/
def closureAllocationMemory
    (memory : Memory.State) (function : Value) (arity numFixed : Nat) :
    Option Memory.State :=
  (memory.malloc (closureAllocationBytes numFixed)).bind fun allocated =>
    (allocated.store .int32 memory.nextBlock 0 (.int Word32.one)).bind fun counted =>
      (counted.store .int32 memory.nextBlock 4 (.int closureHeaderWord)).bind
        fun headed =>
          (headed.store .int64 memory.nextBlock 8 function).bind fun pointed =>
            (pointed.store .int16Unsigned memory.nextBlock 16
                (halfwordValue arity)).bind fun counted' =>
              counted'.store .int16Unsigned memory.nextBlock 18
                (halfwordValue numFixed)

/-- The `malloc` and the five stores of `closureAllocationMemory`. -/
theorem closureAllocationMemory_stores
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    ∃ blockMemory counted headed pointed arityStored,
      memory.malloc (closureAllocationBytes numFixed) = some blockMemory ∧
      blockMemory.store .int32 memory.nextBlock 0 (.int Word32.one) = some counted ∧
        counted.store .int32 memory.nextBlock 4 (.int closureHeaderWord) =
          some headed ∧
        headed.store .int64 memory.nextBlock 8 function = some pointed ∧
        pointed.store .int16Unsigned memory.nextBlock 16 (halfwordValue arity) =
          some arityStored ∧
        arityStored.store .int16Unsigned memory.nextBlock 18
            (halfwordValue numFixed) = some finalMemory := by
  simp only [closureAllocationMemory, Option.bind_eq_some_iff] at allocated
  obtain ⟨blockMemory, mallocEquation, counted, countedStore, headed, headedStore, pointed,
    pointedStore, arityStored, arityStore, fixedStore⟩ := allocated
  exact ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩

/-- Every naturally aligned access inside the header of a fresh closure block is writable. -/
private theorem closureBlock_writable
    (memory : Memory.State) (numFixed : Nat) (chunk : Clight.MemoryChunk)
    (offset : Int) (nonnegative : 0 ≤ offset)
    (inside : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24)
    (alignment : Memory.aligned chunk offset = true) :
    (memory.allocate (-8) (closureAllocationBytes numFixed)).1.validAccess chunk
      memory.nextBlock offset .writable = true :=
  memory.allocate_validAccess (-8) (closureAllocationBytes numFixed) chunk offset
    .writable (by omega)
    (by simp [closureAllocationBytes, closureArgumentOffset] at inside ⊢ <;> omega)
    alignment

/-- `lean_alloc_closure` succeeds from every memory. -/
theorem exists_closureAllocationMemory
    (memory : Memory.State) (function : Value) (arity numFixed : Nat) :
    ∃ finalMemory,
      closureAllocationMemory memory function arity numFixed = some finalMemory := by
  obtain ⟨blockMemory, mallocEquation⟩ :=
    memory.malloc_exists (closureAllocationBytes numFixed)
      (by simp [closureAllocationBytes, closureArgumentOffset] <;> omega)
  obtain ⟨counted, countedStore⟩ :=
    blockMemory.store_exists_of_validAccess .int32 memory.nextBlock 0
      (.int Word32.one)
      (by
        rw [Memory.State.validAccess_malloc mallocEquation]
        exact closureBlock_writable memory numFixed .int32 0 (by decide)
          (by simp [Memory.chunkSize]) (by decide))
  obtain ⟨headed, headedStore⟩ :=
    counted.store_exists_of_validAccess .int32 memory.nextBlock 4
      (.int closureHeaderWord)
      (by
        rw [Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact closureBlock_writable memory numFixed .int32 4 (by decide)
          (by simp [Memory.chunkSize]) (by decide))
  obtain ⟨pointed, pointedStore⟩ :=
    headed.store_exists_of_validAccess .int64 memory.nextBlock 8 function
      (by
        rw [Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact closureBlock_writable memory numFixed .int64 8 (by decide)
          (by simp [Memory.chunkSize]) (by decide))
  obtain ⟨arityStored, arityStore⟩ :=
    pointed.store_exists_of_validAccess .int16Unsigned memory.nextBlock 16
      (halfwordValue arity)
      (by
        rw [Memory.State.validAccess_store pointedStore,
          Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact closureBlock_writable memory numFixed .int16Unsigned 16 (by decide)
          (by simp [Memory.chunkSize]) (by decide))
  obtain ⟨finalMemory, fixedStore⟩ :=
    arityStored.store_exists_of_validAccess .int16Unsigned memory.nextBlock 18
      (halfwordValue numFixed)
      (by
        rw [Memory.State.validAccess_store arityStore,
          Memory.State.validAccess_store pointedStore,
          Memory.State.validAccess_store headedStore,
          Memory.State.validAccess_store countedStore,
          Memory.State.validAccess_malloc mallocEquation]
        exact closureBlock_writable memory numFixed .int16Unsigned 18 (by decide)
          (by simp [Memory.chunkSize]) (by decide))
  refine ⟨finalMemory, ?_⟩
  simp only [closureAllocationMemory, mallocEquation, countedStore, headedStore, pointedStore,
    arityStore, fixedStore, Option.bind_some]

/-- `lean_alloc_closure` creates exactly one block. -/
theorem closureAllocationMemory_nextBlock
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.nextBlock_store fixedStore, Memory.State.nextBlock_store arityStore,
    Memory.State.nextBlock_store pointedStore, Memory.State.nextBlock_store headedStore,
    Memory.State.nextBlock_store countedStore, Memory.State.nextBlock_malloc mallocEquation]

/-- The fresh closure block is valid after `lean_alloc_closure`. -/
theorem closureAllocationMemory_validBlock
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.validBlock memory.nextBlock := by
  have allocatedValid :=
    memory.allocate_validBlock_new (-8) (closureAllocationBytes numFixed)
  unfold Memory.State.validBlock at allocatedValid ⊢
  rw [closureAllocationMemory_nextBlock allocated]
  exact allocatedValid

/-- `lean_alloc_closure` preserves every block that existed before. -/
theorem closureAllocationMemory_preservesExistingBlocks
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  exact
    ((((Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh
      countedStore).store fresh headedStore).store fresh pointedStore).store fresh
        arityStore |>.store fresh fixedStore

/--
Every access permission after `lean_alloc_closure` is that of the bare allocation with bounds
`[-8, closureAllocationBytes numFixed)`.
-/
theorem closureAllocationMemory_validAccess
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory)
    (chunk : Clight.MemoryChunk) (block : Block) (offset : Int)
    (permission : Memory.Permission) :
    finalMemory.validAccess chunk block offset permission =
      (memory.allocate (-8) (closureAllocationBytes numFixed)).1.validAccess chunk block
        offset permission := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.validAccess_store fixedStore, Memory.State.validAccess_store arityStore,
    Memory.State.validAccess_store pointedStore, Memory.State.validAccess_store headedStore,
    Memory.State.validAccess_store countedStore, Memory.State.validAccess_malloc mallocEquation]

/-- The fixed-argument slot `index < numFixed` of a fresh closure is writable. -/
theorem closureAllocationMemory_argumentWritable
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory)
    {index : Nat} (indexFits : index < numFixed) :
    finalMemory.validAccess .int64 memory.nextBlock (closureArgumentOffset index)
      .writable = true := by
  rw [closureAllocationMemory_validAccess allocated]
  exact
    memory.allocate_validAccess (-8) (closureAllocationBytes numFixed) .int64
      (closureArgumentOffset index) .writable
      (by simp [closureArgumentOffset] <;> omega)
      (by simp [closureArgumentOffset, closureAllocationBytes, Memory.chunkSize] <;> omega)
      (by simp [Memory.aligned, Memory.chunkAlignment, closureArgumentOffset] <;> omega)

/-- The reference count of a fresh closure is 1. -/
theorem closureAllocationMemory_referenceCountRead
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.load_store_other_same_block fixedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block arityStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block pointedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block headedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_same countedStore,
    Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.signedIntType) (chunk := .int32)
      (value := .int Word32.one) (by rfl) (by rfl)]

/-- The header word of a fresh closure is `closureHeaderWord`. -/
theorem closureAllocationMemory_headerRead
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.load .int32 memory.nextBlock 4 = some (.int closureHeaderWord) := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.load_store_other_same_block fixedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block arityStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block pointedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_same headedStore,
    Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.signedIntType) (chunk := .int32)
      (value := .int closureHeaderWord) (by rfl) (by rfl)]

/-- The word at byte `-8` of a fresh closure block is the size word that `malloc` stored. -/
theorem closureAllocationMemory_sizeWordRead
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (closureAllocationBytes numFixed))) := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.load_store_other_same_block fixedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block arityStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block pointedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block headedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block countedStore (by simp [Memory.chunkSize])]
  exact Memory.State.load_malloc mallocEquation

/-- The tag byte of `closureHeaderWord` is `LeanClosure`. -/
theorem extractBitfield_closureHeaderWord :
    Memory.extractBitfield .i32 .unsigned 24 8 closureHeaderWord =
      UInt32.ofNat closureTag :=
  extractBitfield_setHeaderTagOther _ closureTag 0 (by decide)

/-- `m_fun` of a fresh closure holds the function pointer passed to `lean_alloc_closure`. -/
theorem closureAllocationMemory_functionRead
    {memory finalMemory : Memory.State} {arity numFixed : Nat}
    {functionBlock : Block} {functionOffset : Offset}
    (allocated :
      closureAllocationMemory memory (.pointer functionBlock functionOffset) arity numFixed =
        some finalMemory) :
    finalMemory.load .int64 memory.nextBlock 8 =
      some (.pointer functionBlock functionOffset) := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.load_store_other_same_block fixedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block arityStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_same pointedStore,
    Memory.decode_encode_of_canonical
      (type := .pointer .void Clight.noAttr) (chunk := .int64)
      (value := .pointer functionBlock functionOffset) (by rfl) trivial]

/-- The `uint16_t` value `halfwordValue value` is canonical for its type. -/
private theorem halfwordValue_canonical (value : Nat) :
    Scalar.CanonicalFor (.int .i16 .unsigned Clight.noAttr) (halfwordValue value) := by
  simp [halfwordValue, Scalar.CanonicalFor, Word32.cast, Word32.ofBits,
    FixedWidth.zeroExtend]

/-- `m_arity` of a fresh closure holds the low 16 bits of `arity`. -/
theorem closureAllocationMemory_arityRead
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.load .int16Unsigned memory.nextBlock 16 = some (halfwordValue arity) := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.load_store_other_same_block fixedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_same arityStore,
    Memory.decode_encode_of_canonical
      (type := .int .i16 .unsigned Clight.noAttr) (chunk := .int16Unsigned)
      (value := halfwordValue arity) (by rfl) (halfwordValue_canonical arity)]

/-- `m_num_fixed` of a fresh closure holds the low 16 bits of `numFixed`. -/
theorem closureAllocationMemory_fixedCountRead
    {memory finalMemory : Memory.State} {function : Value} {arity numFixed : Nat}
    (allocated :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    finalMemory.load .int16Unsigned memory.nextBlock 18 =
      some (halfwordValue numFixed) := by
  obtain ⟨blockMemory, counted, headed, pointed, arityStored, mallocEquation, countedStore,
    headedStore, pointedStore, arityStore, fixedStore⟩ := closureAllocationMemory_stores allocated
  rw [Memory.State.load_store_same fixedStore,
    Memory.decode_encode_of_canonical
      (type := .int .i16 .unsigned Clight.noAttr) (chunk := .int16Unsigned)
      (value := halfwordValue numFixed) (by rfl) (halfwordValue_canonical numFixed)]

end CertiLean.CompCert.V318.Concrete.Runtime
