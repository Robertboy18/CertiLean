/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArraySpace
public import CertiLean.Source.Claim.ScalarReserve

/-!
# The allocation and four stores of `lean_alloc_sarray`

The header holds the element width. The two size fields count elements, while
the leading allocation word and block permissions use bytes. All stores are
confined to one fresh block. No fact about uninitialized slots is required.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarReserve

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind)

/-- The scalar-array tag and the unmarked element width share a word. -/
def header (kind : ScalarKind) : UInt32 :=
  setHeaderTagOther (sizeFieldCarrier 0) (CertiLean.Runtime.SpecialTag.encode .scalarArray) kind.width

/-- Successful malloc and initialization of the header before any payload write. -/
def Stores (kind : ScalarKind) (m : Memory.State) (n c : Nat) (out : Memory.State) : Prop :=
  ∃ alloc counted headed sized,
    m.malloc (Int.ofNat (arrayDataOffset + kind.offset c)) = some alloc ∧
    alloc.store .int32 m.nextBlock 0 (.int Word32.one) = some counted ∧
    counted.store .int32 m.nextBlock 4 (.int (header kind)) = some headed ∧
    headed.store .int64 m.nextBlock 8 (.long (UInt64.ofNat n)) = some sized ∧
    sized.store .int64 m.nextBlock 16 (.long (UInt64.ofNat c)) = some out

/-- Memory facts needed to load, modify and eventually release this allocation. -/
structure Layout (kind : ScalarKind) (m : Memory.State) (b : Block) (n c : Nat) : Prop where
  count : DecRef.CountAt m b Offset.zero 1
  tag : m.load .int32 b 4 = some (.int (header kind))
  capacity : m.load .int64 b 16 = some (.long (UInt64.ofNat c))
  allocation : m.load .int64 b (-8) =
    some (.long (Offset.ofInt (Int.ofNat (arrayDataOffset + kind.offset c))))
  free : m.rangePermission .current b (-8) (Int.ofNat (arrayDataOffset + kind.offset c)) .freeable = true
  write : m.rangePermission .current b 0 (Int.ofNat (arrayDataOffset + kind.offset c)) .writable = true
  size : m.load .int64 b 8 = some (.long (UInt64.ofNat n))

/-- The memory model always has space for the four stores of a new scalar array. -/
theorem allocate (kind : ScalarKind) (m : Memory.State) (n c : Nat) :
    ∃ out, Stores kind m n c out := by
  obtain ⟨alloc, allocated⟩ :=
    m.malloc_exists (Int.ofNat (arrayDataOffset + kind.offset c)) (Int.natCast_nonneg _)
  have ready {chunk : Clight.MemoryChunk} {pos : Int} (low : -8 ≤ pos)
      (high : pos + Int.ofNat (Memory.chunkSize chunk) ≤ 24)
      (aligned : Memory.aligned chunk pos = true) :
      alloc.validAccess chunk m.nextBlock pos .writable = true := by
    rw [Memory.State.validAccess_malloc allocated]
    exact m.allocate_validAccess _ _ _ _ _ low
      (by simp only [Int.ofNat_eq_natCast, arrayDataOffset] at *; omega) aligned
  obtain ⟨counted, count⟩ := alloc.store_exists_of_validAccess .int32 m.nextBlock 0
    (.int Word32.one) (ready (by decide) (by decide) (by decide))
  obtain ⟨headed, tag⟩ := counted.store_exists_of_validAccess .int32 m.nextBlock 4
    (.int (header kind)) (by
      rw [Memory.State.validAccess_store count]
      exact ready (by decide) (by decide) (by decide))
  obtain ⟨sized, size⟩ := headed.store_exists_of_validAccess .int64 m.nextBlock 8
    (.long (UInt64.ofNat n)) (by
      rw [Memory.State.validAccess_store tag, Memory.State.validAccess_store count]
      exact ready (by decide) (by decide) (by decide))
  obtain ⟨body, cap⟩ := sized.store_exists_of_validAccess .int64 m.nextBlock 16
    (.long (UInt64.ofNat c)) (by
      rw [Memory.State.validAccess_store size, Memory.State.validAccess_store tag,
        Memory.State.validAccess_store count]
      exact ready (by decide) (by decide) (by decide))
  exact ⟨body, alloc, counted, headed, sized, allocated, count, tag, size, cap⟩

variable {kind : ScalarKind} {m out : Memory.State} {n c : Nat}

/-- Reading back each field recovers the value stored there. -/
theorem Stores.layout (built : Stores kind m n c out) : Layout kind out m.nextBlock n c := by
  obtain ⟨_, _, _, _, allocated, count, tag, size, cap⟩ := built
  constructor
  · unfold DecRef.CountAt
    rw [Memory.State.load_store_other_same_block cap (Or.inr (by decide)),
      Memory.State.load_store_other_same_block size (Or.inr (by decide)),
      Memory.State.load_store_other_same_block tag (Or.inr (by decide))]
    exact DecRef.CountAt.of_store count
  · rw [Memory.State.load_store_other_same_block cap (Or.inr (by decide)),
      Memory.State.load_store_other_same_block size (Or.inr (by decide)),
      Memory.State.load_store_same tag,
      Memory.decode_encode_of_canonical (type := .int .i32 .unsigned Clight.noAttr)
        (value := .int (header kind)) rfl rfl]
  · rw [Memory.State.load_store_same cap,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat c)) rfl trivial]
  · rw [Memory.State.load_store_other_same_block cap (Or.inr (by decide)),
      Memory.State.load_store_other_same_block size (Or.inr (by decide)),
      Memory.State.load_store_other_same_block tag (Or.inr (by decide)),
      Memory.State.load_store_other_same_block count (Or.inr (by decide))]
    exact Memory.State.load_malloc allocated
  · rw [Memory.State.rangePermission_store cap, Memory.State.rangePermission_store size,
      Memory.State.rangePermission_store tag, Memory.State.rangePermission_store count,
      Memory.State.rangePermission_store allocated]
    exact m.allocate_rangePermission _ _ _
  · rw [Memory.State.rangePermission_store cap, Memory.State.rangePermission_store size,
      Memory.State.rangePermission_store tag, Memory.State.rangePermission_store count,
      Memory.State.rangePermission_store allocated]
    have present : 0 ≤ Int.ofNat (arrayDataOffset + kind.offset c) := Int.natCast_nonneg _
    apply Memory.State.rangePermission_of_subrange _ _ _ _ _ _ _ _
      (m.allocate_rangePermission (-8) _ _) <;> omega
  · rw [Memory.State.load_store_other_same_block cap (Or.inr (by decide)),
      Memory.State.load_store_same size,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat n)) rfl trivial]

/-- Only the fresh block is consumed and all old blocks are preserved. -/
theorem Stores.frame (built : Stores kind m n c out) :
    out.nextBlock = FrontendHelpers.positiveSucc m.nextBlock ∧ m.PreservesExistingBlocks out := by
  obtain ⟨_, _, _, _, allocated, count, tag, size, cap⟩ := built
  have unused : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  refine ⟨?_, ((((Memory.State.malloc_preservesExistingBlocks allocated).store unused count).store
    unused tag).store unused size).store unused cap⟩
  rw [Memory.State.nextBlock_store cap, Memory.State.nextBlock_store size,
    Memory.State.nextBlock_store tag, Memory.State.nextBlock_store count,
    Memory.State.nextBlock_malloc allocated]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarReserve
