/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.ReplayByteBuffer
import CertiLean.Contract.Byte.ArrayCopySlice

/-!
# Allocating a fresh scalar array

The existing byte-buffer allocator initializes a width-one array, copies exactly
its live prefix and leaves all old blocks unchanged. The resulting metadata
allows both further writes and eventual release.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (byteArrayRep arrayDataOffset)

variable {m alloc counted headed sized body out : Memory.State} {c : Nat} {xs : List UInt8}

/-- A fresh scalar array extends the address space by one independent, exclusive buffer. -/
structure Fresh (m out : Memory.State) (c : Nat) (xs : List UInt8) : Prop where
  build : CertiLean.EndToEnd.Replay.ByteBuffer.build m c xs = some out
  frontier : out.nextBlock = FrontendHelpers.positiveSucc m.nextBlock
  old : m.PreservesExistingBlocks out
  buffer : Buffer out m.nextBlock c 1
  bytes : byteArrayRep.holds out xs (.pointer m.nextBlock Offset.zero)

/-- Each initialization store is confined to the new block. Its tag, count, capacity
and malloc size survive the byte copy. -/
private theorem initialized
    (fits : arrayDataOffset + c < UInt64.size)
    (allocated : m.malloc (Int.ofNat (arrayDataOffset + c)) = some alloc)
    (count : alloc.store .int32 m.nextBlock 0 (.int Word32.one) = some counted)
    (tag : counted.store .int32 m.nextBlock 4 (.int (header 0)) = some headed)
    (size : headed.store .int64 m.nextBlock 8 (.long (UInt64.ofNat xs.length)) = some sized)
    (cap : sized.store .int64 m.nextBlock 16 (.long (UInt64.ofNat c)) = some body) :
    Buffer body m.nextBlock c 1 := by
  refine ⟨?_, ?_, ?_, fits, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · unfold DecRef.CountAt
    rw [Memory.State.load_store_other_same_block cap (Or.inr (by decide)),
      Memory.State.load_store_other_same_block size (Or.inr (by decide)),
      Memory.State.load_store_other_same_block tag (Or.inr (by decide))]
    exact DecRef.CountAt.of_store count
  · refine ⟨0, ?_⟩
    rw [Memory.State.load_store_other_same_block cap (Or.inr (by decide)),
      Memory.State.load_store_other_same_block size (Or.inr (by decide)),
      Memory.State.load_store_same tag,
      Memory.decode_encode_of_canonical (type := .int .i32 .unsigned Clight.noAttr)
        (value := .int (header 0)) rfl rfl]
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
    apply Memory.State.rangePermission_of_subrange _ _ _ _ _ _ _ _
      (m.allocate_rangePermission (-8) _ _) <;> simp <;> omega

/-- A successful allocation and each C store give the executable allocator equation,
the frame for old objects and the exact bytes in the new object. -/
theorem Fresh.ofStores
    (room : xs.length ≤ c) (fits : arrayDataOffset + c < UInt64.size)
    (allocated : m.malloc (Int.ofNat (arrayDataOffset + c)) = some alloc)
    (count : alloc.store .int32 m.nextBlock 0 (.int Word32.one) = some counted)
    (tag : counted.store .int32 m.nextBlock 4 (.int (header 0)) = some headed)
    (size : headed.store .int64 m.nextBlock 8 (.long (UInt64.ofNat xs.length)) = some sized)
    (cap : sized.store .int64 m.nextBlock 16 (.long (UInt64.ofNat c)) = some body)
    (copy : body.storeBytes m.nextBlock arrayDataOffset (Memory.injectBytes xs) = some out) :
    Fresh m out c xs := by
  have unused : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold CertiLean.EndToEnd.Replay.ByteBuffer.build
    simp only [guard, ite_eq_left (And.intro room fits), pure, bind, Option.bind_eq_some_iff]
    exact ⟨(), trivial, body, Option.bind_eq_some_iff.mpr ⟨_, allocated,
      Option.bind_eq_some_iff.mpr ⟨_, count, Option.bind_eq_some_iff.mpr ⟨_, tag,
        Option.bind_eq_some_iff.mpr ⟨_, size, cap⟩⟩⟩⟩, copy⟩
  · rw [Memory.State.nextBlock_storeBytes copy, Memory.State.nextBlock_store cap,
      Memory.State.nextBlock_store size, Memory.State.nextBlock_store tag,
      Memory.State.nextBlock_store count, Memory.State.nextBlock_malloc allocated]
  · exact (((((Memory.State.malloc_preservesExistingBlocks allocated).store unused count).store
      unused tag).store unused size).store unused cap).storeBytes unused copy
  · exact (Frame.copy (off := 0) copy).buffer (initialized fits allocated count tag size cap)
  · refine ⟨_, rfl, Nat.lt_of_le_of_lt (Nat.add_le_add_left room _) fits, ?_, ?_⟩
    · rw [Memory.State.load_storeBytes_of_le copy (by decide),
        Memory.State.load_store_other_same_block cap (Or.inr (by decide)),
        Memory.State.load_store_same size,
        Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
          (value := .long (UInt64.ofNat xs.length)) rfl trivial]
    · intro i x read
      change out.load .int8Unsigned m.nextBlock (Int.ofNat (arrayDataOffset + i)) = _
      rw [show Int.ofNat (arrayDataOffset + i) = (arrayDataOffset : Int) + i by simp]
      exact ByteSlice.copiedByte copy read

/-- There is room for the complete initialization, including a zero-length payload. -/
theorem reserve (m : Memory.State) (room : xs.length ≤ c)
    (fits : arrayDataOffset + c < UInt64.size) : ∃ out, Fresh m out c xs := by
  obtain ⟨alloc, allocated⟩ := m.malloc_exists (Int.ofNat (arrayDataOffset + c)) (by simp; omega)
  have ready {chunk : Clight.MemoryChunk} {pos : Int} (low : -8 ≤ pos)
      (high : pos + Int.ofNat (Memory.chunkSize chunk) ≤ 24)
      (aligned : Memory.aligned chunk pos = true) :
      alloc.validAccess chunk m.nextBlock pos .writable = true := by
    rw [Memory.State.validAccess_malloc allocated]
    exact m.allocate_validAccess _ _ _ _ _ low (by simp only [Int.ofNat_eq_natCast, arrayDataOffset] at *; omega) aligned
  obtain ⟨counted, count⟩ := alloc.store_exists_of_validAccess .int32 m.nextBlock 0
    (.int Word32.one) (ready (by decide) (by decide) (by decide))
  obtain ⟨headed, tag⟩ := counted.store_exists_of_validAccess .int32 m.nextBlock 4
    (.int (header 0)) (by rw [Memory.State.validAccess_store count]; exact ready (by decide) (by decide) (by decide))
  obtain ⟨sized, size⟩ := headed.store_exists_of_validAccess .int64 m.nextBlock 8
    (.long (UInt64.ofNat xs.length)) (by
      rw [Memory.State.validAccess_store tag, Memory.State.validAccess_store count]
      exact ready (by decide) (by decide) (by decide))
  obtain ⟨body, cap⟩ := sized.store_exists_of_validAccess .int64 m.nextBlock 16
    (.long (UInt64.ofNat c)) (by
      rw [Memory.State.validAccess_store size, Memory.State.validAccess_store tag,
        Memory.State.validAccess_store count]
      exact ready (by decide) (by decide) (by decide))
  obtain ⟨out, copy⟩ := body.storeBytes_exists_of_rangePermission m.nextBlock arrayDataOffset
    (Memory.injectBytes xs) (by
      simpa [Memory.injectBytes] using
        (initialized fits allocated count tag size cap).exclusive.range (off := 0) (n := xs.length)
          (by simpa using room))
  exact ⟨out, Fresh.ofStores room fits allocated count tag size cap copy⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite
