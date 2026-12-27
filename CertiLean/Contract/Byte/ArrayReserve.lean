/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayCopySlice
public import CertiLean.Contract.ReplayByteBuffer
public import CertiLean.Contract.Scalar.Reserve

import all CertiLean.Contract.ReplayByteBuffer

/-!
# Allocating a fresh scalar array

The existing byte-buffer allocator initializes a width-one array, copies exactly
its live prefix and leaves all old blocks unchanged. The resulting metadata
allows both further writes and eventual release.
-/

@[expose] public section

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
  have built : ScalarReserve.Stores .byte m xs.length c body :=
    ⟨_, _, _, _, allocated, count, tag, size, cap⟩
  have layout := built.layout
  exact ⟨layout.count, ⟨0, layout.tag⟩, layout.capacity, fits, fun _ => layout.allocation,
    fun _ => layout.free, fun _ => layout.write⟩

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
  obtain ⟨body, alloc, counted, headed, sized, allocated, count, tag, size, cap⟩ :=
    ScalarReserve.allocate .byte m xs.length c
  obtain ⟨out, copy⟩ := body.storeBytes_exists_of_rangePermission m.nextBlock arrayDataOffset
    (Memory.injectBytes xs) (by
      simpa [Memory.injectBytes] using
        (initialized fits allocated count tag size cap).exclusive.range (off := 0) (n := xs.length)
          (by simpa using room))
  exact ⟨out, Fresh.ofStores room fits allocated count tag size cap copy⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite
