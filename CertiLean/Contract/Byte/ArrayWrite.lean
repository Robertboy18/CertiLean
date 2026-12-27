/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRange
public import CertiLean.Contract.Byte.ArraySpace

/-!
# Writable byte arrays

An in-place scalar-array write requires a single reference, a writable size field and writable
payload bytes up to the declared capacity. Each store performed by a push or slice preserves
those permissions and the header fields used to decide whether the next write can stay in place.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (arrayDataOffset)

/-- The metadata and permissions required for in-place writes to `dst`. -/
structure Writable (m : Memory.State) (dst : Block) (cap : Nat) : Prop where
  exclusive : m.load .int32 dst 0 = some (.int Word32.one)
  capacity : m.load .int64 dst 16 = some (.long (UInt64.ofNat cap))
  fits : arrayDataOffset + cap < UInt64.size
  size : m.validAccess .int64 dst 8 .writable = true
  data : m.rangePermission .current dst arrayDataOffset
    (Int.ofNat (arrayDataOffset + cap)) .writable = true

variable {m out later : Memory.State} {dst : Block} {cap : Nat}

/-- A range of the allocated payload is writable, even beyond the initialized prefix. -/
theorem Writable.range (ready : Writable m dst cap) {off n : Nat} (inside : off + n ≤ cap) :
    m.rangePermission .current dst (Int.ofNat (arrayDataOffset + off))
      (Int.ofNat (arrayDataOffset + off) + Int.ofNat n) .writable = true := by
  apply m.rangePermission_of_subrange .current dst _ _ _ _ .writable ready.data <;>
    simp only [Int.ofNat_eq_natCast] <;> omega

/-- The next byte of a push can be stored whenever the buffer has room. -/
theorem Writable.byte (ready : Writable m dst cap) {off : Nat} (inside : off < cap) :
    m.validAccess .int8Unsigned dst (Int.ofNat (arrayDataOffset + off)) .writable = true := by
  simpa [Memory.State.validAccess, Memory.chunkSize, Memory.aligned, Memory.chunkAlignment]
    using ready.range (off := off) (n := 1) inside

/-- Changes to other blocks preserve a buffer's metadata and permissions. -/
theorem Writable.agrees (ready : Writable m dst cap) (same : m.AgreesAt out dst) :
    Writable out dst cap := by
  refine ⟨?_, ?_, ready.fits, ?_, ?_⟩
  · rw [← same.load]; exact ready.exclusive
  · rw [← same.load]; exact ready.capacity
  · rw [← same.validAccess]; exact ready.size
  · rw [← same.rangePermission]; exact ready.data

/-- The metadata of an exclusive counted buffer provides both write permissions. -/
theorem Buffer.exclusive (buf : Buffer m dst cap 1) : Writable m dst cap := by
  refine ⟨buf.count, buf.capacity, buf.fits, (buf.valid (by decide)).2, ?_⟩
  apply m.rangePermission_of_subrange _ _ _ _ _ _ _ (buf.write (by decide)) <;>
    simp [arrayDataOffset] <;> omega

/-- A write preserves the allocation frontier, the other blocks and the buffer's writability. -/
structure Frame (m out : Memory.State) (dst : Block) : Prop where
  frontier : out.nextBlock = m.nextBlock
  agrees : ∀ b, b ≠ dst → m.AgreesAt out b
  buffer : ∀ {c r}, Buffer m dst c r → Buffer out dst c r

/-- Empty writes need no change of memory. -/
theorem Frame.refl (m : Memory.State) (dst : Block) : Frame m m dst :=
  ⟨rfl, fun _ _ => .refl _ _, fun h => h⟩

/-- Compose the size and data writes in either order. -/
theorem Frame.trans (a : Frame m out dst) (b : Frame out later dst) : Frame m later dst :=
  ⟨b.frontier.trans a.frontier, fun q h => (a.agrees q h).trans (b.agrees q h),
    fun h => b.buffer (a.buffer h)⟩

/-- A typed store that misses the count and capacity preserves the frame. -/
theorem Frame.store {chunk : Clight.MemoryChunk} {pos : Int} {value : Value}
    (written : m.store chunk dst pos value = some out) (body : 8 ≤ pos)
    (cap : 24 ≤ pos ∨ pos + Int.ofNat (Memory.chunkSize chunk) ≤ 16) : Frame m out dst := by
  refine ⟨Memory.State.nextBlock_store written,
    fun _ ne => Memory.State.store_agreesAt_of_ne ne written, fun ready => ?_⟩
  apply ready.store written (by omega) (Or.inr body) cap.symm _ id
  unfold DecRef.CountAt
  rw [Memory.State.load_store_other_same_block written (Or.inr (by
    change (4 : Int) ≤ pos
    omega))]
  exact ready.count

/-- A copied range lies above both header fields. -/
theorem Frame.copy {off : Nat} {bytes : List UInt8}
    (written : m.storeBytes dst (Int.ofNat (arrayDataOffset + off))
      (Memory.injectBytes bytes) = some out) : Frame m out dst := by
  refine ⟨Memory.State.nextBlock_storeBytes written,
    fun _ ne => Memory.State.storeBytes_agreesAt_of_ne ne written, fun ready => ?_⟩
  refine ⟨?_, ?_, ?_, ready.fits, fun nz => ?_, fun nz => ?_, fun nz => ?_⟩
  · unfold DecRef.CountAt
    rw [Memory.State.load_storeBytes_of_le written (by
      change (4 : Int) ≤ Int.ofNat (arrayDataOffset + off)
      simp [arrayDataOffset]; omega)]
    exact ready.count
  · obtain ⟨bytes, read⟩ := ready.tag
    refine ⟨bytes, ?_⟩
    rw [Memory.State.load_storeBytes_of_le written
      (by simp [Memory.chunkSize, arrayDataOffset]; omega)]
    exact read
  · rw [Memory.State.load_storeBytes_of_le written
      (by simp [Memory.chunkSize, arrayDataOffset]; omega)]
    exact ready.capacity
  · rw [Memory.State.load_storeBytes_of_le written
      (by simp [Memory.chunkSize, arrayDataOffset]; omega)]
    exact ready.allocation nz
  · rw [Memory.State.rangePermission_storeBytes written]; exact ready.free nz
  · rw [Memory.State.rangePermission_storeBytes written]; exact ready.write nz

/-- The in-place push first writes the byte and then increments the size. -/
theorem push_frame {size : Nat} {b : UInt8}
    (stored : byteArrayPushStores m dst size b = some out) : Frame m out dst := by
  obtain ⟨_, byte, updated⟩ := Option.bind_eq_some_iff.mp stored
  have data : 24 ≤ ((arrayDataOffset + size : Nat) : Int) := by
    simp [arrayDataOffset]
    omega
  exact (Frame.store byte (by omega) (Or.inl data)).trans
    (Frame.store updated (by decide) (Or.inr (by decide)))

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite
