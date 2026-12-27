/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayPush
public import CertiLean.Simulation.Concrete.RefCount

/-!
# Storage of a byte array

A counted buffer has a malloc size word and permissions for writes and release.
A persistent buffer need only be readable. Copying a shared buffer requires the
unmarked width-one header because a marked array can reject nonlinear use.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (arrayDataOffset)

/-- The unmarked `lean_sarray_object` header for one-byte elements. -/
def header (blockBytes : Int) : UInt32 :=
  setHeaderTagOther (sizeFieldCarrier blockBytes) (CertiLean.Runtime.SpecialTag.encode .scalarArray) 1

/-- Metadata of the storage, independently of the length and contents of its live prefix. -/
structure Buffer (m : Memory.State) (b : Block) (c : Nat) (rc : Int32) : Prop where
  count : DecRef.CountAt m b Offset.zero rc
  tag : ∃ bytes, m.load .int32 b 4 = some (.int (header bytes))
  capacity : m.load .int64 b 16 = some (.long (UInt64.ofNat c))
  fits : arrayDataOffset + c < UInt64.size
  allocation : rc ≠ 0 → m.load .int64 b (-8) = some (.long (Offset.ofInt (Int.ofNat (arrayDataOffset + c))))
  free : rc ≠ 0 → m.rangePermission .current b (-8) (Int.ofNat (arrayDataOffset + c)) .freeable = true
  write : rc ≠ 0 → m.rangePermission .current b 0 (Int.ofNat (arrayDataOffset + c)) .writable = true

namespace Buffer

variable {m out : Memory.State} {b : Block} {c : Nat} {r r' : Int32}

/-- A nonpersistent buffer permits a count write and a size write. -/
theorem valid (buf : Buffer m b c r) (owned : r ≠ 0) :
    m.validAccess .int32 b 0 .writable = true ∧ m.validAccess .int64 b 8 .writable = true := by
  constructor <;> apply Bool.and_eq_true_iff.mpr <;> refine ⟨?_, by decide⟩ <;>
    apply m.rangePermission_of_subrange _ _ _ _ _ _ _ (buf.write owned) <;>
    simp [arrayDataOffset, Memory.chunkSize] <;> omega

/-- Removing the final reference can free exactly the allocated range. -/
theorem release (buf : Buffer m b c r) (owned : r ≠ 0) : ∃ out, m.mallocFree b = some out := by
  have fits := buf.fits
  change arrayDataOffset + c < 2 ^ 64 at fits
  exact ⟨_, Memory.State.mallocFree_eq_clearRange (buf.allocation owned) (by simp only [Int.ofNat_eq_natCast]; omega)
    (by simp only [Int.ofNat_eq_natCast]; omega) (buf.free owned)⟩

/-- Changing any other block preserves the buffer. -/
theorem agrees (buf : Buffer m b c r) (same : m.AgreesAt out b) : Buffer out b c r := by
  refine ⟨?_, ?_, ?_, buf.fits, fun nz => ?_, fun nz => ?_, fun nz => ?_⟩
  · unfold DecRef.CountAt
    rw [← same.load]; exact buf.count
  · obtain ⟨bytes, read⟩ := buf.tag
    exact ⟨bytes, (same.load _ _).symm.trans read⟩
  · rw [← same.load]; exact buf.capacity
  · rw [← same.load]; exact buf.allocation nz
  · rw [← same.rangePermission]; exact buf.free nz
  · rw [← same.rangePermission]; exact buf.write nz

/-- A store disjoint from the malloc prefix, tag and capacity changes only the count
recorded in the invariant. Storing a size or a byte keeps that count as well. -/
theorem store (buf : Buffer m b c r)
    {chunk : Clight.MemoryChunk} {pos : Int} {value : Value}
    (written : m.store chunk b pos value = some out)
    (nonnegative : 0 ≤ pos)
    (tag : pos + Int.ofNat (Memory.chunkSize chunk) ≤ 4 ∨ 8 ≤ pos)
    (capacity : pos + Int.ofNat (Memory.chunkSize chunk) ≤ 16 ∨ 24 ≤ pos)
    (count : DecRef.CountAt out b Offset.zero r') (owned : r' ≠ 0 → r ≠ 0) :
    Buffer out b c r' := by
  refine ⟨count, ?_, ?_, buf.fits, fun nz => ?_, fun nz => ?_, fun nz => ?_⟩
  · obtain ⟨bytes, read⟩ := buf.tag
    exact ⟨bytes, (Memory.State.load_store_other_same_block written tag).trans read⟩
  · rw [Memory.State.load_store_other_same_block written capacity]
    exact buf.capacity
  · rw [Memory.State.load_store_other_same_block written (Or.inr nonnegative)]
    exact buf.allocation (owned nz)
  · rw [Memory.State.rangePermission_store written]; exact buf.free (owned nz)
  · rw [Memory.State.rangePermission_store written]; exact buf.write (owned nz)

end Buffer
end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite
