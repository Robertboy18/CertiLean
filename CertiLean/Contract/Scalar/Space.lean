/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Append
public import CertiLean.Simulation.Concrete.RefCount

/-!
# Storage shared by byte arrays and float arrays

The header stores a capacity in elements. Only the allocation length and
permissions scale by the element width. A persistent constant need not have
a malloc prefix, nor grant permission to write or release its block.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind)

/-- A buffer with the unmarked scalar width. The count and allocation are
independent of the current length and contents of the live prefix. -/
structure Space (k : ScalarKind) (m : Memory.State) (b : Block) (c : Nat) (rc : Int32) : Prop where
  count : DecRef.CountAt m b Offset.zero rc
  tag : ∃ bytes, m.load .int32 b 4 = some (.int (setHeaderTagOther (sizeFieldCarrier bytes)
    (CertiLean.Runtime.SpecialTag.encode .scalarArray) k.width))
  capacity : m.load .int64 b 16 = some (.long (UInt64.ofNat c))
  fits : arrayDataOffset + k.offset c < UInt64.size
  allocation : rc ≠ 0 → m.load .int64 b (-8) =
    some (.long (Offset.ofInt (Int.ofNat (arrayDataOffset + k.offset c))))
  free : rc ≠ 0 → m.rangePermission .current b (-8)
    (Int.ofNat (arrayDataOffset + k.offset c)) .freeable = true
  write : rc ≠ 0 → m.rangePermission .current b 0
    (Int.ofNat (arrayDataOffset + k.offset c)) .writable = true

namespace Space

variable {k : ScalarKind} {m out : Memory.State} {b : Block} {c : Nat} {r r' : Int32}

/-- A nonpersistent buffer permits a count write and a size write. -/
theorem valid (buf : Space k m b c r) (owned : r ≠ 0) :
    m.validAccess .int32 b 0 .writable = true ∧ m.validAccess .int64 b 8 .writable = true := by
  constructor <;> apply Bool.and_eq_true_iff.mpr <;> refine ⟨?_, by decide⟩ <;>
    apply m.rangePermission_of_subrange _ _ _ _ _ _ _ (buf.write owned) <;>
    simp [arrayDataOffset, Memory.chunkSize] <;> omega

/-- Changing any other block preserves the buffer. -/
theorem agrees (buf : Space k m b c r) (same : m.AgreesAt out b) : Space k out b c r := by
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
recorded in the invariant. Storing a size or a scalar keeps that count as well. -/
theorem store (buf : Space k m b c r)
    {chunk : Clight.MemoryChunk} {pos : Int} {value : Value}
    (written : m.store chunk b pos value = some out)
    (nonnegative : 0 ≤ pos)
    (tag : pos + Int.ofNat (Memory.chunkSize chunk) ≤ 4 ∨ 8 ≤ pos)
    (capacity : pos + Int.ofNat (Memory.chunkSize chunk) ≤ 16 ∨ 24 ≤ pos)
    (count : DecRef.CountAt out b Offset.zero r') (owned : r' ≠ 0 → r ≠ 0) :
    Space k out b c r' := by
  refine ⟨count, ?_, ?_, buf.fits, fun nz => ?_, fun nz => ?_, fun nz => ?_⟩
  · obtain ⟨bytes, read⟩ := buf.tag
    exact ⟨bytes, (Memory.State.load_store_other_same_block written tag).trans read⟩
  · rw [Memory.State.load_store_other_same_block written capacity]
    exact buf.capacity
  · rw [Memory.State.load_store_other_same_block written (Or.inr nonnegative)]
    exact buf.allocation (owned nz)
  · rw [Memory.State.rangePermission_store written]; exact buf.free (owned nz)
  · rw [Memory.State.rangePermission_store written]; exact buf.write (owned nz)

end Space

/-- A represented buffer determines its own capacity, even though that
capacity is erased from the Lean value. -/
theorem Space.capacity_eq {k : ScalarKind} {m : Memory.State} {b : Block}
    {c d : Nat} {r s : Int32} (one : Space k m b c r) (two : Space k m b d s) :
    c = d := by
  have word := Value.long.inj (Option.some.inj (one.capacity.symm.trans two.capacity))
  have eq := congrArg UInt64.toNat word
  rw [UInt64.toNat_ofNat_of_lt' (ScalarKind.size_lt one.fits),
    UInt64.toNat_ofNat_of_lt' (ScalarKind.size_lt two.fits)] at eq
  exact eq

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray
