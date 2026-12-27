/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Copy
public import CertiLean.Contract.Scalar.Drop
public import CertiLean.Contract.Scalar.Space

/-!
# Reusing and releasing scalar storage

The same stride that bounds a typed write also determines the size of
the allocation reclaimed by the last reference. The size field is the
only header field touched by an append.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind)

variable {k : ScalarKind} {m out : Memory.State} {b : Block}
  {n c : Nat} {r : Int32} {xs : List k.Element} {x : k.Element}

/-- The result of allocating and initializing a buffer meets the same
storage invariant as a buffer passed to a later call. -/
theorem space_of_layout (layout : ScalarReserve.Layout k m b n c)
    (fits : arrayDataOffset + k.offset c < UInt64.size) : Space k m b c 1 :=
  ⟨layout.count, ⟨0, layout.tag⟩, layout.capacity, fits, fun _ => layout.allocation,
    fun _ => layout.free, fun _ => layout.write⟩

/-- Every counted array has the header needed when releasing the last reference. -/
theorem Space.special (buf : Space k m b c r) (nz : r ≠ 0) :
    SpecialHeader .scalarArray m b := by
  obtain ⟨bytes, word⟩ := buf.tag
  exact ScalarReserve.special k (bytes := bytes) word buf.capacity buf.fits
    (buf.allocation nz) (buf.free nz)

/-- All cases of the reference-count decrement admit a concrete run. -/
theorem Space.release (buf : Space k m b c r) : ∃ out, Dropped m out b r :=
  drop buf.count buf.special (fun nz => (buf.valid nz).1)

/-- A source surviving a copy has the updated count and retains all
its old elements and its original capacity. -/
theorem Dropped.buffer (released : Dropped m out b r)
    (buf : Space k m b c r) (old : k.rep.holds m xs (.pointer b Offset.zero))
    {next : Int32} (alive : CertiLean.Runtime.RcModel.decRef r = some next) :
    Space k out b c next ∧ k.rep.holds out xs (.pointer b Offset.zero) := by
  rcases released.survives next alive with ⟨rfl, rfl⟩ | ⟨nz, stored⟩
  · exact ⟨buf, old⟩
  · exact ⟨buf.store stored (by decide) (.inl (by decide)) (.inl (by decide))
      (.of_store stored) (fun _ => nz), ScalarKind.holds_store_count stored old⟩

/-- A free slot is writable at the required alignment, even though its
contents may be uninitialized. -/
theorem Space.slot (buf : Space k m b c 1) (room : n < c) :
    m.validAccess k.chunk b (Int.ofNat (arrayDataOffset + k.offset n)) .writable = true := by
  have endSlot := stride k room
  rw [succ_offset] at endSlot
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, by simpa using aligned k n⟩
  apply m.rangePermission_of_subrange _ _ _ _ _ _ _ (buf.write (by decide)) <;>
    simp [arrayDataOffset] <;> omega

/-- The stores of the next element and the new size succeed in every
exclusive buffer with room. -/
theorem Space.append_exists (buf : Space k m b c 1) (room : n < c) (y : k.Element) :
    ∃ out, append k m b n y = some out := by
  obtain ⟨filled, first⟩ := m.store_exists_of_validAccess _ _ _ (k.value y) (buf.slot room)
  obtain ⟨out, last⟩ := filled.store_exists_of_validAccess .int64 b 8
    (.long (UInt64.ofNat (n + 1))) (by
      rw [Memory.State.validAccess_store first]
      exact (buf.valid (by decide)).2)
  exact ⟨out, by unfold append; exact Option.bind_eq_some_iff.mpr ⟨_, first, last⟩⟩

/-- The stores preserve the count, width, capacity, allocation and permissions. -/
theorem Space.after (buf : Space k m b c r) (step : append k m b n x = some out) :
    Space k out b c r := by
  unfold append at step
  obtain ⟨_, data, size⟩ := Option.bind_eq_some_iff.mp step
  have past : 24 ≤ Int.ofNat (arrayDataOffset + k.offset n) := by simp [arrayDataOffset]; omega
  have mid := buf.store data (by omega) (.inr (by omega)) (.inr past) (r' := r)
    (by
      unfold DecRef.CountAt
      rw [Memory.State.load_store_other_same_block data (.inr (by
        change (4 : Int) ≤ _
        omega))]
      exact buf.count) id
  refine mid.store size (by decide) (.inr (by decide)) (.inl (by decide)) ?_ id
  unfold DecRef.CountAt
  rw [Memory.State.load_store_other_same_block size (.inr (by decide))]
  exact mid.count

/-- An in-place push computes append and establishes the storage condition
for the next push. -/
theorem Space.result (buf : Space k m b c 1) (room : xs.length < c)
    (old : k.rep.holds m xs (.pointer b Offset.zero))
    (step : append k m b xs.length x = some out) :
    Space k out b c 1 ∧ k.rep.holds out (xs ++ [x]) (.pointer b Offset.zero) :=
  ⟨buf.after step, holds_append old (by
    have le : k.offset (xs.length + 1) ≤ k.offset c := stride k room
    have := buf.fits
    omega) step⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray
