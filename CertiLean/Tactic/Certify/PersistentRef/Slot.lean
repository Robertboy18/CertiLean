/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.PersistentRef
public import CertiLean.Tactic.Certify.Calls.Ref

/-!
# The writable value slot of an uncounted receiver

The release invariant gives no representation for the contents of a persistent
cell. Keep that one slot explicitly, with the right to write its value but no
right to write the reference count.
-/

@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

/-- A full logical cell, its concrete header and contents, and permission to update the slot. -/
def Slot (a : SourceAddress) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∃ o old, Cell s a o old ∧ ContainerBlock w (.ref (some old)) m (w.embedding a) ∧
    m.validAccess .int64 (w.embedding a) 8 .writable = true

variable {a : SourceAddress} {v : SourceValue} {o : CertiLean.Runtime.HeapObject}
  {w w' : BlockAllocation} {s t : CertiLean.Runtime.State} {m out : Memory.State}

/-- Read the representation at the unique value found by a source lookup. -/
theorem Slot.atCell (slot : Slot a w s m) (cell : Cell s a o v) :
    ContainerBlock w (.ref (some v)) m (w.embedding a) ∧
      m.validAccess .int64 (w.embedding a) 8 .writable = true := by
  obtain ⟨_, _, other, h⟩ := slot
  cases Option.some.inj ((cell?_iff.mpr cell).symm.trans (cell?_iff.mpr other))
  exact h

/-- A persistent source header has the zero count that selects the shared C branch. -/
theorem count_zero (counts : CountsReady 0 w s m) (cell : Cell s a o v) :
    DecRef.CountAt m (w.embedding a) .zero 0 := by
  obtain ⟨⟨rc, count, encodes⟩, -, -⟩ := counts _ _ cell.found
  rw [cell.persistent] at encodes
  change rc = 0 at encodes
  exact encodes ▸ count

/-- The slot survives a heap extension preserving its source object and concrete block. -/
theorem Slot.agrees (slot : Slot a w s m) (extension : w.Extends w')
    (same : w'.embedding a = w.embedding a) (source : t.heap a = s.heap a)
    (kept : m.AgreesAt out (w.embedding a)) : Slot a w' t out := by
  obtain ⟨x, old, cell, held, access⟩ := slot
  refine ⟨x, old, { cell with found := source.trans cell.found }, ?_⟩
  rw [same]
  exact ⟨ContainerBlock.of_load extension
      (fun _ header => (SpecialHeader.iff_of_agreesAt kept).mpr header)
      (fun _ => (kept.load _ _).symm) held,
    (kept.validAccess _ _ _).symm.trans access⟩

/-- Storing a count during publication or retention preserves the slot and its permission. -/
theorem store_count {p : Block} {word : Value}
    (held : ContainerBlock w (.ref (some v)) m p)
    (access : m.validAccess .int64 p 8 .writable = true)
    (stored : m.store .int32 p 0 word = some out) :
    ContainerBlock w (.ref (some v)) out p ∧ out.validAccess .int64 p 8 .writable = true := by
  refine ⟨ContainerBlock.of_load (.refl _)
    (fun _ header => (SpecialHeader.iff_of_storeCount stored).mpr header)
    (fun i => Memory.State.load_store_other_same_block stored
      (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))) held, ?_⟩
  exact (Memory.State.validAccess_store stored _ _ _ _).trans access

end CertiLean.Tactic.Certify.PersistentRef
