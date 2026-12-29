/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NaturalOperands

/-!
# Several numerical fields in a constructor

Place any finite list of natural and integer payloads at distinct object
positions. The construction allocates the numbers first, so initialization
of the fresh parent cannot overwrite any represented number. The execution
rule permits sharing of all input data.
-/

@[expose] public section

namespace CertiLean.EmitC.NumberSlots

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement
open NaturalOperands (Slot)

/-- One getter and the numerical value supplied at that slot. -/
structure Field where
  slot : Slot
  kind : NumericField.Kind
  value : kind.type

/-- The live word in the constructor and its numerical representation. -/
def Placed (fs : List Field) (m : Memory.State) (b : Block) : Prop :=
  ∀ f ∈ fs, ∃ v, NumericField.Holds f.kind m b f.slot.field v f.value

/-- A field remains available whenever old blocks are preserved. -/
theorem Placed.preserved {fs : List Field} {m t : Memory.State} {b : Block}
    (h : Placed fs m b) (ext : m.PreservesExistingBlocks t) : Placed fs t b := by
  intro f mem
  obtain ⟨v, live, load, num⟩ := h f mem
  exact ⟨v, ext.validBlock live, ((ext.agrees b live).load _ _).symm.trans load,
    num.preserved Numbers.extent.framed ext⟩

/-- Field readings with the ghost supplied by the caller. The ghost
must also support building arbitrary values to establish coverage. -/
def PlacedWith (g : MpzGhost) (fs : List Field) (m : Memory.State) (b : Block) : Prop :=
  ∀ f ∈ fs, ∃ v, m.validBlock b ∧
    m.load .int64 b (Int.ofNat (8 + 8 * f.slot.field.val)) = some v ∧
    Numbers.Reads f.kind.codec g m v f.value

/-- Allocate numbers of either kind, maintaining every earlier read. -/
private theorem numbers {ghost : MpzGhost} (reader : Numbers.Reader ghost)
    (fs : List Field) (m : Memory.State) :
    ∃ t, m.PreservesExistingBlocks t ∧ ∀ f ∈ fs,
      ∃ v, Numbers.Reads f.kind.codec ghost t v f.value := by
  induction fs generalizing m with
  | nil => exact ⟨m, .refl _, fun _ h => nomatch h⟩
  | cons f fs ih =>
    obtain ⟨t, v, ext, live, read⟩ := f.kind.codec.build (reader.ready m) f.value
    obtain ⟨u, next, all⟩ := ih t
    refine ⟨u, ext.trans next, ?_⟩
    intro g mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨v, Numbers.Reads.preserved ⟨read, live⟩ reader.framed next⟩
    · exact all _ h

private def offset (i : Fin 256) := Int.ofNat (8 + 8 * i.val)

/-- Fill distinct slots of a fresh parent. Track the original memory for
the operands until initialization of the entire parent has finished. -/
private theorem populate {ghost : MpzGhost} {m t : Memory.State} {b : Block}
    (kept : m.PreservesExistingBlocks t) (live : t.validBlock b) (fresh : ¬ m.validBlock b)
    (write : ∀ i, t.validAccess .int64 b (offset i) .writable = true)
    {fs : List Field} (slots : (fs.map (·.slot.field)).Nodup)
    (available : ∀ f ∈ fs, ∃ v, Numbers.Reads f.kind.codec ghost m v f.value) :
    ∃ u, m.PreservesExistingBlocks u ∧ u.validBlock b ∧
      (∀ i, u.validAccess .int64 b (offset i) .writable = true) ∧
      ∀ f ∈ fs, ∃ v, u.load .int64 b (offset f.slot.field) = some v ∧
        Numbers.Reads f.kind.codec ghost m v f.value := by
  induction fs with
  | nil => exact ⟨t, kept, live, write, fun _ h => nomatch h⟩
  | cons f fs ih =>
    obtain ⟨apart, distinct⟩ := List.nodup_cons.mp slots
    obtain ⟨u, ext, valid, can, loads⟩ := ih distinct (fun g h => available g (.tail _ h))
    obtain ⟨v, read⟩ := available f (.head _)
    obtain ⟨s, put⟩ := u.store_exists_of_validAccess _ _ _ v (can f.slot.field)
    refine ⟨s, ext.store fresh put, ?_, ?_, ?_⟩
    · unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_store put]
      exact valid
    · intro i
      rw [Memory.State.validAccess_store put]
      exact can i
    intro g mem
    rcases List.mem_cons.mp mem with rfl | h
    · refine ⟨v, ?_, read⟩
      rw [Memory.State.load_store_same put]
      exact congrArg some (Memory.decode_encode_of_canonical rfl (NumericField.canonicalWith read))
    obtain ⟨w, loaded, number⟩ := loads g h
    have different : f.slot.field.val ≠ g.slot.field.val := by
      intro eq
      apply apart
      change f.slot.field ∈ _
      rw [Fin.ext eq]
      exact List.mem_map_of_mem h
    refine ⟨w, ?_, number⟩
    rw [Memory.State.load_store_other_same_block put (readChunk := .int64)
      (readOffset := offset g.slot.field)]
    · exact loaded
    · change offset f.slot.field + 8 ≤ offset g.slot.field ∨
        offset g.slot.field + 8 ≤ offset f.slot.field
      simp only [offset, Int.ofNat_eq_natCast]
      omega

/-- Supply a parent with every requested field, even when several operands
require MPZ blocks. Calling this twice constructs both source arguments. -/
theorem placeWith {ghost : MpzGhost} (reader : Numbers.Reader ghost) (m : Memory.State)
    {fs : List Field} (slots : (fs.map (·.slot.field)).Nodup) :
    ∃ t b, m.PreservesExistingBlocks t ∧ PlacedWith ghost fs t b := by
  obtain ⟨t, ext, available⟩ := numbers reader fs m
  let pair := t.allocate 0 2056
  have write (i : Fin 256) : pair.1.validAccess .int64 pair.2 (offset i) .writable = true := by
    apply Memory.State.allocate_validAccess
    · exact Int.natCast_nonneg _
    · change offset i + 8 ≤ 2056
      unfold offset
      rw [Int.ofNat_eq_natCast]
      omega
    · change decide (offset i % 8 = 0) = true
      exact decide_eq_true (by unfold offset; rw [Int.ofNat_eq_natCast]; omega)
  have fresh : ¬t.validBlock pair.2 := by simp [pair, Memory.State.validBlock]
  obtain ⟨u, kept, live, _, loads⟩ := populate
    ((Memory.State.PreservesExistingBlocks.refl t).allocate 0 2056)
    (Memory.State.allocate_validBlock_new _ _ _) fresh write slots available
  refine ⟨u, pair.2, ext.trans kept, ?_⟩
  intro f mem
  obtain ⟨v, load, read⟩ := loads f mem
  exact ⟨v, live, load, read.preserved reader.framed kept⟩

/-- Specialization to the extent reader. -/
theorem place (m : Memory.State) {fs : List Field} (slots : (fs.map (·.slot.field)).Nodup) :
    ∃ t b, m.PreservesExistingBlocks t ∧ Placed fs t b := by
  obtain ⟨t, b, ext, reads⟩ := placeWith Numbers.extent m slots
  refine ⟨t, b, ext, ?_⟩
  intro f mem
  obtain ⟨v, live, load, number⟩ := reads f mem
  exact ⟨v, live, load, number⟩

end CertiLean.EmitC.NumberSlots
