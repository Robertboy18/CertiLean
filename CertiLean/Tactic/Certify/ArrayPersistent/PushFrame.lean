/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.ArrayPersistent.PushImage
import CertiLean.Runtime.Contract.OnceModule

/-! # The heap facts carried through the locals of a copying push initializer -/

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- The array and its source slots before the call. Count and validity of the contained
objects are recovered at the call from the current allocation relation. -/
structure Before (a : SourceAddress) (cap : Nat) (vs : List SourceValue)
    (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop where
  counts : CountsReady 0 w s m
  source : s.heap a = some ((CertiLean.Source.Model.arrayObject cap vs).withReferences .uncounted)
  children : ∀ v ∈ vs, s.Persistent v
  target : ∃ xs, ArrayFields m (w.embedding a) vs.length cap ∧ ArraySlots m (w.embedding a) xs ∧
    vs.length = xs.length ∧
    ∀ i (hv : i < vs.length) (hx : i < xs.length), w.ValueRelation vs[i] xs[i]

/-- Count and traversal evidence retained between push and function return. -/
structure After (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop where
  counts : CountsReady 0 w s m
  kinds : ∀ b o, s.heap b = some o → o.header.references ≠ .uncounted →
    Traversable w o m (w.embedding b)

variable {w next : BlockAllocation} {s t : CertiLean.Runtime.State} {m n : Memory.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {a : SourceAddress} {cap : Nat} {vs : List SourceValue}

/-- Extract the array facts needed at function entry. -/
theorem Image.before (image : Image w s m a cap vs) (counts : CountsReady 0 w s m) :
    Before a cap vs w s m := by
  obtain ⟨xs, array, len, slots⟩ := image.target
  exact ⟨counts, image.source, image.children, xs, len.symm ▸ array.fields, array.slots, len, slots⟩

/-- Restore validity and word evidence from the current allocation relation. -/
theorem Before.image (h : Before a cap vs w s m)
    (relation : AllocationStateRelation ids reserved w s m) : Image w s m a cap vs := by
  obtain ⟨xs, fields, cells, len, slots⟩ := h.target
  obtain ⟨rc, load, encoded⟩ := (h.counts _ _ h.source).1
  change rc = 0 at encoded
  subst rc
  refine ⟨h.source, h.children, xs, ⟨relation.heapBlockValid h.source, load, len ▸ fields,
    cells, ?_⟩, len, slots⟩
  intro x mem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have hv : i < vs.length := by omega
  obtain ⟨_, _, _, _, _, objects⟩ := relation.sourceWellFormed.validObjects _ _ h.source
  exact wordOfPersistent relation h.counts (h.children _ (List.getElem_mem hv))
    (objects _ (List.getElem_mem hv)) (slots i hv hi)

/-- Common transport across function entry, once reads and local stores. -/
theorem Before.transport (h : Before a cap vs w s m) (heap : t.heap = s.heap)
    (ext : w.Extends next)
    (fixed : ∀ b o, s.heap b = some o → next.embedding b = w.embedding b)
    (agree : ∀ b o, s.heap b = some o → m.AgreesAt n (w.embedding b)) :
    Before a cap vs next t n := by
  obtain ⟨xs, ⟨⟨carrier, header⟩, size, capacity, le, fits⟩, cells, len, slots⟩ := h.target
  refine ⟨?_, heap.symm ▸ h.source, ?_, xs, ?_, ?_, len,
    fun i hv hx => (slots i hv hx).transport ext⟩
  · intro b o found
    rw [heap] at found
    obtain ⟨⟨rc, load, encoded⟩, room, write⟩ := h.counts _ _ found
    rw [fixed _ _ found]
    exact ⟨⟨rc, by unfold DecRef.CountAt; rw [← (agree _ _ found).load]; exact load, encoded⟩,
      room, fun counted => by rw [← (agree _ _ found).validAccess]; exact write counted⟩
  · intro v member b eq
    rw [heap]
    exact h.children v member b eq
  · rw [fixed _ _ h.source]
    have kept := agree _ _ h.source
    exact ⟨⟨carrier, by rw [← kept.load]; exact header⟩, by rw [← kept.load]; exact size,
      by rw [← kept.load]; exact capacity, le, fits⟩
  · intro i hi
    rw [fixed _ _ h.source, ← (agree _ _ h.source).load]
    exact cells i hi

/-- Transport the input image when a call extends the allocation world. -/
theorem Before.preserve (h : Before a cap vs w s m)
    (rel : AllocationStateRelation ids reserved w s m) (ext : w.Extends next)
    (frame : m.PreservesExistingBlocks n) (heap : t.heap = s.heap) : Before a cap vs next t n :=
  h.transport heap ext (fun _ _ found => ext.toBlock_eq (rel.heapAddressBelow found))
    (fun _ _ found => frame.agrees _ (rel.heapBlockValid found))

/-- Stores and frees outside the heap preserve the returned traversal evidence. -/
theorem After.transport (h : After w s m) (heap : t.heap = s.heap)
    (agree : ∀ b o, s.heap b = some o → m.AgreesAt n (w.embedding b)) :
    After w t n := by
  constructor
  · intro b o found
    rw [heap] at found
    obtain ⟨⟨rc, load, encoded⟩, room, write⟩ := h.counts _ _ found
    exact ⟨⟨rc, by unfold DecRef.CountAt; rw [← (agree _ _ found).load]; exact load, encoded⟩,
      room, fun counted => by rw [← (agree _ _ found).validAccess]; exact write counted⟩
  · intro b o found nz
    rw [heap] at found
    exact (h.kinds _ _ found nz).ofAgreesAt (agree _ _ found)

variable {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}

/-- The local assignment writes to a block disjoint from the source heap. -/
theorem localAgrees
    (rel : GeneratedFunctionStateRelation ids composites locals w (s.write fvarId value) n)
    (whereLocal : locals identifier = some (block, localType))
    (assign : Memory.assignLocation assignedComposites assignedType m block offset bitfield
      assigned = some n) :
    ∀ b o, s.heap b = some o → m.AgreesAt n (w.embedding b) := by
  intro b o found
  exact Memory.assignLocation_agreesAt_of_ne (fun eq =>
    rel.runtime.heapBlock_not_reserved (address := b) (object := o) found
      (by rw [eq]; exact rel.localBlock whereLocal)) assign

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
