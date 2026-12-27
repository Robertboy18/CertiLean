/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.OnceModule
public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushImage

/-! # The heap facts carried through the locals of a copying push initializer -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- The source heap, block allocation and memory at the entry of the initializer. -/
structure Entry where
  state : CertiLean.Runtime.State
  allocation : BlockAllocation
  memory : Memory.State

/-- Every object of the heap at entry keeps its address, its block and the memory of that
block. -/
def Entry.Kept (e : Entry) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∀ b o, e.state.heap b = some o → s.heap b = some o ∧
    w.embedding b = e.allocation.embedding b ∧ e.memory.AgreesAt m (e.allocation.embedding b)

/-- The array and its source slots before the call. Count and validity of the contained
objects are recovered at the call from the current allocation relation. -/
structure Before (e : Entry) (a : SourceAddress) (cap : Nat) (vs : List SourceValue)
    (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop where
  counts : CountsReady 0 w s m
  source : s.heap a = some ((CertiLean.Source.Model.arrayObject cap vs).withReferences .uncounted)
  children : ∀ v ∈ vs, s.Persistent v
  kept : e.Kept w s m
  target : ∃ xs, ArrayFields m (w.embedding a) vs.length cap ∧ ArraySlots m (w.embedding a) xs ∧
    vs.length = xs.length ∧
    ∀ i (hv : i < vs.length) (hx : i < xs.length), w.ValueRelation vs[i] xs[i]

/-- Count and traversal evidence retained between push and function return. -/
structure After (e : Entry) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop where
  counts : CountsReady 0 w s m
  kinds : ∀ b o, s.heap b = some o → o.header.references ≠ .uncounted →
    Traversable w o m (w.embedding b)
  kept : e.Kept w s m

variable {w next : BlockAllocation} {s t : CertiLean.Runtime.State} {m n : Memory.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {e : Entry}
  {a : SourceAddress} {cap : Nat} {vs : List SourceValue}

/-- At entry every object is kept. -/
theorem Entry.Kept.start (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) :
    Entry.Kept ⟨s, w, m⟩ w s m :=
  fun _ _ found => ⟨found, rfl, Memory.State.AgreesAt.refl _ _⟩

/-- A step that keeps the current objects, their blocks and the memory of those blocks keeps
the objects at entry. -/
theorem Entry.Kept.transport (h : e.Kept w s m)
    (lookup : ∀ b o, s.heap b = some o → t.heap b = some o)
    (fixed : ∀ b o, s.heap b = some o → next.embedding b = w.embedding b)
    (agree : ∀ b o, s.heap b = some o → m.AgreesAt n (w.embedding b)) : e.Kept next t n := by
  intro b o found
  obtain ⟨present, embedded, agrees⟩ := h b o found
  refine ⟨lookup _ _ present, (fixed _ _ present).trans embedded, agrees.trans ?_⟩
  rw [← embedded]
  exact agree _ _ present

/-- The copying push allocates a fresh object and keeps every existing block. -/
theorem Entry.Kept.push {v : SourceValue} (h : e.Kept w s m)
    (relation : AllocationStateRelation ids reserved w s m) (ext : w.Extends next)
    (frame : m.PreservesExistingBlocks n) : e.Kept next (pushed s cap vs v) n :=
  h.transport (fun b o found => by
      rw [pushed, CertiLean.Runtime.State.allocate_preserves_lookup _ _ _
        (Nat.ne_of_lt (relation.sourceWellFormed.heapBelowNext b o found))]
      exact found)
    (fun _ _ found => ext.toBlock_eq (relation.heapAddressBelow found))
    (fun _ _ found => frame.agrees _ (relation.heapBlockValid found))

/-- Extract the array facts needed at function entry. -/
theorem Image.before (image : Image w s m a cap vs) (counts : CountsReady 0 w s m) :
    Before ⟨s, w, m⟩ a cap vs w s m := by
  obtain ⟨xs, array, len, slots⟩ := image.target
  exact ⟨counts, image.source, image.children, Entry.Kept.start w s m, xs, len.symm ▸ array.fields,
    array.slots, len, slots⟩

/-- Restore validity and word evidence from the current allocation relation. -/
theorem Before.image (h : Before e a cap vs w s m)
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
theorem Before.transport (h : Before e a cap vs w s m) (heap : t.heap = s.heap)
    (ext : w.Extends next)
    (fixed : ∀ b o, s.heap b = some o → next.embedding b = w.embedding b)
    (agree : ∀ b o, s.heap b = some o → m.AgreesAt n (w.embedding b)) :
    Before e a cap vs next t n := by
  obtain ⟨xs, ⟨⟨carrier, header⟩, size, capacity, le, fits⟩, cells, len, slots⟩ := h.target
  refine ⟨?_, heap.symm ▸ h.source, ?_,
    h.kept.transport (fun _ _ found => by rw [heap]; exact found) fixed agree, xs, ?_, ?_, len,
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
theorem Before.preserve (h : Before e a cap vs w s m)
    (rel : AllocationStateRelation ids reserved w s m) (ext : w.Extends next)
    (frame : m.PreservesExistingBlocks n) (heap : t.heap = s.heap) : Before e a cap vs next t n :=
  h.transport heap ext (fun _ _ found => ext.toBlock_eq (rel.heapAddressBelow found))
    (fun _ _ found => frame.agrees _ (rel.heapBlockValid found))

/-- Stores and frees outside the heap preserve the returned traversal evidence. -/
theorem After.transport (h : After e w s m) (heap : t.heap = s.heap)
    (agree : ∀ b o, s.heap b = some o → m.AgreesAt n (w.embedding b)) :
    After e w t n := by
  refine ⟨?_, ?_,
    h.kept.transport (fun _ _ found => by rw [heap]; exact found) (fun _ _ _ => rfl) agree⟩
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
