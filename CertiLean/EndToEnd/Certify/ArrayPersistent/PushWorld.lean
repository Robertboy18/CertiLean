/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.IntOfNat
public import CertiLean.EndToEnd.Certify.ArrayPersistent.Cold
public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushMemory

/-! # Extending the allocation relation by a persistent copying push -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open Contract

/-- An array read through either a static pointer or a published slot. Its elements must
be persistent, but the array's count, header and slots may all be read-only. -/
structure Image (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State)
    (a : SourceAddress) (cap : Nat) (vs : List SourceValue) : Prop where
  source : s.heap a = some ((CertiLean.Source.Model.arrayObject cap vs).withReferences .uncounted)
  children : ∀ v ∈ vs, s.Persistent v
  target : ∃ xs, Readable m (w.embedding a) cap xs ∧ vs.length = xs.length ∧
    ∀ i (hv : i < vs.length) (hx : i < xs.length), w.ValueRelation vs[i] xs[i]

/-- The fresh array carries the appended sequence and the capacity of the copy. -/
def result (cap : Nat) (vs : List SourceValue) (v : SourceValue) :=
  CertiLean.Source.Model.arrayObject (pushCapacity vs.length cap) (vs ++ [v])

/-- The source state after allocating the copied array. -/
def pushed (s : CertiLean.Runtime.State) (cap : Nat) (vs : List SourceValue) (v : SourceValue) :=
  (s.allocate (result cap vs v)).1

variable {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {a : SourceAddress} {cap : Nat} {vs : List SourceValue} {v : SourceValue} {x : Value}

/-- The single new object is the only positive count. The resulting state is ready for the
walk, including its occupied slots, while the old blocks still represent the prior roots. -/
theorem Image.push (image : Image w s m a cap vs)
    (relation : AllocationStateRelation ids reserved w s m)
    (counts : CountsReady 0 w s m)
    (valid : ∀ b, reserved b → m.validBlock b)
    (persistent : ∀ a o, s.heap a = some o → o.header.references = .uncounted)
    (object : CertiLean.Runtime.Value.IsObject v) (related : w.ValueRelation v x)
    (fits : arrayDataOffset + 8 * pushCapacity vs.length cap < UInt64.size) :
    ∃ n next, ArrayPushCopy [.pointer (w.embedding a) Offset.zero, x] m
        (.pointer m.nextBlock Offset.zero) n ∧
      w.Extends next ∧ m.PreservesExistingBlocks n ∧
      next.embedding s.next = m.nextBlock ∧
      MarkState ids reserved next 0 (pushed s cap vs v) n ∧
      next.ValueRelation (.heap s.next) (.pointer m.nextBlock Offset.zero) := by
  obtain ⟨xs, array, length, slots⟩ := image.target
  have canonical : Canonical x := by
    cases related.representation <;>
      first | trivial | simp [CertiLean.Runtime.Value.IsObject] at object
  obtain ⟨n, call, frame, fresh, writable, block⟩ := array.push canonical (length ▸ fits)
  have notReserved : ¬ reserved m.nextBlock := fun h => Nat.lt_irrefl _ (valid _ h)
  have old := relation.sourceWellFormed.validObjects _ _ image.source
  obtain ⟨_, _, _, room, _, objects⟩ := old
  have good : (result cap vs v).Valid CertiLean.RuntimeLimits.lean64 := by
    apply CertiLean.Source.Model.ArrayOp.arrayObject_valid
    · change vs.length ≤ cap at room
      rw [List.length_append]
      exact lt_pushCapacity room
    · intro y mem
      rcases List.mem_append.mp mem with earlier | last
      · exact objects y earlier
      · obtain rfl := List.mem_singleton.mp last
        exact object
  obtain ⟨next, ext, _, map, rel, pointer⟩ := relation.allocateFresh frame (Nat.le_refl _)
    fresh notReserved (result cap vs v) good (fun _ _ _ eq => by cases eq)
  have one : (1 : Int32).toUInt32 = Word32.one := by decide
  refine ⟨n, next, call, ext, frame, by rw [relation.sourceNext_eq, map],
    ⟨rel, counts.allocateAt relation ext frame ⟨1, ?_, ?_⟩
      (show 1 + 0 < 2 ^ 31 by decide) (by rw [map]; exact writable), ?_⟩, pointer⟩
  · unfold DecRef.CountAt
    rw [map, one]
    exact block.2.2.2.2 rfl
  · exact show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from
      ⟨by decide, by decide⟩
  intro address o found nz
  unfold pushed at found
  by_cases new : address = s.next
  · subst address
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    refine .inr (.inl ⟨_, _, _, xs ++ [x], rfl, ?_, ?_⟩)
    · rw [relation.sourceNext_eq, map, List.length_append, length]
      exact block
    · intro i hv hx
      by_cases prior : i < vs.length
      · rw [List.getElem_append_left prior, List.getElem_append_left (by omega)]
        exact (slots i prior (by omega)).transport ext
      · have atEnd : i = vs.length := by simp at hv; omega
        rw [List.getElem_concat_length atEnd, List.getElem_concat_length (atEnd.trans length)]
        exact related.transport ext
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ new] at found
    exact (nz (persistent _ _ found)).elim

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
