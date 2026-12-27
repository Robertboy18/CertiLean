/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Run
public import CertiLean.Runtime.RefCount.Sticky
public import CertiLean.Tactic.Certify.Byte.WriteMove

/-!
# Reference counts across byte buffer writes
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Runtime (HeapObject RefCount)

/-- Every live block except the unmarked byte buffers has its original object and memory. -/
def AfterCopy (alloc : BlockAllocation) (s final : CertiLean.Runtime.State)
    (m out : Memory.State) : Prop :=
  ∀ a o, final.heap a = some o →
    (o.header.other = 1 ∧ ∃ n c xs, o.payload = .scalarArray 1 n c xs) ∨
    (s.heap a = some o ∧ m.AgreesAt out (alloc.embedding a))

/-- Only a persistent reference can have a zero count word. -/
theorem encoded_ne_zero {rc : Int32} {r : RefCount} (enc : r.Encodes rc)
    (counted : r ≠ .uncounted) : rc ≠ 0 := by
  rintro rfl
  cases r with
  | uncounted => contradiction
  | singleThreaded n =>
    obtain ⟨pos, eq⟩ := enc
    change (0 : Int) = n at eq
    omega
  | multiThreaded n =>
    obtain ⟨pos, _, eq⟩ := enc
    change (0 : Int) = -↑n at eq
    omega
  | stuck => exact absurd enc (by unfold RefCount.Encodes; decide)

/-- A moved, copied or reused buffer supplies its own count. Counts and write permissions
of all other objects follow from the frame. This includes copies with an aliased source. -/
theorem AfterCopy.counts {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {ghost : MpzGhost} {base alloc later : BlockAllocation}
    {s final : CertiLean.Runtime.State} {m out : Memory.State}
    (frame : AfterCopy alloc s final m out)
    (rel : AllocationStateRelation ids reserved alloc s m) (ext : alloc.Extends later)
    (counts : CountsReady 0 alloc s m) (tie : Tied ghost base later final out) :
    CountsReady 0 later final out := by
  intro a o found
  rcases frame a o found with ⟨mark, _, _, _, payload⟩ | ⟨old, same⟩
  · obtain ⟨rc, enc, buf⟩ := tie.2 found mark payload
    exact ⟨⟨_, buf.count, enc⟩, enc.incrementFits_zero,
      fun counted => (buf.valid (encoded_ne_zero enc counted)).1⟩
  · obtain ⟨⟨rc, count, enc⟩, fits, write⟩ := counts a o old
    rw [ext.toBlock_eq (rel.heapAddressBelow old)]
    refine ⟨⟨_, ?_, enc⟩, fits, ?_⟩
    · unfold DecRef.CountAt at count ⊢
      rwa [← same.load]
    · rw [← same.validAccess]
      exact write

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {alloc : BlockAllocation} {s : CertiLean.Runtime.State} {m out : Memory.State}
  {dst : CertiLean.Runtime.Address} {o : HeapObject} {c : Nat} {ys zs : List UInt8}

open CertiLean.Runtime (HeapObject Address State ReferenceDecrement)
open CertiLean.Source.Model.ByteWriteOp (buffer)

/-- A write replaces a destination in place, or decrements a leaf and allocates a new buffer. -/
inductive Changed (s : State) (dst : Address) (o : HeapObject) : State → Prop
  | reuse (c : Nat) (zs : List UInt8) :
      Changed s dst o (s.replaceObject dst { o with payload := .scalarArray 1 zs.length c zs })
  | move {kept : State} (cap : Nat) (zs : List UInt8)
      (bytes : ∃ n c xs, o.payload = .scalarArray 1 n c xs)
      (drop : ReferenceDecrement (.heap dst) 1 true false none s kept) :
      Changed s dst o (kept.allocate (buffer cap zs)).1

/-- A precise frame for invariants that also track non-byte objects. -/
def EditFrame (a : BlockAllocation) (s final : State) (m out : Memory.State) : Prop :=
  ∃ dst o, s.heap dst = some o ∧ o.header.other = 1 ∧
    Changed s dst o final ∧
    (∀ addr obj, s.heap addr = some obj → addr ≠ dst → m.AgreesAt out (a.embedding addr))

/-- An edit satisfies the coarser frame used to carry counts. -/
theorem EditFrame.afterCopy {final : State} (frame : EditFrame alloc s final m out) :
    AfterCopy alloc s final m out := by
  obtain ⟨dst, o, found, mark, changed, same⟩ := frame
  intro addr obj live
  suffices (obj.header.other = 1 ∧ ∃ n c xs, obj.payload = .scalarArray 1 n c xs) ∨
      s.heap addr = some obj ∧ addr ≠ dst from
    this.imp_right fun h => ⟨h.1, same _ _ h.1 h.2⟩
  cases changed with
  | reuse =>
    change (s.heap.insert dst _) addr = some obj at live
    by_cases eq : addr = dst
    · subst addr
      rw [CertiLean.Runtime.Heap.insert_self] at live
      cases live
      exact .inl ⟨mark, _, _, _, rfl⟩
    rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ eq] at live
    exact .inr ⟨live, eq⟩
  | @move kept cap zs bytes drop =>
    obtain ⟨_, _, _, payload⟩ := bytes
    by_cases new : addr = kept.next
    · subst addr
      rw [State.allocate_lookup] at live
      cases live
      exact .inl ⟨rfl, _, _, _, rfl⟩
    rw [State.allocate_preserves_lookup _ _ _ new] at live
    have leaf : o.payload.synchronousChildren? = some [] := by rw [payload]; rfl
    by_cases eq : addr = dst
    · subst addr
      rw [drop.leaf_state found leaf] at live
      split at live
      · simp [State.eraseObject] at live
      · simp only [State.replaceObject, CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at live
        subst obj
        exact .inl ⟨mark, _, _, _, payload⟩
    rw [drop.leaf_other found leaf eq] at live
    exact .inr ⟨live, eq⟩

open Contract.ByteWrite (Frame Dropped Fresh)

/-- An in-place edit changes only its unmarked destination. -/
theorem EditFrame.reuse (rel : AllocationStateRelation ids reserved alloc s m)
    (found : s.heap dst = some o) (mark : o.header.other = 1)
    (frame : Frame m out (alloc.embedding dst)) :
    EditFrame alloc s (s.replaceObject dst
      { o with payload := .scalarArray 1 zs.length c zs }) m out :=
  ⟨dst, o, found, mark, .reuse c zs, fun _ _ live apart => frame.agrees _ fun same =>
    apart (alloc.embedding.injective_below (rel.heapAddressBelow live)
      (rel.heapAddressBelow found) same)⟩

/-- The old buffer may survive the decrement, including when the borrowed source aliases it.
The copy and the original are then the only buffers that need new count evidence. -/
theorem EditFrame.move {kept : CertiLean.Runtime.State} {copied ready : Memory.State}
    {cap : Nat} {rc : Int32} (rel : AllocationStateRelation ids reserved alloc s m)
    (found : s.heap dst = some o) (mark : o.header.other = 1)
    (old : o.payload = .scalarArray 1 ys.length c ys)
    (drop : CertiLean.Runtime.ReferenceDecrement (.heap dst) 1 true false none s kept)
    (made : Fresh m copied cap ys) (released : Dropped copied ready (alloc.embedding dst) c rc ys)
    (written : Frame ready out m.nextBlock) :
    EditFrame alloc s (kept.allocate (buffer cap zs)).1 m out := by
  refine ⟨dst, o, found, mark, .move cap zs ⟨_, _, _, old⟩ drop, ?_⟩
  intro a obj live here
  have valid := rel.heapBlockValid live
  have fresh : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  exact ((made.old.agrees _ valid).trans (released.agrees _ fun same =>
    here (alloc.embedding.injective_below (rel.heapAddressBelow live)
      (rel.heapAddressBelow found) same))).trans (written.agrees _ fun same =>
        fresh (same ▸ valid))

/-- Forget the destination after a write in place. -/
theorem AfterCopy.reuse (rel : AllocationStateRelation ids reserved alloc s m)
    (found : s.heap dst = some o) (mark : o.header.other = 1)
    (frame : Frame m out (alloc.embedding dst)) :
    AfterCopy alloc s (s.replaceObject dst
      { o with payload := .scalarArray 1 zs.length c zs }) m out :=
  (EditFrame.reuse rel found mark frame).afterCopy

/-- Forget the destination after allocating a copy. -/
theorem AfterCopy.move {kept : CertiLean.Runtime.State} {copied ready : Memory.State}
    {cap : Nat} {rc : Int32} (rel : AllocationStateRelation ids reserved alloc s m)
    (found : s.heap dst = some o) (mark : o.header.other = 1)
    (old : o.payload = .scalarArray 1 ys.length c ys) (enc : o.header.references.Encodes rc)
    (drop : CertiLean.Runtime.ReferenceDecrement (.heap dst) 1 true false none s kept)
    (made : Fresh m copied cap ys) (released : Dropped copied ready (alloc.embedding dst) c rc ys)
    (written : Frame ready out m.nextBlock) :
    AfterCopy alloc s (kept.allocate (buffer cap zs)).1 m out :=
  have _ := enc
  (EditFrame.move rel found mark old drop made released written).afterCopy

end CertiLean.Tactic.Certify.ByteWrite
