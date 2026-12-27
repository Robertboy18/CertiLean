/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.IntOfNat
public import CertiLean.Tactic.Certify.Byte.WriteTie

/-!
# Moving a byte buffer in the allocation relation

The runtime allocates before releasing the old reference. The source records
the drop first. Dropping a leaf preserves the allocation frontier, so both
orders give the same address for the new buffer.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Model.ByteWriteOp (buffer)
open CertiLean.Runtime (HeapObject Address ReferenceDecrement)
open CertiLean.Source.Claim (byteArrayRep)
open Contract.ByteWrite (Buffer Dropped Fresh Frame)
open ByteArrayCall (ByteArrayHeld byteArrayHeld_agrees)

/-- A buffer with a single reference and space for its payload satisfies the logical
heap invariant. -/
theorem valid_buffer {c : Nat} {zs : List UInt8} (room : zs.length ≤ c) :
    (buffer c zs).Valid RuntimeLimits.lean64 :=
  ⟨Nat.zero_lt_succ _, rfl, .inl rfl, by decide, room, (Nat.one_mul _).symm⟩

/-- The allocation relation and both byte array invariants after a move. Only the
old buffer and the newly allocated one require a separate representation proof. -/
theorem moved {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {ghost : MpzGhost} {entry alloc : BlockAllocation}
    {s kept : CertiLean.Runtime.State} {m copied ready out : Memory.State}
    {dst : Address} {o : HeapObject} {c cap : Nat} {ys zs : List UInt8} {r : Int32}
    (rel : AllocationStateRelation ids reserved alloc s m) (tie : Tied ghost entry alloc s m)
    (res : ∀ block, reserved block → m.validBlock block)
    (found : s.heap dst = some o) (old : o.payload = .scalarArray 1 ys.length c ys)
    (enc : o.header.references.Encodes r)
    (drop : ReferenceDecrement (.heap dst) 1 true false none s kept)
    (made : Fresh m copied cap ys) (released : Dropped copied ready (alloc.embedding dst) c r ys)
    (written : Frame ready out m.nextBlock) (room : zs.length ≤ cap)
    (result : byteArrayRep.holds out zs (.pointer m.nextBlock Offset.zero))
    (buf : Buffer out m.nextBlock cap 1)
    (valid : CertiLean.Runtime.State.WellFormed RuntimeLimits.lean64
      (kept.allocate (buffer cap zs)).1) :
    ∃ later : BlockAllocation, alloc.Extends later ∧ m.PreservesReservedBlocks reserved out ∧
      AllocationStateRelation ids reserved later (kept.allocate (buffer cap zs)).1 out ∧
      Tied ghost entry later (kept.allocate (buffer cap zs)).1 out ∧
      later.ValueRelation (.heap kept.next) (.pointer m.nextBlock Offset.zero) := by
  have fresh : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have notReserved := fun h => fresh (res _ h)
  have frontier := written.frontier.trans released.frontier
  obtain ⟨later, ext, _, map, world, value⟩ :=
    rel.allocateFresh made.old (Nat.le_refl _) (by
      rw [made.frontier, FrontendHelpers.positiveSucc_toNat]
      exact Nat.lt_succ_self _) notReserved (buffer cap zs) (valid_buffer room)
        (fun _ _ _ eq => by cases eq)
  have mapped : later.embedding kept.next = m.nextBlock := by
    rw [drop.preserves_next, rel.sourceNext_eq, map]
  have elsewhere (a : Address) (live : s.heap a ≠ none) (apart : a ≠ dst) :
      copied.AgreesAt out (later.embedding a) := by
    obtain ⟨obj, lookup⟩ := Option.ne_none_iff_exists'.mp live
    rw [ext.toBlock_eq (rel.heapAddressBelow lookup)]
    exact (released.agrees _ (fun h => apart (alloc.embedding.injective_below
      (rel.heapAddressBelow lookup) (rel.heapAddressBelow found) h))).trans
      (written.agrees _ fun h => fresh (h ▸ rel.heapBlockValid lookup))
  have leaf : o.payload.synchronousChildren? = some [] := by rw [old]; rfl
  have held (a : Address) (obj : HeapObject)
      (live : (kept.allocate (buffer cap zs)).1.heap a = some obj) :
      ByteArrayHeld obj.payload out (.pointer (later.embedding a) Offset.zero) ∧
      Layout obj out (later.embedding a) := by
    by_cases new : a = kept.next
    · subst a
      rw [CertiLean.Runtime.State.allocate_lookup] at live
      cases live
      rw [mapped]
      refine ⟨?_, ?_⟩
      · intro _ _ _ same
        cases same
        exact result
      · intro _ _ _ _ same
        cases same
        exact ⟨1, ⟨Nat.zero_lt_succ _, rfl⟩, buf⟩
    rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ new] at live
    by_cases here : a = dst
    · subst a
      obtain ⟨_, word, step, now, rfl⟩ := drop.leaf_survives found leaf enc live
      rw [ext.toBlock_eq (rel.heapAddressBelow found)]
      obtain ⟨layout, bytes⟩ := released.survives word step
      have agree := written.agrees _ (fun h => fresh (h ▸ rel.heapBlockValid found))
      refine ⟨?_, ?_⟩
      · intro _ _ _ payload
        cases old.symm.trans payload
        exact Source.Model.ScalarKind.holds_agrees (k := .byte) bytes agree
      · intro _ _ _ _ payload
        cases old.symm.trans payload
        exact ⟨_, now, layout.agrees agree⟩
    rw [drop.leaf_other found leaf here] at live
    have same := elsewhere a (by rw [live]; simp) here
    rw [ext.toBlock_eq (rel.heapAddressBelow live)] at same ⊢
    have agrees := (made.old.agrees _ (rel.heapBlockValid live)).trans same
    exact ⟨byteArrayHeld_agrees (tie.1 a obj live) agrees, (tie.2 live).agrees agrees⟩
  refine ⟨later, ext, ?_, ?_, ⟨fun a obj h => (held a obj h).1, fun _ _ h => (held _ _ h).2⟩, ?_⟩
  · refine ⟨by rw [frontier]; exact made.old.frontierMonotone, ?_⟩
    intro b hb
    exact ((made.old.agrees b (res b hb)).trans (released.agrees b
      (fun same => rel.heapBlock_not_reserved found (same ▸ hb)))).trans
      (written.agrees b (fun same => notReserved (same ▸ hb)))
  · refine ⟨?_, frontier.trans world.targetNext_eq, valid, world.avoidsReserved, ?_⟩
    · change kept.next + 1 = _
      rw [drop.preserves_next]
      exact world.sourceNext_eq
    · intro a obj fields words bytes live ctor
      by_cases new : a = kept.next
      · subst a
        rw [CertiLean.Runtime.State.allocate_lookup] at live
        cases live
        cases ctor
      rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ new] at live
      by_cases here : a = dst
      · subst a
        obtain ⟨_, _, _, _, rfl⟩ := drop.leaf_survives found leaf enc live
        cases old.symm.trans ctor
      rw [drop.leaf_other found leaf here] at live
      rw [drop.preserves_next] at new
      exact (world.constructors a obj _ _ _ (by
        rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ new]; exact live)
        ctor).ofAgreesAt frontier (elsewhere a (by rw [live]; simp) here)
  · rw [drop.preserves_next]
    exact value

end CertiLean.Tactic.Certify.ByteWrite
