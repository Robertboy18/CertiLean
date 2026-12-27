/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayGrow
public import CertiLean.Contract.ObjectTie
public import CertiLean.Runtime.RefCount.Leaf
public import CertiLean.Tactic.Certify.Byte.ArrayCall

/-!
# The memory invariant for byte array writes

The read invariant describes the initialized prefix of every byte array.
For unmarked buffers the count and capacity also agree, and a nonpersistent
buffer has the permissions required for modification and release.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ByteWrite

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (byteArrayRep)
open Contract.ByteWrite (Buffer Frame)
open CertiLean.Runtime (HeapObject)
open ByteArrayCall (PayloadTie ByteArrayHeld byteArrayHeld_agrees byteArrayTie_keeps)

/-- The allocation metadata of each unmarked byte buffer, including persistent arrays. -/
def Layout (o : HeapObject) (m : Memory.State) (b : Block) : Prop :=
  ∀ ⦃n c bytes⦄, o.header.other = 1 → o.payload = .scalarArray 1 n c bytes →
    ∃ rc, o.header.references.Encodes rc ∧ Buffer m b c rc

/-- A change confined to other blocks preserves the allocation metadata. -/
theorem Layout.agrees {o : HeapObject} {m out : Memory.State} {b : Block}
    (layout : Layout o m b) (same : m.AgreesAt out b) : Layout o out b := by
  intro n c bytes unmarked payload
  obtain ⟨rc, enc, buf⟩ := layout unmarked payload
  exact ⟨rc, enc, buf.agrees same⟩

/-- The writes read no big integers. Their invariant is independent of the ghost. -/
def Tied (_ : MpzGhost) (_ : BlockAllocation) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  PayloadTie ByteArrayHeld allocation state m ∧ ObjectTie Layout allocation state m

/-- Both parts of the invariant obey the call frame laws. -/
theorem keeps (ids : ProjectionHeaderClight.Identifiers) (ghost : MpzGhost)
    (entry : BlockAllocation) : TieKeeps ids (Tied ghost entry) :=
  (byteArrayTie_keeps ids).and (ObjectTie.keeps ids (fun _ _ _ _ held same => Layout.agrees held same) (by
    intro info fields m b _ _ _ _ payload
    cases payload))

/-- A write replacing only the initialized bytes of its destination preserves the world,
the reserved blocks, and the invariant needed for the next call. -/
theorem replace {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {ghost : MpzGhost} {entry alloc : BlockAllocation}
    {s : CertiLean.Runtime.State} {m out : Memory.State} {dst : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {c : Nat} {ys zs : List UInt8}
    (rel : AllocationStateRelation ids reserved alloc s m) (tie : Tied ghost entry alloc s m)
    (found : s.heap dst = some o) (old : o.payload = .scalarArray 1 ys.length c ys)
    (valid : CertiLean.Runtime.State.WellFormed RuntimeLimits.lean64
      (s.replaceObject dst { o with payload := .scalarArray 1 zs.length c zs }))
    (held : byteArrayRep.holds out zs (.pointer (alloc.embedding dst) Offset.zero))
    (frame : Frame m out (alloc.embedding dst)) :
    let final := s.replaceObject dst { o with payload := .scalarArray 1 zs.length c zs }
    m.PreservesReservedBlocks reserved out ∧ AllocationStateRelation ids reserved alloc final out ∧
      Tied ghost entry alloc final out := by
  intro final
  have here {object} (h : final.heap dst = some object) :
      { o with payload := .scalarArray 1 zs.length c zs } = object := by
    dsimp only [final, CertiLean.Runtime.State.replaceObject] at h
    rwa [CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at h
  have other {a object} (h : final.heap a = some object) (apart : a ≠ dst) :
      s.heap a = some object ∧ m.AgreesAt out (alloc.embedding a) := by
    dsimp only [final, CertiLean.Runtime.State.replaceObject] at h
    rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ apart] at h
    exact ⟨h, frame.agrees _ fun same => apart (alloc.embedding.injective_below
      (rel.heapAddressBelow h) (rel.heapAddressBelow found) same)⟩
  refine ⟨⟨by rw [frame.frontier]; exact Nat.le_refl _, fun b reserved => frame.agrees b
    fun same => rel.heapBlock_not_reserved found (same ▸ reserved)⟩,
    { sourceNext_eq := rel.sourceNext_eq
      targetNext_eq := by rw [frame.frontier]; exact rel.targetNext_eq
      sourceWellFormed := valid
      avoidsReserved := rel.avoidsReserved
      constructors := ?_ },
    PayloadTie.replaceObject byteArrayHeld_agrees tie.1 rel found
      (fun _ _ _ same => by cases same; exact held) frame.agrees, ?_⟩
  · intro a object fields usize scalar h payload
    by_cases eq : a = dst
    · subst a
      cases here h
      cases payload
    · obtain ⟨lookup, agrees⟩ := other h eq
      exact (rel.constructors _ _ fields usize scalar lookup payload).ofAgreesAt
        frame.frontier agrees
  · intro a object h
    by_cases eq : a = dst
    · subst a
      cases here h
      intro n cap bytes unmarked payload
      cases payload
      obtain ⟨rc, enc, buf⟩ := tie.2 found unmarked old
      exact ⟨_, enc, frame.buffer buf⟩
    · obtain ⟨lookup, agrees⟩ := other h eq
      exact (tie.2 lookup).agrees agrees

end CertiLean.Tactic.Certify.ByteWrite
