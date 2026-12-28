/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushArea
public import CertiLean.Tactic.Certify.Built.Bytes

/-!
# Realizing scalar buffers at fixed addresses

A graph specifies the objects, reference counts and payloads. Its target
memory is existential. Construct the scalar blocks with their full storage
while retaining every source address and all the reserved blocks.
-/

public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime (HeapObject State Payload)
open CertiLean.Source.Model (ScalarKind)

variable {k : ScalarKind} {a : BlockAllocation} {s : State}
  {need : RouteNeeds} {codes : Name → Value} {strings : Prop} {reserved : Block → Prop}
  {m : Memory.State} {b : Block} {n c w : Nat} {xs : List UInt8}

/-- Pick a block image for one object of the graph. The frontier and all
other locations still belong to the given memory. -/
private def put (m : Memory.State) (b : Block) (src : Memory.State) : Memory.State where
  contents := Memory.updateBlock m.contents b (src.contents b)
  currentPermission := Memory.updateBlock m.currentPermission b (src.currentPermission b)
  maximumPermission := Memory.updateBlock m.maximumPermission b (src.maximumPermission b)
  nextBlock := m.nextBlock

/-- Assemble a block from the scalar allocator's image, giving it the
reference count of the source graph. All element widths use the same code. -/
private theorem image (m : Memory.State) (b : Block) (rc : Int32)
    (width : w < 128) (room : xs.length ≤ w * c) (fits : 24 + w * c < 2 ^ 64) :
    ∃ out, out.nextBlock = m.nextBlock ∧
      (∀ q, q ≠ b → m.AgreesAt out q) ∧
      ScalarBlock w out b c ∧ SpecialHeader .scalarArray out b ∧
      DecRef.CountAt out b Offset.zero rc ∧ out.validAccess .int32 b 0 .writable = true ∧
      out.load .int64 b 8 = some (.long (UInt64.ofNat n)) ∧
      ∀ i x, xs[i]? = some x → out.load .int8Unsigned b (Int.ofNat (24+i)) =
        some (.int x.toUInt32) := by
  obtain ⟨raw, block, _, _, write, header, size, data⟩ :=
    Runtime.exists_scalarArrayStorage { m with nextBlock := b } (size := n) width room fits
  obtain ⟨src, store⟩ := raw.store_exists_of_validAccess .int32 b 0 (.int rc.toUInt32) write
  let out := put m b src
  have atB : src.AgreesAt out b := by constructor <;> simp [out, put]
  refine ⟨out, rfl, fun q ne => ?_, ⟨?_, ?_, fits, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [out, put, ne]
  · obtain ⟨bytes, eq⟩ := block.header
    exact ⟨bytes, (atB.load _ _).symm.trans
      ((Memory.State.load_store_other_same_block store (by decide)).trans eq)⟩
  · exact (atB.load _ _).symm.trans
      ((Memory.State.load_store_other_same_block store (by decide)).trans block.capacity)
  · exact (atB.load _ _).symm.trans
      ((Memory.State.load_store_other_same_block store (by decide)).trans block.allocation)
  · exact (atB.rangePermission _ _ _ _).symm.trans
      ((Memory.State.rangePermission_store store _ _ _ _ _).trans block.free)
  · exact (SpecialHeader.iff_of_agreesAt atB).mpr
      ((SpecialHeader.iff_of_storeCount store).mpr header)
  · change out.load .int32 b 0 = some (.int rc.toUInt32)
    rw [← atB.load]
    exact DecRef.CountAt.of_store (offset := Offset.zero) (rc := rc) store
  · exact (atB.validAccess _ _ _).symm.trans ((Memory.State.validAccess_store store _ _ _ _).trans write)
  · exact (atB.load _ _).symm.trans
      ((Memory.State.load_store_other_same_block store (by decide)).trans size)
  · intro i x eq
    exact (atB.load _ _).symm.trans ((Memory.State.load_store_other_same_block store
      (.inl (by change (4 : Int) ≤ ↑(24 + i : Nat); omega))).trans (data i x eq))

/-- A scalar block carries the original object's count and the entire byte
sequence. This reconstructs both byte and floating-point reads. -/
private theorem objectImage {o : HeapObject} (held : ObjectHeld need codes strings a o m b)
    (valid : o.Valid RuntimeLimits.lean64)
    (eq : o.payload = .scalarArray w n c xs) (fits : 24 + w * c < 2 ^ 64) :
    ∃ out, out.nextBlock = m.nextBlock ∧
      (∀ q, q ≠ b → m.AgreesAt out q) ∧
      ObjectHeld need codes strings a o out b ∧ ScalarBlock w out b c := by
  rw [HeapObject.Valid, eq] at valid
  obtain ⟨_, tag, _, width, capacity, length⟩ := valid
  obtain ⟨⟨rc, _, enc⟩, room, _⟩ := held.counts
  obtain ⟨out, next, same, buf, header, count, write, sized, read⟩ :=
    image (n := n) m b rc width (length ▸ Nat.mul_le_mul_left w capacity) fits
  have live : out.validBlock b := by
    unfold Memory.State.validBlock
    rw [next]
    exact held.valid
  obtain ⟨h, p⟩ := o
  dsimp only at eq
  subst p
  refine ⟨out, next, same, {
    valid := live
    counts := ⟨⟨rc, count, enc⟩, room, fun _ => write⟩
    constructor := fun _ => nofun
    bigNumber := nofun
    released := fun _ => ReleasedObjects.Fresh.withContainers (containers := false) <|
      .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .scalarArray,
      .inr (.inl ⟨rfl, _, _, _, _, rfl⟩)⟩))))
    headers := ?_
    closure := fun _ => nofun
    tag := fun _ => by rw [tag]; exact ⟨live, by decide, header.tagRead⟩
    scalars := fun _ => nofun
    reads := fun _ => ⟨nofun, fun _ => ⟨nofun, nofun⟩⟩
    byteArrays := ?_
    floatArrays := ?_
    stringCaps := fun _ _ => nofun
    stringAreas := fun _ _ _ => nofun
    writes := fun _ _ => nofun
    externals := fun _ => nofun
    cells := fun _ _ => nofun
    tasks := fun _ _ => trivial }, buf⟩
  · rintro _ _ (⟨_, _, _, _, _, e⟩ | ⟨rfl, _⟩ | ⟨_, _, _, e, _⟩) -
    · cases e
    · exact header
    · cases e
  · intro _ _ _ _ payload
    cases payload
    refine ⟨_, rfl, ?_, ?_, read⟩
    · simp only [CertiLean.Source.Claim.arrayDataOffset, ScalarKind.offset, UInt64.size]
      omega
    · rw [length, Nat.one_mul]
      exact sized
  · intro _ _ _ _ payload
    cases payload
    have len := ScalarKind.length (k := .float) length
    refine ⟨_, rfl, ?_, ?_, Memory.State.floatElements read⟩
    · rw [len]
      simp only [CertiLean.Source.Claim.arrayDataOffset, ScalarKind.offset, UInt64.size]
      simp only [ScalarKind.width] at fits
      omega
    · rw [len]
      exact sized

/-- Checkable at the source heap alone. Counted and persistent buffers are
subject to the same address bound, regardless of their current length. -/
@[expose] def Fits (w : Nat) (s : State) : Prop :=
  ∀ p o, s.heap p = some o → ∀ n c xs, o.payload = .scalarArray w n c xs →
    24 + w * c < 2 ^ 64

/-- A block image remains available under changes at other addresses. -/
private theorem unchanged {out : Memory.State} (old : ScalarBlock w m b c)
    (same : m.AgreesAt out b) : ScalarBlock w out b c := by
  obtain ⟨size, tag⟩ := old.header
  exact ⟨⟨size, (same.load _ _).symm.trans tag⟩, (same.load _ _).symm.trans old.capacity,
    old.fits, (same.load _ _).symm.trans old.allocation,
    (same.rangePermission _ _ _ _).symm.trans old.free⟩

/-- A different scalar representation is allowed only at the block of a
matching source array. In particular, its memory cannot include a global slot. -/
private def BufferAt (a : BlockAllocation) (s : State) (w : Nat) (b : Block) : Prop :=
  ∃ p o n c xs, s.heap p = some o ∧ o.payload = .scalarArray w n c xs ∧ b = a.embedding p

/-- Realize successively larger finite prefixes. Injectivity of the address
map lets each step preserve every block from an earlier step. -/
private theorem prepare (held : HeapHeld need codes strings reserved a s m)
    (fits : Fits w s) (endPos : Nat) :
    ∃ out, HeapHeld need codes strings reserved a s out ∧
      (∀ b, ¬ BufferAt a s w b → m.AgreesAt out b) ∧
      ∀ p, p < endPos → ∀ o, s.heap p = some o →
        ∀ n c xs, o.payload = .scalarArray w n c xs →
          ScalarBlock w out (a.embedding p) c := by
  induction endPos with
  | zero => exact ⟨m, held, fun _ _ => .refl _ _, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ pos ih =>
    obtain ⟨mid, before, kept, ready⟩ := ih
    by_cases here : ∃ o n c xs, s.heap pos = some o ∧ o.payload = .scalarArray w n c xs
    · obtain ⟨o, n, c, xs, found, eq⟩ := here
      obtain ⟨out, next, same, obj, buf⟩ := objectImage
        (before.objects pos o found) (before.wellFormed.validObjects _ _ found) eq (fits _ _ found _ _ _ eq)
      have after : HeapHeld need codes strings reserved a s out := by
        refine before.step (.refl _) rfl before.sourceNext_eq (next.trans before.targetNext_eq)
          before.wellFormed ?_
        intro q t seen
        by_cases e : q = pos
        · subst q
          obtain rfl := Option.some.inj (found.symm.trans seen)
          exact .inr obj
        · exact .inl ⟨seen, before.keepsOthers found same q t e seen⟩
      refine ⟨out, after, fun b h => (kept b h).trans
        (same b fun e => h ⟨pos, o, n, c, xs, found, eq, e⟩), ?_⟩
      intro q le t seen l cap ys payload
      rcases Nat.lt_succ_iff_lt_or_eq.mp le with lt | rfl
      · exact unchanged (ready q lt t seen l cap ys payload)
          (before.keepsOthers found same q t (Nat.ne_of_lt lt) seen)
      · obtain rfl := Option.some.inj (found.symm.trans seen)
        cases eq.symm.trans payload
        exact buf
    · refine ⟨mid, before, kept, ?_⟩
      intro q le t seen l cap ys payload
      rcases Nat.lt_succ_iff_lt_or_eq.mp le with lt | rfl
      · exact ready q lt t seen l cap ys payload
      · exact False.elim (here ⟨t, l, cap, ys, seen, payload⟩)

/-- Choose a heap representation of a given graph with complete scalar
storage. It uses the same source state and embedding, keeps all reserved
blocks, and provides the entire allocated area of every buffer of width
`w`. This is a choice of graph-call witnesses. It preserves the initializer run separately. -/
theorem buffers (held : HeapHeld need codes strings reserved a s m) (fits : Fits w s) :
    ∃ out, HeapHeld need codes strings reserved a s out ∧
      Memory.State.PreservesReservedBlocks reserved m out ∧
      (∀ p o, s.heap p = some o → ∀ n c xs, o.payload = .scalarArray w n c xs →
        ScalarBlock w out (a.embedding p) c) ∧
      ∀ p o, s.heap p = some o → ∀ v n c xs, o.payload = .scalarArray v n c xs → v ≠ w →
        m.AgreesAt out (a.embedding p) := by
  obtain ⟨out, h, kept, ready⟩ := prepare held fits s.next
  have below : ∀ p o, s.heap p = some o → p < a.sourceNext :=
    fun p o f => held.sourceNext_eq ▸ held.wellFormed.heapBelowNext p o f
  refine ⟨out, h, ⟨?_, ?_⟩, fun p o f => ready p (held.wellFormed.heapBelowNext p o f) o f, ?_⟩
  · rw [held.targetNext_eq, h.targetNext_eq]
    exact Nat.le_refl _
  · intro b reserve
    refine kept b ?_
    rintro ⟨p, o, _, _, _, f, _, rfl⟩
    exact held.avoidsReserved p (below p o f) reserve
  · intro p o f v n c xs eq ne
    refine kept (a.embedding p) ?_
    rintro ⟨q, t, _, _, _, g, other, same⟩
    obtain rfl := a.embedding.injective_below (below p o f) (below q t g) same
    obtain rfl := Option.some.inj (f.symm.trans g)
    cases eq.symm.trans other
    exact ne rfl

/-- Give a float writer the capacity and the writable area of each of its
buffers. The width check leaves all byte-array facts intact. -/
theorem writerImage (held : HeapHeld need codes strings reserved a s m)
    (fits : Fits ScalarKind.float.width s) :
    ∃ out, HeapHeld need codes strings reserved a s out ∧
      Memory.State.PreservesReservedBlocks reserved m out ∧ Storage .float a s out ∧
      (CertiLean.EndToEnd.ByteStorage a s m → CertiLean.EndToEnd.ByteStorage a s out) := by
  obtain ⟨out, h, kept, arrays, other⟩ := buffers held fits
  refine ⟨out, h, kept, ⟨?_, ?_⟩, fun bytes => ⟨?_, ?_⟩⟩
  · intro p o f _ n c xs eq
    have buf := arrays p o f n c xs eq
    exact ⟨buf.header, buf.capacity, buf.fits⟩
  · intro p o f _ n c xs eq
    have buf := arrays p o f n c xs eq
    exact ⟨buf.allocation, buf.free, buf.writable (low := 0)
      (by decide) (Int.natCast_nonneg _) (Int.le_refl _)⟩
  · intro p o f count n c xs eq
    exact byteSpace_reads.agrees (bytes.1 p o f count) (other p o f _ n c xs eq (by decide)) _ _ _ eq
  · intro p o f count n c xs eq
    exact byteOwner_reads.agrees (bytes.2 p o f count) (other p o f _ n c xs eq (by decide)) _ _ _ eq

end CertiLean.Tactic.Certify.ScalarPush
