/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Series
public import CertiLean.Contract.IntOfNat
public import CertiLean.Contract.ObjectTie
public import CertiLean.Runtime.RefCount.Leaf
public import CertiLean.Simulation.Contract.Drops

/-!
# Scalar array ownership across a push

The source updates a uniquely owned buffer in place when it has room.
Otherwise it drops its reference and allocates a new buffer. The runtime
copies before dropping the reference. Both orders leave the same surviving
elements and counts, with no constraint on any bit of a double.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Runtime (Address HeapObject ReferenceDecrement State)
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Source.Model.ScalarPush (Apply Step capacity room buffer payload)
open Contract.ScalarArray
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Runtime.RcModel (decRef)

variable {k : ScalarKind} {a : Address} {o : HeapObject} {s t : State}
  {m copied mid out : Memory.State} {b : Block} {c : Nat} {r : Int32}
  {xs : List k.Element} {x : k.Element}

/-- A buffer for which all later reads and edits are justified. Capacity is
in elements, including for a double whose payload occupies eight bytes. -/
def Stored (k : ScalarKind) (o : HeapObject) (m : Memory.State) (b : Block) : Prop :=
  ∃ c xs r, o.header.other = k.width ∧ o.payload = payload k c xs ∧
    o.header.references.Encodes r ∧ Space k m b c r ∧
    k.rep.holds m xs (.pointer b Offset.zero)

/-- The local invariant needed on the way into a call. Other objects, in
particular marked buffers, impose no write or deallocation obligation. -/
def Writable (k : ScalarKind) (o : HeapObject) (m : Memory.State) (b : Block) : Prop :=
  o.header.other = k.width → ∀ c xs, o.payload = payload k c xs →
    ∃ r, o.header.references.Encodes r ∧ Space k m b c r ∧ k.rep.holds m xs (.pointer b Offset.zero)

/-- Stack stores and frees leave every buffer alone. Constructors do not
satisfy the payload test, so they introduce no new buffer requirements. -/
theorem writableKeeps (k : ScalarKind) (ids : ProjectionHeaderClight.Identifiers) :
    TieKeeps ids (ObjectTie (Writable k)) := by
  apply ObjectTie.keeps
  · intro obj mem block after ok same mark cap vals data
    obtain ⟨r, enc, buf, held⟩ := ok mark cap vals data
    exact ⟨r, enc, buf.agrees same, ScalarKind.holds_agrees held same⟩
  · intro _ _ _ _ _ _ _ data
    cases data

/-- Every live block either agrees with the old heap or has a checked
scalar representation. This includes the survivor of a shared copy. -/
def Frame (k : ScalarKind) (alloc : BlockAllocation) (s : State) (m : Memory.State)
    (later : BlockAllocation) (t : State) (out : Memory.State) : Prop :=
  ∀ a o, t.heap a = some o →
    (s.heap a = some o ∧ alloc.embedding a = later.embedding a ∧
      m.AgreesAt out (alloc.embedding a)) ∨ Stored k o out (later.embedding a)

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {alloc later : BlockAllocation}

/-- The result of a push is ready to be used by a later push. -/
theorem Frame.ready (frame : Frame k alloc s m later t out) (ok : ObjectTie (Writable k) alloc s m) :
    ObjectTie (Writable k) later t out := by
  intro address obj live mark cap vals data
  rcases frame address obj live with ⟨old, same, unchanged⟩ | ⟨_, _, rc, _, after, result⟩
  · obtain ⟨r, enc, buf, held⟩ := ok old mark cap vals data
    rw [← same]
    exact ⟨r, enc, buf.agrees unchanged, ScalarKind.holds_agrees held unchanged⟩
  · obtain ⟨rfl, rfl⟩ := CertiLean.Source.Model.ScalarPush.payload_injective
      (after.symm.trans data)
    exact ⟨rc, result⟩

/-- No scalar buffer contains a constructor field. Use the relation
immediately after allocation (the original one for a push in place)
to preserve every other constructor and its field pointers. -/
theorem Frame.world (frame : Frame k alloc s m later t out)
    {allocated : State} (rel : AllocationStateRelation ids reserved later allocated mid)
    (next : t.next = allocated.next) (blocks : out.nextBlock = mid.nextBlock)
    (valid : t.WellFormed RuntimeLimits.lean64)
    (old : ∀ a o, s.heap a = some o → allocated.heap a = some o ∧
      m.AgreesAt mid (alloc.embedding a)) :
    AllocationStateRelation ids reserved later t out := by
  refine ⟨next.trans rel.sourceNext_eq, blocks.trans rel.targetNext_eq, valid,
    rel.avoidsReserved, ?_⟩
  intro address obj fields words bytes live ctor
  rcases frame _ _ live with ⟨found, same, agree⟩ | ⟨_, _, _, _, data, _⟩
  · obtain ⟨saved, held⟩ := old _ _ found
    have atBlock := held.symm.trans agree
    rw [same] at atBlock
    exact (rel.constructors _ _ fields words bytes saved ctor).ofAgreesAt blocks atBlock
  · cases data.symm.trans ctor

/-- A matching call extends the allocation monotonically. It leaves the
reserved blocks untouched and relates the returned pointer as well as
the live objects in the heap. -/
def Runs (k : ScalarKind) (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (alloc : BlockAllocation) (s : State) (m : Memory.State) (vs : List Value)
    (t : State) (v : CertiLean.Runtime.Value) : Prop :=
  ∃ later : BlockAllocation, ∃ p out, Call k vs m p out ∧ alloc.Extends later ∧
    m.PreservesReservedBlocks reserved out ∧ AllocationStateRelation ids reserved later t out ∧
    Frame k alloc s m later t out ∧ later.ValueRelation v p ∧
    ∀ b, m.validBlock b → vs.head? ≠ some (.pointer b Offset.zero) → m.AgreesAt out b

/-- With one owner and space left, the append stores the scalar and
the new length. It returns the same address and touches no other block. -/
theorem reuse (rel : AllocationStateRelation ids reserved alloc s m)
    (found : s.heap a = some o) (mark : o.header.other = k.width)
    (one : o.header.references = .singleThreaded 1)
    (enc : o.header.references.Encodes r) (buf : Space k m (alloc.embedding a) c r)
    (held : k.rep.holds m xs (.pointer (alloc.embedding a) Offset.zero))
    (space : xs.length + 1 ≤ c)
    (valid : (s.replaceObject a {o with payload := payload k c (xs ++ [x])}).WellFormed
      RuntimeLimits.lean64) :
    Runs k ids reserved alloc s m [.pointer (alloc.embedding a) Offset.zero, k.value x]
      (s.replaceObject a {o with payload := payload k c (xs ++ [x])}) (.heap a) := by
  obtain rfl : r = 1 := by
    rw [one] at enc
    exact enc.unique ⟨Nat.zero_lt_succ _, rfl⟩ (by intro eq; cases eq)
  obtain ⟨out, store⟩ := buf.append_exists space x
  obtain ⟨frontier, same⟩ := append_frame store
  obtain ⟨layout, data⟩ := buf.result space held store
  have frame : Frame k alloc s m alloc
      (s.replaceObject a {o with payload := payload k c (xs ++ [x])}) out := by
    intro q obj live
    by_cases h : q = a
    · subst q
      change (s.heap.insert a _) a = some obj at live
      rw [CertiLean.Runtime.Heap.insert_self] at live
      cases live
      exact .inr ⟨c, _, _, mark, rfl, enc, layout, data⟩
    · change (s.heap.insert a _) q = some obj at live
      rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ h] at live
      exact .inl ⟨live, rfl, same _ fun eq => h (alloc.embedding.injective_below
        (rel.heapAddressBelow live) (rel.heapAddressBelow found) eq)⟩
  exact ⟨alloc, _, out, ⟨_, c, 1, xs, x, rfl, rel.heapBlockValid found, Nat.le_of_succ_le space,
      buf, held, _, _, .reuse rfl space, store, rfl⟩, .refl _,
    ⟨by rw [frontier]; exact Nat.le_refl _, fun b hb => same b fun eq =>
      rel.heapBlock_not_reserved found (eq ▸ hb)⟩,
    frame.world rel rfl frontier valid (fun _ _ h => ⟨h, .refl _ _⟩), frame,
    EmbeddedValueRelation.heap_iff.mpr ⟨rel.heapAddressBelow found, rfl⟩,
    fun b _ apart => same b (fun eq => apart (by rw [eq]; rfl))⟩

/-- On a copy the caller may have held the last reference. The old block
can disappear, stay unchanged, or retain its data at a smaller count. The
new buffer is always fresh at the original allocation frontier. -/
theorem move (rel : AllocationStateRelation ids reserved alloc s m)
    (res : ∀ q, reserved q → m.validBlock q)
    (found : s.heap a = some o) (mark : o.header.other = k.width)
    (data : o.payload = payload k c xs)
    (enc : o.header.references.Encodes r) (buf : Space k m (alloc.embedding a) c r)
    (held : k.rep.holds m xs (.pointer (alloc.embedding a) Offset.zero))
    (need : o.header.references.isExclusive = false ∨ c < xs.length + 1)
    (fits : arrayDataOffset + k.offset (capacity (xs.length + 1) c) < UInt64.size)
    (drop : ReferenceDecrement (.heap a) 1 true false none s t)
    (valid : (t.allocate (buffer k (capacity (xs.length + 1) c) (xs ++ [x]))).1.WellFormed
      RuntimeLimits.lean64) :
    Runs k ids reserved alloc s m [.pointer (alloc.embedding a) Offset.zero, k.value x]
      (t.allocate (buffer k (capacity (xs.length + 1) c) (xs ++ [x]))).1 (.heap t.next) := by
  let cap := capacity (xs.length + 1) c
  let fresh := buffer k cap (xs ++ [x])
  have enough : xs.length + 1 ≤ cap := room _ _
  have live := rel.heapBlockValid found
  have different : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have unreserved := fun h => different (res _ h)
  have other : m.nextBlock ≠ alloc.embedding a := fun h => different (h ▸ live)
  have within : xs.length ≤ c := by
    have old := rel.sourceWellFormed.validObjects _ _ found
    rw [HeapObject.Valid, data] at old
    exact old.2.2.2.2.1
  have required : r ≠ 1 ∨ c ≤ xs.length := by
    rcases need with shared | full
    · left
      intro h
      rw [enc.isExclusive, h] at shared
      cases shared
    · exact .inr (Nat.le_of_lt_succ full)
  obtain ⟨copied, made⟩ := copy live held (Nat.le_of_succ_le enough) fits
  obtain ⟨frontier, old, layout, before⟩ := made.result held
  have beforeBuf := buf.agrees (old.agrees _ live)
  have beforeData := ScalarKind.holds_agrees held (old.agrees _ live)
  obtain ⟨mid, released⟩ := beforeBuf.release
  have dst := (space_of_layout layout fits).agrees (released.agrees _ other)
  obtain ⟨out, store⟩ := dst.append_exists enough x
  obtain ⟨length, same⟩ := append_frame store
  obtain ⟨roomOut, after⟩ := dst.result enough
    (ScalarKind.holds_agrees before (released.agrees _ other)) store
  have well : fresh.Valid RuntimeLimits.lean64 :=
    ⟨Nat.zero_lt_succ _, rfl, .inl rfl, by cases k <;> decide,
      by simpa using enough, k.bytes_length _⟩
  obtain ⟨later, ext, _, address, allocated, value⟩ :=
    rel.allocateFresh old (Nat.le_refl _) (by
      rw [frontier, FrontendHelpers.positiveSucc_toNat]
      exact Nat.lt_succ_self _) unreserved fresh well (fun _ _ _ h => by cases h)
  have leaf : o.payload.synchronousChildren? = some [] := by rw [data]; rfl
  have kept (q : Block) (hq : m.validBlock q) (ne : q ≠ alloc.embedding a) :
      m.AgreesAt out q :=
    ((old.agrees _ hq).trans (released.agrees _ ne)).trans
      (same _ fun h => different (h ▸ hq))
  have frame : Frame k alloc s m later (t.allocate fresh).1 out := by
    intro q obj last
    by_cases new : q = t.next
    · subst q
      rw [State.allocate_lookup] at last
      cases last
      rw [drop.preserves_next, rel.sourceNext_eq, address]
      exact .inr ⟨cap, xs ++ [x], 1, rfl, rfl, ⟨Nat.zero_lt_succ _, rfl⟩, roomOut, after⟩
    rw [State.allocate_preserves_lookup _ _ _ new] at last
    by_cases here : q = a
    · subst q
      obtain ⟨_, _, dec, count, rfl⟩ := drop.leaf_survives found leaf enc last
      rw [ext.toBlock_eq (rel.heapAddressBelow found)]
      obtain ⟨space, content⟩ := released.buffer beforeBuf beforeData dec
      exact .inr ⟨c, xs, _, mark, data, count, space.agrees (same _ other.symm),
        ScalarKind.holds_agrees content (same _ other.symm)⟩
    rw [drop.leaf_other found leaf here] at last
    exact .inl ⟨last, (ext.toBlock_eq (rel.heapAddressBelow last)).symm,
      kept _ (rel.heapBlockValid last) fun eq => here (alloc.embedding.injective_below
        (rel.heapAddressBelow last) (rel.heapAddressBelow found) eq)⟩
  have endBlock := length.trans released.frontier
  refine ⟨later, _, out,
    ⟨_, c, r, xs, x, rfl, live, within, buf, held, _, _, .move required made released, store, rfl⟩,
    ext, ⟨by rw [endBlock]; exact old.frontierMonotone, fun q hq =>
      kept _ (res _ hq) fun h => rel.heapBlock_not_reserved found (h ▸ hq)⟩,
    frame.world allocated ?_ endBlock valid ?_, frame, ?_, ?_⟩
  · change t.next + 1 = s.next + 1
    rw [drop.preserves_next]
  · intro q obj oldObj
    have apart := Nat.ne_of_lt (rel.sourceWellFormed.heapBelowNext _ _ oldObj)
    exact ⟨by rw [State.allocate_preserves_lookup _ _ _ apart]; exact oldObj,
      old.agrees _ (rel.heapBlockValid oldObj)⟩
  · rw [drop.preserves_next]
    exact value
  · exact fun b bound apart => kept b bound fun eq => apart (by rw [eq]; rfl)

/-- Every source step has a matching LP64 call. The call realizes the
given source result and heap, including the exact reference decrement.
The representation determines whether the concrete append can reuse
the input. There is no choice of a convenient reference count. -/
theorem run (rel : AllocationStateRelation ids reserved alloc s m)
    (res : ∀ q, reserved q → m.validBlock q) (ok : ObjectTie (Writable k) alloc s m)
    {args : List CertiLean.Runtime.Value} {v : CertiLean.Runtime.Value}
    (step : Step k args s t v) {values : List Value}
    (related : alloc.ArgumentsRelation args values) :
    Runs k ids reserved alloc s m values t v := by
  have valid := step.wellFormed rel.sourceWellFormed
  obtain ⟨a, o, c, xs, x, rfl, found, mark, data, action⟩ := step
  obtain ⟨r, enc, buf, held⟩ := ok found mark _ _ data
  have operands : values = [.pointer (alloc.embedding a) Offset.zero, k.value x] := by
    cases related with
    | cons h tail =>
      cases (EmbeddedValueRelation.heap_iff.mp h).2
      cases tail with
      | cons h tail =>
        cases tail
        cases k <;> cases h.1 <;> rfl
  subst values
  cases action with
  | reuse one space => exact reuse rel found mark one enc buf held space valid
  | move need fits release => exact move rel res found mark data enc buf held need fits release valid

end CertiLean.Tactic.Certify.ScalarPush
