/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.Copy
public import CertiLean.Contract.Exact.Bytes
public import CertiLean.Source.Claim.ByteWrite
public import CertiLean.Tactic.Certify.Byte.ArrayReads
public import CertiLean.Tactic.Certify.Counted.Bytes

/-!
# Call simulation for byte array writes

Every source push or slice step gives a call of the registered external on the represented
arguments. A write may reuse its destination. Only a copy decrements the old count.
Reads before or after a write use the same call theorem as read-only functions.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ByteWrite

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (ByteWriteOp)
open CertiLean.Source.Claim (byteArrayRep)
open CertiLean.Source.Model.ByteWriteOp (Edit)
open Contract.ByteWrite (Action Buffer Readable values)

/-- The entry for an operation, with its runtime prototype and call rule. -/
def entry : ByteWriteOp → Contract.Entry
  | .read op => ByteArrayCall.entry op
  | .getBang => Contract.byteArrayGetEntry
  | .empty => Contract.byteArrayEmptyEntry
  | .push => Contract.byteArrayPushEntry
  | .copySlice => Contract.byteArrayCopySliceEntry

instance entry_exact {op : ByteWriteOp} : (entry op).Exact := by
  cases op with
  | read op => exact (inferInstance : (ByteArrayCall.entry op).Exact)
  | getBang => exact (inferInstance : Contract.byteArrayGetEntry.Exact)
  | empty => exact (inferInstance : Contract.byteArrayEmptyEntry.Exact)
  | push => exact .of_one fun first second => Contract.ByteWrite.Call.functional first second
  | copySlice => exact (inferInstance : Contract.byteArrayCopySliceEntry.Exact)

/-- Include allocation, reads and both writes. -/
def entries : List Contract.Entry := ByteWriteOp.all.map entry

/-- Every registered read or write has an entry. -/
theorem entry_mem (op : ByteWriteOp) : entry op ∈ entries :=
  List.mem_map_of_mem (ByteWriteOp.mem_all op)

/-- The Clight prototype corresponding to a source operation. -/
def callee (op : ByteWriteOp) : Clight.Fundef :=
  (entry op).fundef

/-- Every argument has a unique representation in its block allocation. -/
private theorem arguments {alloc : BlockAllocation} {vs : List CertiLean.Runtime.Value}
    {xs ys : List Value} (left : alloc.ArgumentsRelation vs xs)
    (right : alloc.ArgumentsRelation vs ys) : xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons x _ ih =>
    cases right with
    | cons y rest => rw [x.target_unique y, ih rest]

/-- Mapping the source pointers to target blocks preserves every branch choice. The
injection on live addresses also preserves separation and shared-buffer alias checks. -/
private theorem mapped {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {ghost : MpzGhost} {base alloc : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} {dst : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {e : Edit CertiLean.Runtime.Address}
    {args : List Value}
    (rel : AllocationStateRelation ids reserved alloc s m) (tie : Tied ghost base alloc s m)
    (found : s.heap dst = some o) (read : e.Reads (ByteWriteOp.Source s))
    (related : alloc.ArgumentsRelation (e.arguments dst) args) :
    let t := e.map alloc.embedding
    args = values (alloc.embedding dst) t ∧ t.Reads (Readable m) ∧
      ∀ {p q : Prop}, (p → q) → e.Safe dst p → t.Safe (alloc.embedding dst) q := by
  have pointer : alloc.ValueRelation (.heap dst) (.pointer (alloc.embedding dst) Offset.zero) :=
    EmbeddedValueRelation.heap_iff.mpr ⟨rel.heapAddressBelow found, rfl⟩
  cases e with
  | push b =>
    exact ⟨arguments related (.cons pointer (.cons ⟨.uint8 _, trivial⟩ .nil)),
      trivial, fun _ _ => trivial⟩
  | slice src xs i j n p =>
    obtain ⟨⟨_, _, source, bytes⟩, si, sj, sn⟩ := read
    have boxed {n : Nat} (small : n < Source.Model.bound) :
        alloc.ValueRelation (.tagged n) (.long (taggedWord n)) :=
      ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small), trivial⟩
    refine ⟨arguments related (.cons
      (EmbeddedValueRelation.heap_iff.mpr ⟨rel.heapAddressBelow source, rfl⟩)
      (.cons (boxed si) (.cons pointer (.cons (boxed sj)
        (.cons (boxed sn) (.cons ⟨.uint8 _, trivial⟩ .nil)))))),
      ⟨⟨rel.heapBlockValid source, tie.1 _ _ source _ _ _ bytes⟩, si, sj, sn⟩, ?_⟩
    intro left right imply ok
    exact Or.imp (fun ne same => ne (alloc.embedding.injective_below
      (rel.heapAddressBelow source) (rel.heapAddressBelow found) same)) imply ok

/-- A tagged index reads its byte or zero without changing the heap. -/
theorem getRun {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {vs s final v} {typed : CertiLean.Runtime.Value → Prop}
    (tied : ∀ {a s m}, good a s m → ByteArrayCall.PayloadTie ByteArrayCall.ByteArrayHeld a s m)
    (included : ContractLayer.IncludesOf [entry .getBang] runtime ghost)
    (step : ByteWriteOp.getBang.Step vs s final v) (result : typed v) :
    FundefCallRunAt good program runtime ids (callee .getBang)
      (entry .getBang).spec.arguments typed (presentBy ByteWriteOp.getBang.dropped vs) s final v := by
  obtain ⟨_, _, _, _, bytes, i, rfl, found, payload, small, rfl, rfl⟩ := step
  exact (ByteArrayCall.byteArrayReadExternal_callRunAt (indices := [i])
    (symbol := "lean_byte_array_get") (resultType := ScalarClight.uint8Type)
    (indexCount := 1) (read := Contract.byteArrayGetRead)
    (value := .int (bytes[i]?.getD 0).toUInt32) tied included found payload
    (by simpa using small) (fun _ => rfl) (fun _ => ⟨.uint8 _, trivial⟩) result).fundefCallRunAt _ _

/-- An empty allocation gives the caller a represented, exclusive buffer. -/
def EmptyBuffer (_ : BlockAllocation) (o : CertiLean.Runtime.HeapObject) (m : Memory.State)
    (b : Block) : Prop :=
  ∃ c, o = ByteWriteOp.buffer c [] ∧ Buffer m b c 1 ∧
    byteArrayRep.holds m [] (.pointer b Offset.zero)

/-- The standalone byte invariant holds after allocating an empty buffer. -/
theorem keepsEmpty {ghost : MpzGhost} {base : BlockAllocation} :
    KeepsAllocation EmptyBuffer (Tied ghost base) := by
  intro ids reserved alloc later s final m out object rel heap ext frontier agrees fresh tie
  obtain ⟨c, rfl, buf, bytes⟩ := fresh
  constructor
  · intro a o found
    rw [heap] at found
    rcases CertiLean.Runtime.Heap.insert_cases found with ⟨rfl, rfl⟩ | old
    · intro _ _ _ eq
      cases eq
      exact bytes
    rw [ext.toBlock_eq (rel.heapAddressBelow old)]
    exact ByteArrayCall.byteArrayHeld_agrees (tie.1 _ _ old) (agrees _ _ old)
  · intro a o found
    rw [heap] at found
    rcases CertiLean.Runtime.Heap.insert_cases found with ⟨rfl, rfl⟩ | old
    · intro _ _ _ _ eq
      cases eq
      exact ⟨1, ⟨Nat.zero_lt_succ _, rfl⟩, buf⟩
    rw [ext.toBlock_eq (rel.heapAddressBelow old)]
    exact (tie.2 old).agrees (agrees _ _ old)

/-- The allocation call refines at every invariant closed under fresh empty buffers. -/
theorem emptyRun {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {vs : List CertiLean.Runtime.Value} {s final : CertiLean.Runtime.State}
    {v : CertiLean.Runtime.Value} {typed : CertiLean.Runtime.Value → Prop}
    (keeps : KeepsAllocation EmptyBuffer good)
    (included : ContractLayer.IncludesOf [entry .empty] runtime ghost)
    (step : ByteWriteOp.empty.Step vs s final v) (result : typed v) :
    ExternalCallRunAt good program runtime ids (entry .empty).external
      (entry .empty).spec.arguments typed (presentBy ByteWriteOp.empty.dropped vs) s final v := by
  obtain ⟨c, small, rfl, rfl, rfl⟩ := step
  intro reserved alloc m args rel tie res related _
  have boxed : alloc.ValueRelation (.tagged c) (.long (taggedWord c)) :=
    ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small), trivial⟩
  obtain rfl := arguments related (.cons boxed .nil)
  obtain ⟨out, rule, made⟩ := Contract.ByteWrite.empty ghost m small
  have fresh : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  obtain ⟨later, ext, _, map, world, value⟩ :=
    rel.allocateFresh made.old (Nat.le_refl _) (by
      rw [made.frontier, FrontendHelpers.positiveSucc_toNat]
      exact Nat.lt_succ_self _) (fun h => fresh (res _ h)) (ByteWriteOp.buffer c [])
        (valid_buffer (Nat.zero_le _)) (fun _ _ _ eq => by cases eq)
  refine ⟨_, _, out, later, included.exact (show entry .empty ∈ [entry .empty] from
    List.mem_singleton.mpr rfl) rule, ext,
    ⟨made.old.frontierMonotone, fun b hb => made.old.agrees b (res b hb)⟩, world,
    keeps rel rfl ext made.old.frontierMonotone
      (fun _ _ h => made.old.agrees _ (rel.heapBlockValid h)) ?_ tie, value, result⟩
  rw [rel.sourceNext_eq, map]
  exact ⟨c, rfl, made.buffer, made.bytes⟩

/-- An invariant that supplies the byte representation and is preserved when only
unmarked byte buffers change. -/
structure CopyRule (ghost : MpzGhost) (base : BlockAllocation)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  tied : ∀ {a s m}, good a s m → Tied ghost base a s m
  keeps : ∀ {ids reserved a later s final m out},
    AllocationStateRelation ids reserved a s m → a.Extends later →
    AfterCopy a s final m out → good a s m → Tied ghost base later final out →
    good later final out
  empty : KeepsAllocation EmptyBuffer good

/-- The byte representation alone meets the rule. -/
theorem CopyRule.buffers {ghost : MpzGhost} {base : BlockAllocation} :
    CopyRule ghost base (Tied ghost base) :=
  ⟨id, fun _ _ _ _ h => h, keepsEmpty⟩

/-- The same rule carries the reference counts of every live object. -/
theorem CopyRule.counted {ghost : MpzGhost} {base : BlockAllocation} :
    CopyRule ghost base (WithCounts 0 (Tied ghost base)) where
  tied h := h.2
  keeps rel ext frame h tie := ⟨frame.counts rel ext h.1 tie, tie⟩
  empty := ((CountsReady.keepsAllocation 0).and keepsEmpty).mono fun _ _ _ _ fresh => by
    refine ⟨?_, fresh⟩
    obtain ⟨c, rfl, buf, _⟩ := fresh
    exact ⟨⟨1, buf.count, Nat.zero_lt_succ _, rfl⟩, by change 1 + 0 < 2 ^ 31; decide,
      fun _ => (buf.valid (by decide)).1⟩

/-- A frame rule that may inspect the exact destination and the resulting heap.
The count-only rule follows by forgetting those details. -/
structure EditRule (ghost : MpzGhost) (base : BlockAllocation)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  tied : ∀ {a s m}, good a s m → Tied ghost base a s m
  keeps : ∀ {ids reserved a later s} {final : CertiLean.Runtime.State} {m out : Memory.State},
    AllocationStateRelation ids reserved a s m → a.Extends later →
    m.nextBlock.toNat ≤ out.nextBlock.toNat → final.WellFormed RuntimeLimits.lean64 →
    EditFrame a s final m out → good a s m → Tied ghost base later final out →
    good later final out
  empty : KeepsAllocation EmptyBuffer good

/-- Running a registered write preserves the invariant and the result's source address.
The in-place branch reuses its world. For a move, `moved` extends that world by one block. -/
private theorem write {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {base : BlockAllocation}
    {op : ByteWriteOp} {vs : List CertiLean.Runtime.Value} {s final : CertiLean.Runtime.State}
    {v : CertiLean.Runtime.Value} {typed : CertiLean.Runtime.Value → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : EditRule ghost base good)
    (included : ContractLayer.IncludesOf entries runtime ghost)
    (step : op.WriteStep vs s final v) (result : typed v) :
    ExternalCallRunAt good program runtime ids (entry op).external
      (entry op).spec.arguments typed (presentBy op.dropped vs) s final v := by
  intro reserved alloc m args rel invariant res related _
  have tie := laws.tied invariant
  have valid := step.wellFormed rel.sourceWellFormed
  obtain ⟨e, dst, o, ys, c, rfl, rfl, found, mark, payload, read, action⟩ := step
  rw [show presentBy e.op.dropped (e.arguments dst) = e.arguments dst by cases e <;> rfl] at related
  let t := e.map alloc.embedding
  obtain ⟨rfl, reads, safe⟩ := mapped rel tie found read related
  obtain ⟨rc, enc, buf⟩ := tie.2 found mark payload
  have sy : Readable m (alloc.embedding dst) ys :=
    ⟨rel.heapBlockValid found, tie.1 dst o found _ _ _ payload⟩
  have oldRoom : ys.length ≤ c := by
    have h := rel.sourceWellFormed.validObjects _ _ found
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at h
    exact h.2.2.2.2.1
  have answer : t.result ys = e.result ys := by cases e <;> rfl
  have capacity : t.capacity c ys = e.capacity c ys := by cases e <;> rfl
  have branch : t.skip = e.skip := by cases e <;> rfl
  have call : ∀ {v out}, Action t m (alloc.embedding dst) ys c rc v out →
      (entry e.op).rule ghost (values (alloc.embedding dst) t) m v out := by
    intro v out effect
    have rule : Contract.ByteWrite.Call e.op (values (alloc.embedding dst) t) m v out :=
      ⟨t, _, _, _, _, by cases e <;> rfl, rfl, sy, oldRoom, buf, reads, effect⟩
    cases e <;> exact rule
  cases action with
  | skip past =>
    exact ⟨_, _, m, alloc, included.exact (entry_mem _) (call
      (.skip (branch.trans past))), .refl _, ⟨Nat.le_refl _, fun _ _ => .refl _ _⟩,
      rel, invariant, EmbeddedValueRelation.heap_iff.mpr ⟨rel.heapAddressBelow found, rfl⟩, result⟩
  | write active apart one room =>
    have single : rc = 1 := by
      rw [one] at enc
      exact enc.unique ⟨Nat.zero_lt_succ _, rfl⟩ (by intro eq; cases eq)
    have space : (t.result ys).length ≤ c := by rwa [answer]
    have sep := safe (q := False) id apart
    obtain ⟨out, stored, held, frame⟩ := Contract.ByteWrite.write sy.2 reads sep
      (single ▸ buf) space
    have done := call (.reuse (branch.trans active) sep single space stored)
    rw [answer] at held
    obtain ⟨kept, world, finalTie⟩ := replace rel tie found payload valid held frame
    exact ⟨_, _, out, alloc, included.exact (entry_mem _) done,
      .refl _, kept, world, laws.keeps rel (.refl _) kept.frontierMonotone valid
        (.reuse rel found mark frame) invariant finalTie, EmbeddedValueRelation.heap_iff.mpr
        ⟨rel.heapAddressBelow found, rfl⟩, result⟩
  | copy active apart needed fits released =>
    have sep := safe (q := CertiLean.Runtime.RcModel.decRef rc ≠ none) (fun survives => by
      rcases enc.decRef with ⟨_, last⟩ | ⟨_, _, step, _⟩
      · exact (survives last).elim
      · rw [step]; simp) apart
    have need : rc ≠ 1 ∨ c < (t.result ys).length := by
      rw [answer]
      refine needed.imp_left ?_
      intro shared same
      rw [enc.isExclusive, same] at shared
      cases shared
    obtain ⟨copied, ready, out, made, dropped, stored, held, new, frame⟩ :=
      Contract.ByteWrite.move sy buf reads sep (by rwa [capacity])
    have done := call (.move (branch.trans active) sep need made.build dropped.release stored)
    rw [capacity] at made new
    rw [answer] at held
    obtain ⟨later, ext, kept, world, finalTie, value⟩ :=
      moved rel tie res found payload enc released made dropped frame (e.room c ys) held new valid
    exact ⟨_, _, out, later, included.exact (entry_mem _) done,
      ext, kept, world,
      laws.keeps rel ext kept.frontierMonotone valid
        (.move rel found mark payload released made dropped frame) invariant finalTie, value, result⟩

/-- A read uses the shared read theorem with the first part of the invariant.
The write theorem preserves both parts for subsequent calls. -/
theorem runEdit {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {base : BlockAllocation}
    {op : ByteWriteOp} {vs : List CertiLean.Runtime.Value} {s final : CertiLean.Runtime.State}
    {v : CertiLean.Runtime.Value} {typed : CertiLean.Runtime.Value → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : EditRule ghost base good)
    (included : ContractLayer.IncludesOf entries runtime ghost)
    (step : op.Step vs s final v) (result : typed v) :
    FundefCallRunAt good program runtime ids (callee op)
      (entry op).spec.arguments typed (presentBy op.dropped vs) s final v := by
  cases op with
  | read read =>
    exact ByteArrayCall.run (op := read) (good := good) (fun tie => (laws.tied tie).1)
      (included.one _ (entry_mem (.read read))) step result
  | getBang =>
    exact getRun (good := good) (fun tie => (laws.tied tie).1)
      (included.one _ (entry_mem .getBang)) step result
  | empty =>
    exact (emptyRun (good := good) laws.empty
      (included.one _ (entry_mem .empty)) step result).fundefCallRunAt _ _
  | push | copySlice => exact (write laws included step result).fundefCallRunAt _ _

/-- Invariants insensitive to the choice of destination use the coarser frame. -/
theorem runAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {base : BlockAllocation}
    {op : ByteWriteOp} {vs : List CertiLean.Runtime.Value} {s final : CertiLean.Runtime.State}
    {v : CertiLean.Runtime.Value} {typed : CertiLean.Runtime.Value → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : CopyRule ghost base good)
    (included : ContractLayer.IncludesOf entries runtime ghost)
    (step : op.Step vs s final v) (result : typed v) :
    FundefCallRunAt good program runtime ids (callee op)
      (entry op).spec.arguments typed (presentBy op.dropped vs) s final v :=
  runEdit (base := base) ⟨laws.tied, fun rel ext _ _ frame =>
    laws.keeps rel ext frame.afterCopy, laws.empty⟩ included step result

/-- The standalone table is the instance without the count invariant. -/
theorem run {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {base : BlockAllocation}
    {op : ByteWriteOp} {vs : List CertiLean.Runtime.Value} {s final : CertiLean.Runtime.State}
    {v : CertiLean.Runtime.Value} {typed : CertiLean.Runtime.Value → Prop}
    (included : ContractLayer.IncludesOf entries runtime ghost)
    (step : op.Step vs s final v) (result : typed v) :
    FundefCallRunAt (Tied ghost base) program runtime ids (callee op)
      (entry op).spec.arguments typed (presentBy op.dropped vs) s final v :=
  runAt (base := base) .buffers included step result

end CertiLean.Tactic.Certify.ByteWrite
