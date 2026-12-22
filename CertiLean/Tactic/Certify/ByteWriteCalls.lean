/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.ByteWriteMove
import CertiLean.Tactic.Certify.ByteArrayReads
import CertiLean.Source.Claim.ByteWrite

/-!
# Call simulation for byte array writes

Every source push or slice step gives a call of the registered external on the represented
arguments. A write may reuse its destination. Only a copy decrements the old count.
Reads before or after a write use the same call theorem as read-only functions.
-/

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
  | .push => { Contract.byteArrayPushEntry with rule := fun _ => Contract.ByteWrite.Call .push }
  | .copySlice => Contract.byteArrayCopySliceEntry

/-- Include the reads as well as both writes. -/
def entries : List Contract.Entry := ByteWriteOp.all.map entry

/-- Every registered read or write has an entry. -/
theorem entry_mem (op : ByteWriteOp) : entry op ∈ entries :=
  List.mem_map_of_mem (ByteWriteOp.mem_all op)

/-- The Clight prototype corresponding to a source operation. -/
def callee (op : ByteWriteOp) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef LP64ClightContext.context (entry op).spec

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

/-- Running a registered write preserves the invariant and the result's source address.
The in-place branch reuses its world. For a move, `moved` extends that world by one block. -/
private theorem write {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {base : BlockAllocation}
    {op : ByteWriteOp} {vs : List CertiLean.Runtime.Value} {s final : CertiLean.Runtime.State}
    {v : CertiLean.Runtime.Value} {typed : CertiLean.Runtime.Value → Prop}
    (included : ContractLayer.IncludesOf entries runtime ghost)
    (step : op.WriteStep vs s final v) (result : typed v) :
    ExternalCallRunAt (Tied ghost base) program runtime ids (entry op).external
      (entry op).spec.arguments typed (presentBy op.dropped vs) s final v := by
  intro reserved alloc m args rel tie res related _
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
    exact ⟨_, _, m, alloc, included.call (.entry (entry_mem _) rfl rfl (call
      (.skip (branch.trans past)))), .refl _, ⟨Nat.le_refl _, fun _ _ => .refl _ _⟩,
      rel, tie, EmbeddedValueRelation.heap_iff.mpr ⟨rel.heapAddressBelow found, rfl⟩, result⟩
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
    exact ⟨_, _, out, alloc, included.call (.entry (entry_mem _) rfl rfl done),
      .refl _, kept, world, finalTie, EmbeddedValueRelation.heap_iff.mpr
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
    exact ⟨_, _, out, later, included.call (.entry (entry_mem _) rfl rfl done),
      ext, kept, world, finalTie, value, result⟩

/-- A read uses the shared read theorem with the first part of the invariant.
The write theorem preserves both parts for subsequent calls. -/
theorem run {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {base : BlockAllocation}
    {op : ByteWriteOp} {vs : List CertiLean.Runtime.Value} {s final : CertiLean.Runtime.State}
    {v : CertiLean.Runtime.Value} {typed : CertiLean.Runtime.Value → Prop}
    (included : ContractLayer.IncludesOf entries runtime ghost)
    (step : op.Step vs s final v) (result : typed v) :
    FundefCallRunAt (Tied ghost base) program runtime ids (callee op)
      (entry op).spec.arguments typed (presentBy op.dropped vs) s final v := by
  cases op with
  | read read =>
    exact ByteArrayCall.run (op := read) (good := Tied ghost base) (fun tie => tie.1)
      (included.one _ (entry_mem (.read read))) step result
  | push | copySlice => exact (write included step result).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.ByteWrite
