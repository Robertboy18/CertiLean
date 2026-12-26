/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Concrete.Heap.PayloadHeaderKeeps
import CertiLean.Tactic.Certify.Calls.Name
import CertiLean.Contract.FreshBytes
import CertiLean.Contract.Byte.ArrayReserve
import CertiLean.Tactic.Certify.Array.WriteCall
import CertiLean.Tactic.Certify.String.NewCall
import CertiLean.Tactic.Certify.Byte.ArrayCall

/-! # Reading character lists and constructing fresh byte objects -/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (FreshBytesOp)
open CertiLean.Source.Claim (stringObjectRep byteArrayRep)
open CertiLean.Tactic.Certify.StringCall (StringTie)
open CertiLean.Tactic.Certify.ByteArrayCall (ByteArrayHeld PayloadTie)

namespace CertiLean.Tactic.Certify.FreshBytes

open Contract.FreshBytes

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
  {v : CertiLean.Runtime.Value} {word : Value} {op : FreshBytesOp} {t : String}

/-- Each cons supplies two readable words. Sharing the tail does not change the walk. -/
theorem walk {cs : List Char} (h : FreshBytesOp.Walk s cs v)
    (rel : AllocationStateRelation ids reserved w s m) (arg : w.ValueRelation v word) :
    Walk m cs word := by
  induction cs generalizing v word with
  | nil => change v = .tagged 0 at h; subst v; exact arg.bound_of_tagged.2
  | cons c cs ih =>
    obtain ⟨_, _, tail, rfl, found, -, p, rest⟩ := h
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp arg
    have fields := rel.constructors _ _ _ _ _ found p
    obtain ⟨_, head, hread⟩ := rel.objectFieldLoad found p (index := 0) rfl
    obtain ⟨_, next, nread⟩ := rel.objectFieldLoad found p (index := 1) rfl
    obtain rfl := head.eq_long_of_tagged
    exact ⟨_, _, rfl, hread, nread, ih rest ⟨next, fields.objectFieldsAllocated 1 _ rfl⟩⟩

/-- The output facts needed for insertion into a heap with counts. -/
structure Made (op : FreshBytesOp) (t : String) (out : Memory.State) (b : Block) : Prop where
  count : DecRef.CountAt out b Offset.zero 1
  writable : out.validAccess .int32 b 0 .writable = true
  bytes : op = .encode → HeaderTagRelation out b CertiLean.Runtime.SpecialTag.scalarArray.encode ∧
    SpecialHeader .scalarArray out b ∧
    byteArrayRep.holds out t.toByteArray.data.toList (.pointer b Offset.zero)
  /-- The array case also allocates the complete capacity, so the caller can write it. -/
  buffer : op = .encode → Contract.ByteWrite.Buffer out b t.toByteArray.data.toList.length 1
  /-- Keep the allocation and the frame of the temporary free, so the
  counted tie can also recover capacity and write permissions. -/
  text : op ≠ .encode → ∃ (tmp allocated : Memory.State) (source : Block),
    b = tmp.nextBlock ∧
    stringAllocationMemory tmp source 0 t.utf8ByteSize t.length = some allocated ∧
    CertiLean.Source.Claim.stringRep.holds allocated t (.pointer b Offset.zero) ∧
    allocated.AgreesAt out b

/-- Both layouts allocate above the old frontier, keeping all old blocks intact. -/
theorem make (op : FreshBytesOp) (m : Memory.State)
    (fit : stringDataOffset + (t.utf8ByteSize + 1) < UInt64.size) :
    ∃ b out, Make op t m (.pointer b Offset.zero) out ∧ m.PreservesExistingBlocks out ∧
      m.nextBlock.toNat ≤ b.toNat ∧ out.validBlock b ∧ Made op t out b := by
  by_cases enc : op = .encode
  · have small : 24 + t.toByteArray.data.toList.length < UInt64.size := by
      rw [Array.length_toList, ByteArray.size_data, String.size_toByteArray]
      unfold stringDataOffset at fit
      omega
    obtain ⟨out, eq, transition, count, writable, tag, header, size, k, copy⟩ :=
      array_exists m _ small
    refine ⟨_, out, by rw [Make, ite_eq_left enc]; exact ⟨rfl, eq⟩,
      transition.preservesExistingBlocks, Nat.le_refl _, transition.freshBlockValid,
      count, writable, fun _ => ⟨tag, header, _, rfl, small, size, ?_⟩, ?_, fun h => (h enc).elim⟩
    · intro i x get
      change out.load .int8Unsigned m.nextBlock (Int.ofNat (24 + i)) = some (.int x.toUInt32)
      simpa using Contract.ByteSlice.copiedByte copy get
    · -- Reuse the writer's allocation proof at exactly the encoded length.
      intro _
      simp only [array, bind, Option.bind_eq_some_iff] at eq
      obtain ⟨_, alloc, _, count, _, tag, _, size, _, cap, bytes⟩ := eq
      exact (Contract.ByteWrite.Fresh.ofStores (xs := t.toByteArray.data.toList)
        (Nat.le_refl _) small alloc count tag size cap bytes).buffer
  obtain ⟨tmp, out, allocated, run, keeps, above, live, holds, same, alloc⟩ :=
    Contract.PrintBuffer.exists_copy m t fit
  refine ⟨tmp.nextBlock, out, by rw [Make, ite_eq_right enc]; exact run,
    keeps, above, live, ?_, ?_, fun h => (enc h).elim, fun h => (enc h).elim,
    fun _ => ⟨tmp, allocated, m.nextBlock, rfl, alloc, holds, same⟩⟩
  · unfold DecRef.CountAt
    rw [← same.load]
    exact (stringAllocationMemory_headerReads alloc).1
  · rw [← same.validAccess]
    exact CertiLean.Source.Claim.stringAllocationMemory_countWritable alloc

/-- A newly initialized scalar object, independent of the address chosen by the source. -/
def New (_ : BlockAllocation) (o : CertiLean.Runtime.HeapObject) (out : Memory.State)
    (b : Block) : Prop := ∃ op : FreshBytesOp, ∃ t, o = op.object t ∧ Made op t out b

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- The tie must support the input reads and releases used by the selected row. -/
structure Laws (op : FreshBytesOp)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  keeps : KeepsAllocation New good
  releases : op ≠ .decimal → ReleasesObjects good
  strings : op = .encode → ∀ {w s m}, good w s m → @StringTie .constant w s m
  bytes : op = .decode → ∀ {w s m}, good w s m → PayloadTie ByteArrayHeld w s m

theorem read (laws : Laws op good) (input : op.Input s v t)
    (rel : AllocationStateRelation ids reserved w s m) (held : good w s m)
    (arg : w.ValueRelation v word) :
    Read op m word t ∧ (op ≠ .decimal → v.IsObject) := by
  cases op with
  | decimal =>
    obtain ⟨n, rfl, rfl⟩ := input
    exact ⟨⟨n, by simpa using arg.eq_long_of_usize, rfl⟩, fun h => (h rfl).elim⟩
  | encode =>
    refine ⟨@CertiLean.Source.Model.StringAt.holds _ _ _ _ .constant _ _ input
      (laws.strings rfl held) arg, ?_⟩
    obtain ⟨_, _, _, _, _, rfl, -⟩ := input
    exact fun _ => trivial
  | decode =>
    obtain ⟨_, _, _, _, rfl, found, payload⟩ := input
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp arg
    exact ⟨laws.bytes rfl held _ _ found _ _ _ payload, fun _ => trivial⟩
  | chars =>
    obtain ⟨cs, h, rfl⟩ := input
    refine ⟨⟨cs, walk h rel arg, rfl⟩, ?_⟩
    cases cs with
    | nil => cases h; exact fun _ => trivial
    | cons => obtain ⟨_, _, _, rfl, -⟩ := h; exact fun _ => trivial

theorem drop {b : Bool} {later : CertiLean.Runtime.State}
    (release : b = true → ReleasesObjects good) (obj : b = true → v.IsObject)
    (rel : AllocationStateRelation ids reserved w s m) (held : good w s m)
    (arg : w.ValueRelation v word) (step : FreshBytesOp.Drop b v s later) :
    ∃ out, Drop b word m out ∧ StepsTo good ids reserved w m w later out := by
  cases b
  · change later = s at step
    exact ⟨m, rfl, step.symm ▸ StepsTo.refl rel held⟩
  · exact (release rfl).exists_decrementWord rel held arg (obj rfl) step

theorem present (v : CertiLean.Runtime.Value) (rest : List CertiLean.Runtime.Value)
    (len : rest.length = op.dropped.length - 1) : presentBy op.dropped (v :: rest) = [v] := by
  cases op <;> simp [FreshBytesOp.dropped] at len <;> subst_vars <;> try rfl
  obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp len
  rfl

/-- The same simulation covers all four operations at any tie satisfying their laws. -/
theorem refines (laws : Laws op good) {args later result}
    (step : op.Step args s later result) :
    RuleRefines good ids (Call op) (presentBy op.dropped args) s later result := by
  obtain ⟨v, rest, t, mid, rfl, len, input, fit, first, rfl, last⟩ := step
  rw [present v rest len]
  intro reserved w m words rel held live related
  rcases related with _ | ⟨arg, _ | _⟩
  obtain ⟨inputWord, obj⟩ := read laws input rel held arg
  have pre : (op == .chars) = true → op ≠ .decimal := by intro h e; subst op; cases h
  have post : op.afterDrop = true → op ≠ .decimal := by intro h e; subst op; cases h
  obtain ⟨start, before, dropped⟩ :=
    drop (laws.releases ∘ pre) (obj ∘ pre) rel held arg first
  obtain ⟨b, out, made, keeps, above, valid, initialized⟩ := make op start (t := t) fit
  have fresh : ¬ reserved b := fun h => Nat.not_lt_of_ge
    (Nat.le_trans dropped.frame.frontierMonotone above) (live b h)
  obtain ⟨w', ext, _, mapped, state, pointer⟩ :=
    dropped.relation.allocateFresh keeps above valid fresh (op.object t)
      (by unfold FreshBytesOp.object; split
          · exact CertiLean.Source.Model.byteArrayObject_valid _
          · exact CertiLean.Runtime.HeapObject.initialString_valid _)
      (by unfold FreshBytesOp.object; split <;>
            simp [CertiLean.Source.Model.byteArrayObject, CertiLean.Runtime.HeapObject.initialString])
  have middle : StepsTo good ids reserved w start w' (mid.allocate (op.object t)).1 out :=
    ⟨ext, keeps.preservesReservedBlocks (fun block h =>
      Nat.lt_of_lt_of_le (live block h) dropped.frame.frontierMonotone), state,
      laws.keeps dropped.relation rfl ext keeps.frontierMonotone
        (fun _ _ found => keeps.agrees _ (dropped.validBlock found))
        (by rw [dropped.relation.sourceNext_eq, mapped]; exact ⟨op, t, rfl, initialized⟩) dropped.tied⟩
  obtain ⟨final, after, released⟩ := drop (laws.releases ∘ post) (obj ∘ post)
    state middle.tied (arg.transport ext) last
  exact ⟨_, _, _, ⟨_, t, start, out, rfl, inputWord, fit, before, made, after⟩,
    dropped.trans (middle.trans released), pointer⟩

open Lean Lean.Compiler.LCNF

def entries : List Contract.Entry := FreshBytesOp.all.map entry

def callee (op : FreshBytesOp) : Clight.Fundef :=
  (entry op).fundef

def Externals (program : CheckedProgram) : Prop :=
  ∀ op : FreshBytesOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Only operations that `definitions` declare need their respective laws. -/
theorem callsRefineAt {program : CheckedProgram}
    {definitions : List (Clight.Ident × Clight.GlobDef)} {ghost : MpzGhost}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (defined : ∀ (op : FreshBytesOp) (id : Clight.Ident) (f : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some id →
        (id, .function f) ∈ definitions → f = callee op ∧ Laws op good)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable FreshBytesOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt FreshBytesOp.table good program runtime ids P primitives
      directContext caller R (definitions := definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun op _ _ _ _ step => FreshBytesOp.Step.reads (op := op) step)
    (fun _ _ _ _ _ => id) (fun op i f h mem => (defined op i f h mem).1) closed ?_
  intro op i f named member _ _ _ _ _ step typed
  have rule : RuleRefines good ids ((entry op).rule ghost) _ _ _ _ :=
    refines (defined op i f named member).2 step
  have included : entry op ∈ entries := List.mem_map_of_mem (FreshBytesOp.mem_all op)
  exact (rule.externalCallRunAt available included typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.FreshBytes
