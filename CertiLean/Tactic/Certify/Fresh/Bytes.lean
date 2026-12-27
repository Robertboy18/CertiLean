/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.FreshBytes
public import CertiLean.Tactic.Certify.Byte.ArrayCall
public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.String.NewCall

/-! # Calls that return a text or its bytes in a new object

`refines`: every outcome of the contract refines the source step. A call reads the text, releases its argument
before or after the allocation, and returns the new object (`eachAllocation`). What it reads and releases
is fixed by the memory. Which block the object gets, and which other blocks the function uses, is open.
-/

@[expose] public section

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

variable {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {ghost : MpzGhost}

/-- The tie must support the input reads and releases used by the selected row. -/
structure Laws (op : FreshBytesOp)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  releases : op ≠ .decimal → ReleasesObjects (WithCounts 0 good)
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

/-- Each output fits in one byte array or one string. No MPZ allocation is required. -/
private theorem exists_answer (ghost : MpzGhost) (m : Memory.State) (words : List Value)
    (fits : (answer op t).Fits) :
    ∃ v out, Contract.Returned ghost words (answer op t) m v out := by
  cases op with
  | encode =>
    obtain ⟨out, made⟩ := Contract.ByteWrite.reserve m fits.1 fits.2
    exact ⟨_, out, .reserved made⟩
  | _ =>
    obtain ⟨_, out, -, returned⟩ := Contract.Returned.printed (ghost := ghost) (args := words) m t fits
    exact ⟨_, out, returned⟩

/-- A single returned buffer needs only the allocation rule. Its block may be any
fresh block, including one after a temporary buffer. -/
private theorem eachAllocation (keeps : KeepsAllocation fresh good)
    (accept : ForeignCalls.Accepts ghost fresh (answer op t))
    (rel : AllocationStateRelation ids reserved w s m) (held : WithCounts 0 good w s m)
    (live : ∀ b, reserved b → m.validBlock b) (fits : (answer op t).Fits) {words : List Value} :
    EachSteps (WithCounts 0 good) ids reserved w m (s.allocate (op.object t)).1 (.heap s.next)
      (Contract.Returned ghost words (answer op t) m) := by
  refine ⟨exists_answer ghost m words fits, ?_⟩
  rintro v out ⟨kept, bs, new, made⟩
  obtain ⟨b, rfl, rfl, ready⟩ : ∃ b, bs = [b] ∧ v = .pointer b Offset.zero ∧
      ∀ later, CountsReady.Fresh 0 later (op.object t) out b ∧ fresh later (op.object t) out b := by
    cases op with
    | encode =>
      cases made with
      | bytes h =>
        exact ⟨_, rfl, rfl, fun _ => ⟨.one rfl h.buffer.count (h.buffer.valid (by decide)).1, accept h⟩⟩
    | _ =>
      cases made with
      | text h => exact ⟨_, rfl, rfl, fun _ => ⟨.one rfl h.count.count h.count.writable, accept h⟩⟩
  have ⟨old, below⟩ := new.new b List.mem_cons_self
  have valid : (op.object t).Valid CertiLean.RuntimeLimits.lean64 := by
    cases op with
    | encode => exact CertiLean.Source.Model.byteArrayObject_valid _
    | _ => exact CertiLean.Runtime.HeapObject.initialString_valid _
  obtain ⟨later, ext, _, mapped, next, result⟩ := rel.allocateFresh kept (Nat.le_of_not_lt old) below
    (fun h => old (live b h)) _ valid (fun _ _ _ => by cases op <;> nofun)
  refine ⟨later, ⟨ext, kept.preservesReservedBlocks live, next,
    ((CountsReady.keepsAllocation 0).and keeps) rel rfl ext kept.frontierMonotone
      (fun _ _ h => kept.agrees _ (rel.heapBlockValid h)) ?_ held⟩, result⟩
  rw [rel.sourceNext_eq, mapped]
  exact ready later

/-- **Every outcome of the contract refines the step**, for all four operations, at any tie that accepts the new
object (`ForeignCalls.Accepts`) and has what the row reads and releases (`Laws`). -/
theorem refines (keeps : KeepsAllocation fresh good)
    (accepts : ∀ t, ForeignCalls.Accepts ghost fresh (answer op t)) (laws : Laws op good)
    {args later result} (step : op.Step args s later result) :
    EntryRefines (WithCounts 0 good) ids (entry op) ghost (presentBy op.dropped args) s later result := by
  obtain ⟨v, rest, t, mid, rfl, len, input, fit, first, rfl, last⟩ := step
  rw [present v rest len]
  refine .of_part rfl fun reserved w m words rel held live related => ?_
  obtain ⟨word, rfl, arg⟩ : ∃ word, words = [word] ∧ w.ValueRelation v word := by
    rcases related with _ | ⟨arg, _ | _⟩
    exact ⟨_, rfl, arg⟩
  obtain ⟨inputWord, obj⟩ := read laws input rel held.2 arg
  have pre : (op == .chars) = true → op ≠ .decimal := by intro h e; subst op; cases h
  have post : op.afterDrop = true → op ≠ .decimal := by intro h e; subst op; cases h
  obtain ⟨start, before, dropped⟩ :=
    drop (laws.releases ∘ pre) (obj ∘ pre) rel held arg first
  have ⟨⟨r, made, returned⟩, each⟩ := eachAllocation (words := [word]) keeps (accepts t)
    dropped.relation dropped.tied (fun b h => dropped.frame.validBlock (live b h)) (answer_fits fit)
  -- The release after the allocation, from any outcome of the allocation.
  have after : ∀ r made, Contract.Returned ghost [word] (answer op t) start r made →
      ∃ out w', Drop op.afterDrop word made out ∧
        StepsTo (WithCounts 0 good) ids reserved w m w' later out ∧ w'.ValueRelation (.heap mid.next) r := by
    intro r made returned
    obtain ⟨w', steps, pointer⟩ := each r made returned
    obtain ⟨out, released, final⟩ := drop (laws.releases ∘ post) (obj ∘ post) steps.relation steps.tied
      (arg.transport steps.extension) last
    exact ⟨out, w', released, dropped.trans (steps.trans final), pointer⟩
  obtain ⟨out, _, released, -⟩ := after r made returned
  refine ⟨⟨r, out, ⟨_, t, start, made, rfl, inputWord, fit, before, returned, released⟩, trivial⟩, ?_⟩
  rintro r out ⟨⟨_, t', start', made, same, other, -, before', returned, released⟩, -⟩
  cases same
  obtain rfl := inputWord.unique other
  obtain rfl := before.functional before'
  obtain ⟨out', w', released', steps, pointer⟩ := after r made returned
  obtain rfl := released.functional released'
  exact ⟨w', steps, pointer⟩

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
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (keeps : KeepsAllocation fresh good)
    (accepts : ∀ op t, ForeignCalls.Accepts ghost fresh (answer op t))
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (defined : ∀ (op : FreshBytesOp) (id : Clight.Ident) (f : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some id →
        (id, .function f) ∈ definitions → f = callee op ∧ Laws op good)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable FreshBytesOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt FreshBytesOp.table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R (definitions := definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun op _ _ _ _ step => FreshBytesOp.Step.reads (op := op) step)
    (fun _ _ _ _ _ => id) (fun op i f h mem => (defined op i f h mem).1) closed ?_
  intro op i f named member _ _ _ _ _ step typed
  exact ((refines keeps (accepts op) (defined op i f named member).2 step).externalCallRunAt available
    (List.mem_map_of_mem (FreshBytesOp.mem_all op)) typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.FreshBytes
