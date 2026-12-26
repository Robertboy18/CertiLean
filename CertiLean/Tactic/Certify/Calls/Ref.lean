/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.Ref
import CertiLean.Tactic.Certify.Array.WriteCall
import CertiLean.Tactic.Certify.InPlaceCall
import CertiLean.Tactic.Certify.ReadyReleases
import CertiLean.Simulation.Concrete.Call.TableCalls
import CertiLean.Simulation.Concrete.Body.RefCheck

/-!
# Cell allocation, reference reads and reference writes at a counted tie

`exists_write`: at every tie that says what a release reads at a reference and that the reference can
be written, a write of the reference in place has its call, and the tie holds after it. `swap`, `take`
and `put` are the cases with a value or null before and after.
-/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (CellKind RefOp)

namespace CertiLean.Tactic.Certify.RefCall

open Contract.RefCell

def entries := RefOp.all.map entry

def callee (op : RefOp) : Clight.Fundef :=
  (entry op).fundef

def Externals (program : CheckedProgram) : Prop :=
  ∀ op : RefOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Releasing tasks needs a task case in the release loop. Reading a reference uses
the container invariant of the release loop, and writing one also needs `cells`. -/
def has (need : RouteConfig) : RefOp → Bool
  | .make .finished => !need.drops
  | .make _ => true
  | .get => need.drops
  | .swap | .take | .put => need.drops && need.cells

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- The facts about the tie needed by one operation. -/
def Supports (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : RefOp → Prop
  | .make k => ∀ {a : BlockAllocation} {m out v word}, v.IsObject → a.ValueRelation v word →
      Made k word m out → fresh a (k.object v) out m.nextBlock
  | .get => ∀ {a s m}, good a s m → ContainersHeld a s m
  | .swap | .take | .put => (∀ {a s m}, good a s m → ContainersHeld a s m ∧ RefsWritable a s m) ∧
      ∀ {a : BlockAllocation} {o : CertiLean.Runtime.HeapObject} {value m block},
        o.Valid CertiLean.RuntimeLimits.lean64 → o.payload = .ref value →
          ContainerBlock a o.payload m block → RefWrites o.payload m block → fresh a o m block

/-- The release tie already relates the two nullable words of a thunk and
the non-null word of a reference. -/
theorem supports {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {base : BlockAllocation} {op : RefOp} (on : has need op = true) :
    Supports (fun a o m p => RouteTie.Fresh need code strings ghost a o m p true)
      (RouteTie need code strings ghost base) op := by
  cases op with
  | get => exact fun held => (held.released on).2
  | swap | take | put =>
    obtain ⟨drops, cells⟩ := Bool.and_eq_true_iff.mp on
    exact ⟨fun held => ⟨(held.released drops).2, held.cellWrites cells⟩,
      fun valid payload held writes => .cell valid (by rw [payload]; rfl) held writes⟩
  | make k =>
    intro a m out v word hv rel made
    have valid := k.valid hv
    cases k with
    | delayed =>
      exact .cell valid (children := [v]) rfl
        ⟨made.held, made.value, word, rel, made.tail (by decide)⟩
    | forced =>
      exact .cell valid (children := [v]) rfl
        ⟨made.held, ⟨word, rel, made.value⟩, made.tail (by decide)⟩
    | ref =>
      exact .cell valid (children := [v]) rfl ⟨made.held, word, rel, made.value⟩
        fun _ _ => made.written
    | finished =>
      exact {
        released := fun drops => by simp [has, drops] at on
        others := fun _ _ inside => ⟨inside, by change 252 < UInt32.size; decide, made.held.tagRead⟩ }

theorem present {k : CellKind} {vs v} (args : RefOp.Args k vs v) :
    presentBy (RefOp.dropped (.make k)) vs = [v] := by
  cases k <;> simp only [RefOp.Args] at args
  all_goals first | obtain ⟨_, _, _, rfl⟩ := args; rfl | obtain ⟨_, rfl⟩ := args; rfl

/-- The C word of a value that may be missing: null when there is none. -/
def WordOf (a : BlockAllocation) : Option CertiLean.Runtime.Value → Value → Prop
  | none, word => word = .long 0
  | some v, word => a.ValueRelation v word

/-- The word of an object value is not null: it is a pointer or an odd number. -/
theorem ne_null {a : BlockAllocation} {v : CertiLean.Runtime.Value} {word : Value} (hv : v.IsObject)
    (related : a.ValueRelation v word) : word ≠ .long 0 := by
  rintro rfl
  cases v with
  | heap => exact nomatch (EmbeddedValueRelation.heap_iff.mp related).2
  | tagged n =>
    generalize same : Value.long 0 = word at related
    obtain ⟨representation, -⟩ := related
    cases representation
    injection same with same
    have odd := taggedWord_mod_two n
    rw [← same] at odd
    exact absurd odd (by decide)
  | scalar => exact hv

/-- **A write of a reference in place is a part of a call.** At every tie that says what a release
reads at a reference and that the reference is writable, the C write of the word of the new value has
its memory, returns the word of the old value, and leads to the state with the new value. -/
theorem exists_write {a : SourceAddress} {old new : Option CertiLean.Runtime.Value} {word : Value}
    {state later : CertiLean.Runtime.State} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} (keeps : KeepsReplacement fresh good) (laws : Supports fresh good .swap)
    (writes : RefOp.Writes a old new state later) (object : ∀ v, new = some v → v.IsObject)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : WithCounts 0 good allocation state memory) (related : WordOf allocation new word) :
    ∃ previous out, WordOf allocation old previous ∧
      Replace (allocation.embedding a) previous word memory out ∧
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation later out := by
  obtain ⟨o, n, found, single, payload, rfl⟩ := writes
  obtain ⟨containers, writable⟩ := laws.1 tied.2
  have held := containers a o found ⟨n, by rw [single]; rfl⟩
  have access := writable a o found (fun _ => by rw [single]; nofun) old payload
  rw [payload] at held
  obtain ⟨⟨rc, count, enc⟩, -, -⟩ := tied.1 _ _ found
  rw [single] at enc
  obtain ⟨pos, eq⟩ := enc
  obtain ⟨previous, was, load⟩ : ∃ previous, WordOf allocation old previous ∧
      memory.load .int64 (allocation.embedding a) 8 = some previous := by
    cases old with
    | none => exact ⟨_, rfl, held.2⟩
    | some v => exact held.2
  obtain ⟨out, stored⟩ := memory.store_exists_of_validAccess .int64 _ 8 word access
  have canonical : Word word := by
    cases new with
    | none => cases related; trivial
    | some v => exact EmbeddedValueRelation.canonicalFor_objectPointer related (object v rfl) _ _
  have read : out.load .int64 (allocation.embedding a) 8 = some word := by
    rw [Memory.State.load_store_same stored, Memory.decode_encode_of_canonical rfl canonical]
  have kept := Contract.ArrayHeaderKept.store stored (.inl rfl)
  have after : ContainerBlock allocation (.ref new) out (allocation.embedding a) :=
    ⟨kept.specialHeader.mpr held.1, by
      cases new with
      | none => cases related; exact read
      | some v => exact ⟨word, related, read⟩⟩
  have shape := relation.sourceWellFormed.validObjects _ _ found
  simp only [CertiLean.Runtime.HeapObject.Valid, payload] at shape
  refine ⟨previous, out, was, ⟨⟨rc, count, by omega⟩, held.1.tagRead, load, stored⟩,
    .replaceInPlace keeps.keepsWrite relation tied found rfl (fun _ _ _ => nofun)
      ⟨shape.1, shape.2.1, shape.2.2.1, ?_⟩
      ⟨Memory.State.nextBlock_store stored,
        fun _ other => Memory.State.store_agreesAt_of_ne other stored,
        kept.load .int32 (.inl (by decide)), kept.validAccess ..⟩
      (laws.2 ⟨shape.1, shape.2.1, shape.2.2.1, ?_⟩ rfl after fun _ _ => by
        rw [kept.validAccess]; exact access)⟩ <;>
  · cases new with
    | none => trivial
    | some v => exact object v rfl

/-- The rule refines the step at every tie that survives allocation, increment and a write in place
and supports this operation. -/
theorem refines {op : RefOp} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (alloc : KeepsAllocation fresh good) (inc : KeepsIncrementZero good)
    (replace : KeepsReplacement fresh good) (laws : Supports fresh good op) (step : op.Step arguments state later result) :
    RuleRefines (WithCounts 0 good) ids ((entry op).rule ghost) (presentBy op.dropped arguments)
      state later result := by
  intro _ allocation memory words relation tied reserved related
  cases op with
  | make k =>
    obtain ⟨v, args, hv, eq⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [present args] at related
    rcases related with _ | ⟨value, _ | _⟩
    obtain ⟨out, made⟩ := make_exists k memory
      (EmbeddedValueRelation.canonicalFor_objectPointer value hv _ _)
    obtain ⟨steps, pointer⟩ := StepsTo.allocate ((CountsReady.keepsAllocation 0).and alloc)
      relation tied reserved (k.valid hv) (by cases k <;> nofun) made.allocated
      ⟨.one rfl made.count made.writable,
        laws hv (value.transport (BlockAllocation.extend_extends allocation)) made⟩
    exact ⟨_, _, out, made.call, steps, pointer⟩
  | get =>
    obtain ⟨_, _, _, p, o, n, rfl, found, single, payload, taken⟩ := step
    rcases related with _ | ⟨ptr, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    have held := laws tied.2 p o found ⟨n, by rw [single]; rfl⟩
    rw [payload] at held
    obtain ⟨word, val, load⟩ := held.2
    obtain ⟨⟨rc, count, enc⟩, -, -⟩ := tied.1 _ _ found
    rw [single] at enc
    obtain ⟨pos, eq⟩ := enc
    obtain ⟨out, steps, incremented⟩ := StepsTo.exists_increment inc relation tied val taken
    exact ⟨word, _, out, ⟨_, rc, rfl, count, by omega, held.1.tagRead, load,
      incremented.runs⟩, steps, val⟩
  | swap =>
    obtain ⟨_, _, _, _, v, rfl, hv, hr, writes⟩ := step
    rcases related with _ | ⟨ptr, _ | ⟨value, _ | _⟩⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    obtain ⟨word, out, was, call, steps⟩ := exists_write replace laws writes
      (fun _ same => Option.some.inj same ▸ hv) relation tied value
    exact ⟨word, _, out, ⟨_, _, rfl, ne_null hr was, call⟩, steps, was⟩
  | take =>
    obtain ⟨_, _, _, _, rfl, hr, writes⟩ := step
    rcases related with _ | ⟨ptr, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    obtain ⟨word, out, was, call, steps⟩ := exists_write replace laws writes nofun relation tied rfl
    exact ⟨word, _, out, ⟨_, rfl, ne_null hr was, call⟩, steps, was⟩
  | put =>
    obtain ⟨_, _, _, _, v, rfl, hv, rfl, writes⟩ := step
    rcases related with _ | ⟨ptr, _ | ⟨value, _ | _⟩⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    obtain ⟨_, out, rfl, call, steps⟩ := exists_write replace laws writes
      (fun _ same => Option.some.inj same ▸ hv) relation tied value
    exact ⟨_, _, out, ⟨_, _, rfl, rfl, call⟩, steps,
      { representation := .tagged _ (by decide), allocated := trivial }⟩

/-- All calls of the table whose C function is one of `definitions` refine under the laws for the
operations that these define. -/
theorem callsRefineAt {program : CheckedProgram}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (defines : ∀ (op : RefOp) (id : Clight.Ident) (f : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some id →
      (id, .function f) ∈ definitions → f = callee op)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (alloc : KeepsAllocation fresh good) (inc : KeepsIncrementZero good)
    (replace : KeepsReplacement fresh good)
    (laws : ∀ (op : RefOp) (id : Clight.Ident) (f : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some id →
      (id, .function f) ∈ definitions → Supports fresh good op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable RefOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt RefOp.table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R (definitions := definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun op _ _ _ _ step => RefOp.Step.reads (op := op) step)
    (fun _ _ _ _ _ => id) defines closed ?_
  intro op identifier fundef named member _ _ _ _ _ step typed
  exact ((refines alloc inc replace (laws op _ _ named member) step).externalCallRunAt available
    (List.mem_map_of_mem (RefOp.mem_all op)) typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.RefCall
