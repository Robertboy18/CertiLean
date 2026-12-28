/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Ref
public import CertiLean.Simulation.Concrete.Body.RefCheck
public import CertiLean.Simulation.Concrete.Call.TableCalls
public import CertiLean.Tactic.Certify.Array.WriteCall
public import CertiLean.Tactic.Certify.InPlaceCall
public import CertiLean.Tactic.Certify.ReadyReleases
public import CertiLean.Tactic.Certify.Route.Share

/-!
# Cell allocation, reference reads and reference writes at a counted tie

`exists_write`: at every tie that says what a release reads at a reference and that the reference can
be written, a write of the reference in place has its call, and the tie holds after it. `swap`, `take`
and `put` are the cases with a value or null before and after. A shared reference shares the value that it
takes, which has its run on the memory by `exists_takes`.

`refines` is about the step of the calling thread alone. The changes of other threads before and after it are
added for all tables at once (`TableCallsRefineAt.beside`).
-/

@[expose] public section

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

/-- Making an object needs no switch. A call that reads or writes a reference is one at which other threads act
(`RouteNeeds.survives`). By itself it uses the container invariant of the release loop (`drops`), the right to
write the reference (`cells`), and what sharing a value reads (`drops` and `tasks`). -/
def has (need : RouteConfig) (op : RefOp) : Bool :=
  !op.accesses || need.survives

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- **References can be written at the tie**: it says what a release reads at a reference with a count and that its
value can be written, and the reference has the facts of a new object with every other value. -/
def Writable (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  (∀ {a s m}, good a s m → ContainersHeld a s m ∧ RefsWritable a s m) ∧
    ∀ {a : BlockAllocation} {o : CertiLean.Runtime.HeapObject} {value m block},
      o.Valid CertiLean.RuntimeLimits.lean64 → o.payload = .ref value →
        ContainerBlock a o.payload m block → RefWrites o.payload m block → fresh a o m block

/-- The facts about the tie needed by one operation. -/
def Supports (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : RefOp → Prop
  | .token => True
  | .make k => ∀ ⦃a : BlockAllocation⦄ ⦃m out v word⦄, v.IsObject → a.ValueRelation v word →
      Made k word m out → fresh a (k.object v) out m.nextBlock
  | .get => ∀ {a s m}, good a s m → ContainersHeld a s m
  | .take => Writable fresh good
  | .swap | .put => Writable fresh good ∧ SharesObjects (WithCounts 0 good)

/-- The release tie has the words of a reference, and the switch `cells` the right to write them. -/
theorem writable {need : RouteConfig} {code : Name → Value} {strings : Prop} {base : BlockAllocation}
    (drops : need.drops = true) (cells : need.cells = true) :
    Writable (fun a o m p => RouteTie.Fresh need code strings ghost a o m p true)
      (RouteTie need code strings ghost base) :=
  ⟨fun held => ⟨(held.released drops).2, held.cellWrites cells⟩,
    fun valid payload held writes => .cell valid (by rw [payload]; rfl) held writes
      fun _ _ thunk => nomatch payload.symm.trans thunk⟩

/-- The release tie already relates the two nullable words of a thunk and
the non-null word of a reference. -/
theorem supports {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {base : BlockAllocation} {op : RefOp} (framed : ghost.Framed) (on : has need op = true) :
    Supports (fun a o m p => RouteTie.Fresh need code strings ghost.headed a o m p true)
      (RouteTie need code strings ghost.headed base) op := by
  cases op with
  | token => trivial
  | get => exact fun held => (held.released (RouteNeeds.survives_iff.mp on).1).2
  | take =>
    obtain ⟨drops, -, cells⟩ := RouteNeeds.survives_iff.mp on
    exact writable drops cells
  | swap | put =>
    obtain ⟨drops, tasks, cells⟩ := RouteNeeds.survives_iff.mp on
    exact ⟨writable drops cells, RouteTie.sharesObjects framed drops tasks⟩
  | make k =>
    intro a m out v word hv rel made
    have valid := k.valid hv
    cases k with
    | delayed =>
      exact .cell valid (children := [v]) rfl
        ⟨made.held, made.value, word, rel, made.tail (by decide)⟩ nofun
        fun _ _ _ => ⟨made.written, made.tailWritten (by decide)⟩
    | forced =>
      exact .cell valid (children := [v]) rfl
        ⟨made.held, ⟨word, rel, made.value⟩, made.tail (by decide)⟩ nofun
        fun _ _ _ => ⟨made.written, made.tailWritten (by decide)⟩
    | ref =>
      exact .cell valid (children := [v]) rfl ⟨made.held, word, rel, made.value⟩
        fun _ _ => made.written
    | finished =>
      exact {
        released := fun _ =>
          ReleasedObjects.Fresh.withContainers (containers := false) (.of_children_eq_none rfl)
        others := fun _ _ inside => ⟨inside, by change 252 < UInt32.size; decide, made.held.tagRead⟩
        tasks := fun _ _ => ⟨made.held, ⟨word, rel, made.value⟩, made.tail (by decide)⟩ }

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
    (related : a.ValueRelation v word) : word ≠ .long 0 :=
  related.representation.ne_null hv

/-- Write a represented value into a writable reference slot, preserving its
header and write permission. The caller supplies the slot separately from the
count, so this proof covers both counted and persistent receivers. -/
theorem exists_write_at {a : SourceAddress} {o : CertiLean.Runtime.HeapObject}
    {old new : Option CertiLean.Runtime.Value} {word : Value} {state : CertiLean.Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (keeps : KeepsReplacement fresh good) (laws : Writable fresh good)
    (found : state.heap a = some o)
    (held : ContainerBlock allocation (.ref old) memory (allocation.embedding a))
    (access : memory.validAccess .int64 (allocation.embedding a) 8 .writable = true)
    (payload : o.payload = .ref old) (object : ∀ v, new = some v → v.IsObject)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : WithCounts 0 good allocation state memory) (related : WordOf allocation new word) :
    ∃ previous out, WordOf allocation old previous ∧
      Replace (allocation.embedding a) previous word memory out ∧
      ContainerBlock allocation (.ref new) out (allocation.embedding a) ∧
      out.validAccess .int64 (allocation.embedding a) 8 .writable = true ∧
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation
        (state.replaceObject a { o with payload := .ref new }) out := by
  obtain ⟨⟨rc, count, -⟩, -, -⟩ := tied.1 _ _ found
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
  refine ⟨previous, out, was, ⟨⟨⟨rc, count⟩, held.1.tagRead, load⟩, stored⟩,
    after, by rw [kept.validAccess]; exact access,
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

/-- **A write of a reference in place is a part of a call**, at a count of one thread and at a shared one. At
every tie that says what a release reads at a reference and that the reference is writable, the C write of the
word of the new value has its memory, returns the word of the old value, and leads to the state with the new
value. -/
theorem exists_write {a : SourceAddress} {o : CertiLean.Runtime.HeapObject}
    {old new : Option CertiLean.Runtime.Value} {word : Value} {state : CertiLean.Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (keeps : KeepsReplacement fresh good) (laws : Writable fresh good)
    (found : state.heap a = some o) (counted : ∃ n, o.header.references.count? = some n)
    (payload : o.payload = .ref old) (object : ∀ v, new = some v → v.IsObject)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : WithCounts 0 good allocation state memory) (related : WordOf allocation new word) :
    ∃ previous out, WordOf allocation old previous ∧
      Replace (allocation.embedding a) previous word memory out ∧
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation
        (state.replaceObject a { o with payload := .ref new }) out := by
  obtain ⟨containers, writable⟩ := laws.1 tied.2
  have held := containers a o found counted
  have access := writable a o found (fun _ none => by
    obtain ⟨_, counted⟩ := counted
    rw [none] at counted
    cases counted) old payload
  rw [payload] at held
  obtain ⟨previous, out, was, call, -, -, steps⟩ :=
    exists_write_at keeps laws found held access payload object relation tied related
  exact ⟨previous, out, was, call, steps⟩

/-- **What a reference does to a value before it takes it has its run on the memory**: nothing at a count of one
thread, and the loop that shares the value at a shared one. -/
theorem exists_takes {a : SourceAddress} {v : CertiLean.Runtime.Value} {word : Value}
    {state taken : CertiLean.Runtime.State} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} (shares : SharesObjects (WithCounts 0 good))
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : WithCounts 0 good allocation state memory) (related : allocation.ValueRelation v word)
    (takes : RefOp.Takes a v state taken) :
    ∃ mid, Takes (allocation.embedding a) word memory mid ∧
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation taken mid := by
  obtain ⟨_, found, ⟨⟨_, single⟩, rfl⟩ | ⟨⟨_, many⟩, run⟩⟩ := takes
  · obtain ⟨⟨rc, count, encodes⟩, -, -⟩ := tied.1 _ _ found
    rw [single] at encodes
    obtain ⟨positive, eq⟩ := encodes
    exact ⟨memory, ⟨rc, count, .inl ⟨by omega, rfl⟩⟩, .refl relation tied⟩
  · obtain ⟨⟨rc, count, encodes⟩, -, -⟩ := tied.1 _ _ found
    rw [many] at encodes
    obtain ⟨positive, -, eq⟩ := encodes
    obtain ⟨mid, marked, steps⟩ := shares relation tied (.cons related .nil) run
    exact ⟨mid, ⟨rc, count, .inr ⟨by omega, marked⟩⟩, steps⟩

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
  | token =>
    obtain ⟨_, n, rfl, -, rfl, rfl⟩ := step
    rcases related with _ | ⟨value, _ | _⟩
    cases value.representation with
    | tagged =>
      exact ⟨_, _, memory, token_tagged n memory, .refl relation tied,
        { representation := .tagged _ (by decide), allocated := trivial }⟩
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
    obtain ⟨_, _, _, p, o, n, rfl, found, counted, payload, taken⟩ := step
    rcases related with _ | ⟨ptr, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    have held := laws tied.2 p o found ⟨n, counted⟩
    rw [payload] at held
    obtain ⟨word, val, load⟩ := held.2
    obtain ⟨⟨rc, count, -⟩, -, -⟩ := tied.1 _ _ found
    obtain ⟨out, steps, incremented⟩ := StepsTo.exists_increment inc relation tied val taken
    exact ⟨word, _, out, ⟨_, rfl, ⟨⟨rc, count⟩, held.1.tagRead, load⟩, incremented.runs⟩, steps, val⟩
  | swap =>
    obtain ⟨_, _, _, _, v, _, rfl, hv, hr, takes, o, n, found, counted, payload, rfl⟩ := step
    rcases related with _ | ⟨ptr, _ | ⟨value, _ | _⟩⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    obtain ⟨mid, taken, first⟩ := exists_takes laws.2 relation tied value takes
    obtain ⟨word, out, was, call, steps⟩ := exists_write replace laws.1 found ⟨n, counted⟩ payload
      (fun _ same => Option.some.inj same ▸ hv) first.relation first.tied value
    exact ⟨word, _, out, ⟨_, _, mid, rfl, ne_null hr was, taken, call⟩, first.trans steps, was⟩
  | take =>
    obtain ⟨_, _, _, _, rfl, hr, o, n, found, counted, payload, rfl⟩ := step
    rcases related with _ | ⟨ptr, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    obtain ⟨word, out, was, call, steps⟩ := exists_write (new := none) replace laws found
      ⟨n, counted⟩ payload nofun relation tied rfl
    exact ⟨word, _, out, ⟨_, rfl, ne_null hr was, call⟩, steps, was⟩
  | put =>
    obtain ⟨_, _, _, _, v, _, rfl, hv, rfl, takes, o, n, found, counted, payload, rfl⟩ := step
    rcases related with _ | ⟨ptr, _ | ⟨value, _ | _⟩⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    obtain ⟨mid, taken, first⟩ := exists_takes laws.2 relation tied value takes
    obtain ⟨_, out, rfl, call, steps⟩ := exists_write replace laws.1 found ⟨n, counted⟩ payload
      (fun _ same => Option.some.inj same ▸ hv) first.relation first.tied value
    exact ⟨_, _, out, ⟨_, _, mid, rfl, rfl, taken, call⟩, first.trans steps,
      { representation := .tagged _ (by decide), allocated := trivial }⟩

end CertiLean.Tactic.Certify.RefCall
