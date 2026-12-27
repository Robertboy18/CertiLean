/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Assign
public import CertiLean.EndToEnd.Closing.Pack.Shared
public import CertiLean.Tactic.Closing.Pack.PushStage

/-! Compose initializer executions through their released Clight memories. -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Contract CertiLean.Source.Ownership.Invariant

/-- A sequence of actual publication runs with a postcondition on its
last memory. Each step still quantifies over every Clight caller frame. -/
structure Path where
  run : Memory.State → (Memory.State → Prop) → Prop
  mono : ∀ {m p q}, run m p → (∀ n, p n → q n) → run m q

variable {input : Input}

/-- The empty path, which ends at the memory it starts from. -/
def Path.nil : Path where
  run m q := q m
  mono run next := next _ run

/-- Lift one checked initializer and its publication trace to a path. -/
def Path.one (read : input.ObjectColdRead) (r : Concrete.Runtime.Interface) : Path where
  run := Publication.Run input.program r read
  mono := by
    intro m p q run next caller locals temps k dst
    obtain ⟨x, later, traces, released, steps, stores, h⟩ := run caller locals temps k dst
    exact ⟨x, later, traces, released, steps, stores, next released h⟩

/-- Append a stage, passing the actual released memory into its call. -/
def Path.thenRun (path : Path) (read : input.ObjectColdRead)
    (r : Concrete.Runtime.Interface) : Path where
  run m q := path.run m fun n => Publication.Run input.program r read n q
  mono := fun run next => path.mono run fun _ h => (Path.one read r).mono h next

/-- Append the assignment of the global `id` by the module initializer. -/
def Path.thenAssign (path : Path) (program : CheckedProgram) (r : Concrete.Runtime.Interface)
    (function : Clight.Function) (id : Clight.Ident) : Path where
  run m q := path.run m fun n => AssignRun program r function id n q
  mono := fun run next => path.mono run fun _ h caller locals temps k dst =>
    have ⟨x, later, traces, marked, steps, stores, holds⟩ := h caller locals temps k dst
    ⟨x, later, traces, marked, steps, stores, next marked holds⟩

/-- `addr` with `name` mapped to `a`. -/
def assign (addr : Name → SourceAddress) (name : Name) (a : SourceAddress) (n : Name) :
    SourceAddress :=
  if n = name then a else addr n

/-- Every cell of `done` holds a persistent object at `addr`, in a warm cell, every global of
`globals` is placed at a persistent object at `addr`, and `addr` is the static address at every
static pointer of `ps`. -/
structure Done (program : CheckedProgram) (ps : Pointers) (address addr : Name → SourceAddress)
    (done : List (Name × Clight.Ident × Clight.Ident)) (globals : Pointers)
    (reserved : Block → Prop) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop where
  agree : ∀ p ∈ ps, addr p.1 = address p.1
  live : ∀ e ∈ done, s.Persistent (.heap (addr e.1))
  hot : (OnceStatics.mk done fun n => .heap (addr n)).Warm program.input reserved w m
  root : ∀ g ∈ globals, s.Persistent (.heap (addr g.1))
  placed : (StaticValues.mk globals fun n => .heap (addr n)).Placed program.input reserved w m

/-- The IR type of an object, the type of the entry of an assigned global in a table of cells. -/
def globalType : Expr := .const `object []

/-- The entries of the assigned globals, each with its one identifier twice, as `apartCheck`
reads the entries of cells. -/
def entries (globals : Pointers) : List (Name × Clight.Ident × Clight.Ident) :=
  globals.map fun g => (g.1, g.2, g.2)

/-- Execution from a fixed initialized world. At the boundary the static array if any, every
reserved pointer, every cell published so far (`done`) and every global assigned so far
(`globals`) are available to the following step, and each cell of `arrays`, published by the
current run of pushes, holds an array of its size and its capacity with its exact layout. An
opaque pointer needs only persistence and the published slot. -/
def Prefix (program : CheckedProgram) (ps : Pointers) (cs : Cells) (empty : Option Name)
    (done : List (Name × Clight.Ident × Clight.Ident)) (globals : Pointers)
    (arrays : List (Name × Nat × Nat)) (path : Path) : Prop :=
  ∃ address reserved initial, Global.initialMemory program.input = some initial ∧
    path.run initial fun m => ∃ w s addr,
      Shared program ps cs address reserved initial empty w s m ∧
      Done program ps address addr done globals reserved w s m ∧
      ∀ e ∈ arrays, ∃ vs, vs.length = e.2.1 ∧ Image w s m (addr e.1) e.2.2 vs

variable {program : CheckedProgram} {ps ptrs globals : Pointers} {cs : Cells} {empty : Option Name}
  {done : List (Name × Clight.Ident × Clight.Ident)} {arrays : List (Name × Nat × Nat)}
  {init : Input} {members : List Input} {path : Path} {address addr : Name → SourceAddress}
  {reserved : Block → Prop} {initial m n : Memory.State} {w u : BlockAllocation}
  {s t : CertiLean.Runtime.State}

/-- Start from the initialized world: nothing is published. -/
theorem Prefix.start (ready : ∃ address reserved initial w s,
      Shared program ps cs address reserved initial empty w s initial) :
    Prefix program ps cs empty [] [] [] Path.nil := by
  obtain ⟨address, reserved, initial, w, s, world⟩ := ready
  refine ⟨address, reserved, initial, world.initialized, ?_⟩
  dsimp only [Path.nil]
  exact ⟨w, s, address, world,
    ⟨fun _ _ => rfl, (fun _ h => nomatch h), OnceStatics.warm_nil _ _ _ _ _,
      (fun _ h => nomatch h), fun _ h => nomatch h⟩, fun _ h => nomatch h⟩

/-- A cell checked apart from the published cells: its name and its slot and cell identifiers
differ from those of every cell of `done`. -/
def apartCheck (done : List (Name × Clight.Ident × Clight.Ident))
    (e : Name × Clight.Ident × Clight.Ident) : Bool :=
  done.all fun d => decide (d.1 ≠ e.1) && [d.2.1, d.2.2].all fun i =>
    decide (i ≠ e.2.1) && decide (i ≠ e.2.2)

/-- Whether an emitted type is the Lean object pointer. -/
def isObjectPointer : Option Surface.CType → Bool
  | some .leanObjectPointer => true
  | _ => false

/-- Every cell of `consumed` was published at an earlier stage (`done`) and has the IR type of an
object. -/
def consumedCheck (consumed : Cells) (done : List (Name × Clight.Ident × Clight.Ident)) : Bool :=
  consumed.all fun e => done.any (fun d => decide ((e.1, e.2.2) = d)) &&
    isObjectPointer (Direct.ofImpureType? e.2.1)

/-- A `true` `consumedCheck` means that every consumed cell is in `done` and has the IR type of an
object. -/
theorem of_consumedCheck {consumed : Cells} {done : List (Name × Clight.Ident × Clight.Ident)}
    (checked : consumedCheck consumed done = true) :
    ∀ e ∈ consumed, (e.1, e.2.2) ∈ done ∧ Direct.ofImpureType e.2.1 = .ok .leanObjectPointer := by
  intro e mem
  have holds := List.all_eq_true.mp checked e mem
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at holds
  obtain ⟨⟨d, found, eq⟩, typed⟩ := holds
  refine ⟨eq ▸ found, ?_⟩
  unfold isObjectPointer at typed
  unfold Direct.ofImpureType
  split at typed
  · rename_i h
    rw [h]
    rfl
  · contradiction

/-- Every published cell and every assigned global keeps its object across a stage that writes the
globals `slotId` and `cellId` of another name (`apartCheck`), whatever object `b` that name
receives: the frame of the transition keeps every other reserved global. -/
theorem Done.keep (prior : Done program ps address addr done globals reserved w s m)
    {slotId cellId : Clight.Ident} {name : Name} (b : SourceAddress)
    (change : Transition program reserved slotId cellId initial m n w u s t)
    (static : ∀ p ∈ ps, p.1 ≠ name)
    (fresh : apartCheck (done ++ entries globals) (name, slotId, cellId) = true) :
    Done program ps address (assign addr name b) done globals reserved u t n := by
  have apart : ∀ e ∈ done ++ entries globals,
      e.1 ≠ name ∧ ∀ i, (i = e.2.1 ∨ i = e.2.2) → i ≠ slotId ∧ i ≠ cellId := by
    intro e mem
    have holds := List.all_eq_true.mp fresh e mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
      Bool.and_true] at holds
    refine ⟨holds.1, ?_⟩
    rintro i (rfl | rfl)
    · exact holds.2.1
    · exact holds.2.2
  have keep : ∀ e ∈ done ++ entries globals, assign addr name b e.1 = addr e.1 := fun e mem =>
    ite_eq_right (apart e mem).1
  have inject := (Global.ofProgram_symbolsDistinct program.input).injective
  have framed : ∀ e ∈ done ++ entries globals, ∀ i, (i = e.2.1 ∨ i = e.2.2) → ∀ c,
      (Global.ofProgram program.input).findSymbol i = some c → reserved c → m.AgreesAt n c :=
    fun e mem i side c sym rc => change.frame c rc i sym
      (fun eq => ((apart e mem).2 i side).1 (inject _ _ _ sym eq))
      (fun eq => ((apart e mem).2 i side).2 (inject _ _ _ sym eq))
  have alive : ∀ a, s.Persistent (.heap a) → t.Persistent (.heap a) := by
    intro a live x eq
    obtain ⟨o, found, zero⟩ := live x eq
    exact ⟨o, change.objects _ _ found, zero⟩
  have inCells : ∀ e ∈ done, e ∈ done ++ entries globals := fun _ => List.mem_append_left _
  have inGlobals : ∀ g ∈ globals, (g.1, g.2, g.2) ∈ done ++ entries globals := fun g mem =>
    List.mem_append_right _
      (List.mem_map_of_mem (f := fun g : Name × Clight.Ident => (g.1, g.2, g.2)) mem)
  refine ⟨fun p mem => (ite_eq_right (static p mem)).trans (prior.agree p mem), ?_, ?_, ?_, ?_⟩
  · intro e mem
    rw [keep e (inCells e mem)]
    exact alive _ (prior.live e mem)
  · intro e mem
    obtain ⟨slot, cell, target, hs, rs, hc, rc, one, load, related⟩ := prior.hot e mem
    refine ⟨slot, cell, target, hs, rs, hc, rc, ?_, ?_, ?_⟩
    · rw [← (framed _ (inCells e mem) _ (.inr rfl) cell hc rc).load]
      exact one
    · change n.load (OnceStatics.slotChunk (.heap (assign addr name b e.1))) slot 0 = some target
      rw [keep e (inCells e mem), ← (framed _ (inCells e mem) _ (.inl rfl) slot hs rs).load]
      exact load
    · change EmbeddedValueRelation u.embedding (.heap (assign addr name b e.1)) target
      rw [keep e (inCells e mem)]
      exact related.transport change.extendsWorld
  · intro g mem
    rw [show assign addr name b g.1 = addr g.1 from keep _ (inGlobals g mem)]
    exact alive _ (prior.root g mem)
  · intro g mem
    obtain ⟨block, word, sym, rb, _, load, related⟩ := prior.placed g mem
    refine ⟨block, word, sym, rb, trivial, ?_, ?_⟩
    · rw [← (framed _ (inGlobals g mem) _ (.inl rfl) block sym rb).load]
      exact load
    · change u.ValueRelation (.heap (assign addr name b g.1)) word
      rw [show assign addr name b g.1 = addr g.1 from keep _ (inGlobals g mem)]
      exact related.transport change.extendsWorld

/-- The publication of a cell apart from the earlier ones adds it to them. -/
theorem Done.advance (prior : Done program ps address addr done globals reserved w s m)
    {slotId cellId : Clight.Ident} {name : Name} {b : SourceAddress}
    (change : Transition program reserved slotId cellId initial m n w u s t)
    (static : ∀ p ∈ ps, p.1 ≠ name)
    (fresh : apartCheck (done ++ entries globals) (name, slotId, cellId) = true)
    (live : t.Persistent (.heap b))
    (hot : (OnceStatics.mk [(name, slotId, cellId)] fun _ => .heap b).Warm
      program.input reserved u n) :
    Done program ps address (assign addr name b) ((name, slotId, cellId) :: done) globals
      reserved u t n := by
  have kept := prior.keep b change static fresh
  have self : assign addr name b name = b := ite_eq_left rfl
  refine ⟨kept.agree, ?_, ?_, kept.root, kept.placed⟩
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change t.Persistent (.heap (assign addr name b name))
      rw [self]
      exact live
    · exact kept.live e mem
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨slot, cell, target, hs, rs, hc, rc, one, load, related⟩ := hot _ List.mem_cons_self
      refine ⟨slot, cell, target, hs, rs, hc, rc, one, load, ?_⟩
      change EmbeddedValueRelation u.embedding (.heap (assign addr name b name)) target
      rw [self]
      exact related
    · exact kept.hot e mem

/-- The assignment of a global apart from the earlier ones adds it to them. -/
theorem Done.global (prior : Done program ps address addr done globals reserved w s m)
    {id : Clight.Ident} {name : Name} {b : SourceAddress}
    (change : Transition program reserved id id initial m n w u s t)
    (static : ∀ p ∈ ps, p.1 ≠ name)
    (fresh : apartCheck (done ++ entries globals) (name, id, id) = true)
    (live : t.Persistent (.heap b))
    (placed : (StaticValues.mk [(name, id)] fun _ => .heap b).Placed program.input reserved u n) :
    Done program ps address (assign addr name b) done ((name, id) :: globals)
      reserved u t n := by
  have kept := prior.keep b change static fresh
  have self : assign addr name b name = b := ite_eq_left rfl
  refine ⟨kept.agree, kept.live, kept.hot, ?_, ?_⟩
  · intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change t.Persistent (.heap (assign addr name b name))
      rw [self]
      exact live
    · exact kept.root g mem
  · intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨block, word, sym, rb, _, load, related⟩ := placed _ List.mem_cons_self
      refine ⟨block, word, sym, rb, trivial, load, ?_⟩
      change u.ValueRelation (.heap (assign addr name b name)) word
      rw [self]
      exact related
    · exact kept.placed g mem

/-- Every consumed cell published earlier holds a persistent object present in the heap. -/
theorem Done.present (prior : Done program ps address addr done globals reserved w s m)
    {consumed : Cells} (earlier : consumedCheck consumed done = true) :
    ∀ e ∈ consumed, s.Persistent (.heap (addr e.1)) ∧ PresentValue s (.heap (addr e.1)) := by
  intro e mem
  have live := prior.live _ (of_consumedCheck earlier e mem).1
  obtain ⟨o, found, _⟩ := live _ rfl
  exact ⟨live, Option.isSome_iff_exists.mpr ⟨o, found⟩⟩

/-- Every consumed cell published earlier is warm. -/
theorem Done.warm (prior : Done program ps address addr done globals reserved w s m)
    {consumed : Cells} (earlier : consumedCheck consumed done = true) :
    (OnceStatics.mk (consumed.map fun e => (e.1, e.2.2)) fun n => .heap (addr n)).Warm
      program.input reserved w m := by
  intro entry mem
  obtain ⟨e, h, rfl⟩ := List.mem_map.mp mem
  exact prior.hot _ (of_consumedCheck earlier e h).1

/-- The caller world of an initializer that reads earlier published cells (`consumed`), static
pointers and earlier assigned globals (`ptrs`). -/
theorem Done.inputs (prior : Done program ps address addr done globals reserved w s m)
    (world : World program ps cs address reserved initial w s m) {consumed : Cells}
    (sub : ∀ p ∈ ptrs, p ∈ ps ++ globals)
    (checked : Input.tableObjectsCheck members ptrs = true)
    (earlier : consumedCheck consumed done = true) :
    TableInputs program members ptrs consumed (fun n => .heap (addr n)) reserved w s m := by
  have present : ∀ a, s.Persistent (.heap a) →
      s.Persistent (.heap a) ∧ PresentValue s (.heap a) := fun a live =>
    have ⟨o, found, _⟩ := live _ rfl
    ⟨live, Option.isSome_iff_exists.mpr ⟨o, found⟩⟩
  refine world.tables checked ?_ (fun e h => .heap _ _ (of_consumedCheck earlier e h).2) ?_ ?_
  · intro p mem
    rcases List.mem_append.mp (sub p mem) with static | assigned
    · have held := GroundStatics.placed_iff.mp world.placed p static
      dsimp only
      rw [prior.agree p static]
      exact held
    · exact prior.placed p assigned
  · intro name found
    rcases List.mem_append.mp found with left | right
    · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp left
      rcases List.mem_append.mp (sub p mem) with static | assigned
      · obtain ⟨o, eq⟩ := world.roots p static
        rw [prior.agree p static]
        exact present _ fun a e => by cases e; exact ⟨o, eq, world.persistent _ _ eq⟩
      · exact present _ (prior.root p assigned)
    · obtain ⟨e, mem, rfl⟩ := List.mem_map.mp right
      exact prior.present earlier e mem
  · exact prior.warm earlier

/-- An initializer can consume any list of earlier published cells (`consumed`) and the static
pointers and assigned globals of `ptrs`, even arrays whose elements alias earlier static objects, and publishes one
fresh object. It ends the run of pushes. -/
theorem Prefix.pack {input : Input} {read : input.ObjectColdRead} {consumed : Cells}
    (priorRun : Prefix program ps cs empty done globals arrays path)
    (same : input.program = program)
    (stage : Fresh input init read members ptrs consumed)
    (slot : read.entry ∈ cs) (sub : ∀ p ∈ ptrs, p ∈ ps ++ globals)
    (earlier : consumedCheck consumed done = true)
    (fresh : apartCheck (done ++ entries globals) (read.name, read.slot, read.cell) = true)
    (checked : Input.tableObjectsCheck members ptrs = true) :
    Prefix program ps cs empty ((read.name, read.slot, read.cell) :: done) globals []
      (path.thenRun read (dispatcher input.program)) := by
  subst same
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, -⟩
  have slots := world.toWorld.slots slot
  have args := And.intro slots.1 (And.intro slots.2
    (prior.inputs world.toWorld (members := members) sub checked earlier))
  have next := stage.2 _ _ _ _ _ _ initialized world.access args
  refine (Path.one read (dispatcher input.program)).mono next ?_
  rintro n ⟨u, t, b, rel, counts, live, change, hot, all, valid⟩
  exact ⟨u, t, assign addr read.name b, world.advance slot change valid rel counts (all stage.1),
    prior.advance change (fun p h => (world.separate _ slot p h).1) fresh live hot,
    fun _ h => nomatch h⟩

/-- The module initializer assigns a global from an initializer that reads earlier published
cells, static pointers and earlier assigned globals. It ends the run of pushes. -/
theorem Prefix.global {consumed : Cells} {name : Name} {type : Expr} {id : Clight.Ident}
    (priorRun : Prefix program ps cs empty done globals arrays path)
    (same : init.program = program)
    (slot : (name, type, id, id) ∈ cs) (sub : ∀ p ∈ ptrs, p ∈ ps ++ globals)
    (earlier : consumedCheck consumed done = true)
    (fresh : apartCheck (done ++ entries globals) (name, id, id) = true)
    (checked : Input.tableObjectsCheck members ptrs = true)
    (stage : Assigns init members ptrs consumed id) :
    Prefix program ps cs empty done ((name, id) :: globals) []
      (path.thenAssign init.program (dispatcher init.program) init.function id) := by
  subst same
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, -⟩
  intro caller locals temps k dst
  obtain ⟨x, later, traces, n, steps, stores, u, t, b, rel, counts, live, change, placed, all,
      valid⟩ :=
    (prior.inputs world.toWorld (members := members) sub checked earlier).assign name stage
      initialized world.access (world.toWorld.slots slot).1 caller locals temps k dst
  exact ⟨x, later, traces, n, steps, stores, u, t, assign addr name b,
    world.advance slot change valid rel counts all,
    prior.global change (fun p h => (world.separate _ slot p h).1) fresh live placed,
    fun _ h => nomatch h⟩

end CertiLean.EndToEnd.Closing.Pack
