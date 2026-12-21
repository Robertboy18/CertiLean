/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.Shared
import CertiLean.EndToEnd.Closing.Pack.PushStage

/-! Compose initializer executions through their released Clight memories. -/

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

/-- `addr` with `name` mapped to `a`. -/
def assign (addr : Name → SourceAddress) (name : Name) (a : SourceAddress) (n : Name) :
    SourceAddress :=
  if n = name then a else addr n

/-- Every cell of `done` holds a persistent object at `addr`, in a warm cell, and `addr` is the
static address at every static pointer of `ps`. -/
structure Done (program : CheckedProgram) (ps : Pointers) (address addr : Name → SourceAddress)
    (done : List (Name × Clight.Ident × Clight.Ident)) (reserved : Block → Prop)
    (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop where
  agree : ∀ p ∈ ps, addr p.1 = address p.1
  live : ∀ e ∈ done, s.Persistent (.heap (addr e.1))
  hot : (OnceStatics.mk done fun n => .heap (addr n)).Warm program.input reserved w m

/-- Execution from a fixed initialized world. At the boundary the static array if any, every
reserved pointer and every cell published so far (`done`) are available to the following step,
and each cell of `arrays`, published by the current run of pushes, holds an array of its
capacity with its exact layout. An opaque pointer needs only persistence and the published
slot. -/
def Prefix (program : CheckedProgram) (ps : Pointers) (cs : Cells) (empty : Option Name)
    (done : List (Name × Clight.Ident × Clight.Ident)) (arrays : List (Name × Nat))
    (path : Path) : Prop :=
  ∃ address reserved initial, Global.initialMemory program.input = some initial ∧
    path.run initial fun m => ∃ w s addr,
      Shared program ps cs address reserved initial empty w s m ∧
      Done program ps address addr done reserved w s m ∧
      ∀ e ∈ arrays, ∃ vs, Image w s m (addr e.1) e.2 vs

variable {program : CheckedProgram} {ps ptrs : Pointers} {cs : Cells} {empty : Option Name}
  {done : List (Name × Clight.Ident × Clight.Ident)} {arrays : List (Name × Nat)} {init : Input}
  {members : List Input} {path : Path} {address addr : Name → SourceAddress}
  {reserved : Block → Prop} {initial m n : Memory.State} {w u : BlockAllocation}
  {s t : CertiLean.Runtime.State}

/-- Start from the initialized world: nothing is published. -/
theorem Prefix.start (ready : ∃ address reserved initial w s,
      Shared program ps cs address reserved initial empty w s initial) :
    Prefix program ps cs empty [] [] Path.nil := by
  obtain ⟨address, reserved, initial, w, s, world⟩ := ready
  refine ⟨address, reserved, initial, world.initialized, ?_⟩
  dsimp only [Path.nil]
  exact ⟨w, s, address, world,
    ⟨fun _ _ => rfl, (fun _ h => nomatch h), OnceStatics.warm_nil _ _ _ _ _⟩, fun _ h => nomatch h⟩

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

/-- Every cell of `done` keeps its object and its warm cell across the publication of a cell
`(name, slotId, cellId)` apart from them (`apartCheck`), which publishes the persistent object
`b`: the frame of the transition keeps every other reserved global. -/
theorem Done.advance (prior : Done program ps address addr done reserved w s m)
    {slotId cellId : Clight.Ident} {name : Name} {b : SourceAddress}
    (change : Transition program reserved slotId cellId initial m n w u s t)
    (static : ∀ p ∈ ps, p.1 ≠ name) (fresh : apartCheck done (name, slotId, cellId) = true)
    (live : t.Persistent (.heap b))
    (hot : (OnceStatics.mk [(name, slotId, cellId)] fun _ => .heap b).Warm
      program.input reserved u n) :
    Done program ps address (assign addr name b) ((name, slotId, cellId) :: done)
      reserved u t n := by
  have apart : ∀ e ∈ done, e.1 ≠ name ∧ ∀ i, (i = e.2.1 ∨ i = e.2.2) → i ≠ slotId ∧ i ≠ cellId := by
    intro e mem
    have holds := List.all_eq_true.mp fresh e mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
      Bool.and_true] at holds
    refine ⟨holds.1, ?_⟩
    rintro i (rfl | rfl)
    · exact holds.2.1
    · exact holds.2.2
  have keep : ∀ e ∈ done, assign addr name b e.1 = addr e.1 := fun e mem =>
    ite_eq_right (apart e mem).1
  have self : assign addr name b name = b := ite_eq_left rfl
  refine ⟨fun p mem => (ite_eq_right (static p mem)).trans (prior.agree p mem), ?_, ?_⟩
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change t.Persistent (.heap (assign addr name b name))
      rw [self]
      exact live
    · rw [keep e mem]
      intro a eq
      obtain ⟨o, found, zero⟩ := prior.live e mem a eq
      exact ⟨o, change.objects _ _ found, zero⟩
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨slot, cell, target, hs, rs, hc, rc, one, load, related⟩ := hot _ List.mem_cons_self
      refine ⟨slot, cell, target, hs, rs, hc, rc, one, ?_, ?_⟩
      · change n.load (OnceStatics.slotChunk (.heap (assign addr name b name))) slot 0 = some target
        rw [self]
        exact load
      · change EmbeddedValueRelation u.embedding (.heap (assign addr name b name)) target
        rw [self]
        exact related
    · obtain ⟨slot, cell, target, hs, rs, hc, rc, one, load, related⟩ := prior.hot e mem
      have inject := (Global.ofProgram_symbolsDistinct program.input).injective
      have framed : ∀ i, (i = e.2.1 ∨ i = e.2.2) → ∀ c,
          (Global.ofProgram program.input).findSymbol i = some c → reserved c → m.AgreesAt n c :=
        fun i side c sym rc => change.frame c rc i sym
          (fun eq => ((apart e mem).2 i side).1 (inject _ _ _ sym eq))
          (fun eq => ((apart e mem).2 i side).2 (inject _ _ _ sym eq))
      refine ⟨slot, cell, target, hs, rs, hc, rc, ?_, ?_, ?_⟩
      · rw [← (framed _ (.inr rfl) cell hc rc).load]
        exact one
      · change n.load (OnceStatics.slotChunk (.heap (assign addr name b e.1))) slot 0 = some target
        rw [keep e mem, ← (framed _ (.inl rfl) slot hs rs).load]
        exact load
      · change EmbeddedValueRelation u.embedding (.heap (assign addr name b e.1)) target
        rw [keep e mem]
        exact related.transport change.extendsWorld

/-- Every consumed cell published earlier holds a persistent object present in the heap. -/
theorem Done.present (prior : Done program ps address addr done reserved w s m) {consumed : Cells}
    (earlier : consumedCheck consumed done = true) :
    ∀ e ∈ consumed, s.Persistent (.heap (addr e.1)) ∧ PresentValue s (.heap (addr e.1)) := by
  intro e mem
  have live := prior.live _ (of_consumedCheck earlier e mem).1
  obtain ⟨o, found, _⟩ := live _ rfl
  exact ⟨live, Option.isSome_iff_exists.mpr ⟨o, found⟩⟩

/-- Every consumed cell published earlier is warm. -/
theorem Done.warm (prior : Done program ps address addr done reserved w s m) {consumed : Cells}
    (earlier : consumedCheck consumed done = true) :
    (OnceStatics.mk (consumed.map fun e => (e.1, e.2.2)) fun n => .heap (addr n)).Warm
      program.input reserved w m := by
  intro entry mem
  obtain ⟨e, h, rfl⟩ := List.mem_map.mp mem
  exact prior.hot _ (of_consumedCheck earlier e h).1

/-- An initializer can consume any list of earlier published cells (`consumed`) and the static
pointers of `ptrs`, even arrays whose elements alias earlier static objects, and publishes one
fresh object. It ends the run of pushes. -/
theorem Prefix.pack {input : Input} {read : input.ObjectColdRead} {consumed : Cells}
    (priorRun : Prefix program ps cs empty done arrays path)
    (same : input.program = program)
    (stage : Fresh input init read members ptrs consumed)
    (slot : read.entry ∈ cs) (sub : ∀ p ∈ ptrs, p ∈ ps)
    (earlier : consumedCheck consumed done = true)
    (fresh : apartCheck done (read.name, read.slot, read.cell) = true)
    (checked : Input.tableObjectsCheck members ptrs = true) :
    Prefix program ps cs empty ((read.name, read.slot, read.cell) :: done) []
      (path.thenRun read (dispatcher input.program)) := by
  subst same
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, -⟩
  have args := world.toWorld.inputs (members := members) (cs := consumed) (read := read)
    slot sub checked (fun n => .heap (addr n)) (fun p h => by rw [prior.agree p (sub p h)])
    (fun e h => .heap _ _ (of_consumedCheck earlier e h).2) (prior.present earlier) (prior.warm earlier)
  have next := stage.2 _ _ _ _ _ _ initialized world.access args
  refine (Path.one read (dispatcher input.program)).mono next ?_
  rintro n ⟨u, t, b, rel, counts, live, change, hot, all, valid⟩
  exact ⟨u, t, assign addr read.name b, world.advance slot change valid rel counts (all stage.1),
    prior.advance change (fun p h => (world.separate _ slot p h).1) fresh live hot,
    fun _ h => nomatch h⟩

end CertiLean.EndToEnd.Closing.Pack
