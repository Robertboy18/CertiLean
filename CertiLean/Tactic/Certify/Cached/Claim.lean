/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.OrderedRuns
public import CertiLean.Tactic.Certify.Cached.Publication

/-! # A closed Lean value from the initializer replay and the warm getter -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open CertiLean.Runtime (State)

/-- Data of the checked initializer replay, including the installed static pointers. -/
structure Replay where
  plan : StaticPlan
  items : List Surface.ExternalItem
  names : List (Name × String)
  units : List CellUnit
  fuel : Nat

/-- Retain the actual table and state of the replay checked by `fromPlan`. -/
noncomputable def Replay.run (p : Replay) : Option ((Name → SourceValue) × CellReplay.Cached) :=
  CellReplay.run p.fuel (p.names.map Prod.fst) (p.plan.value p.items p.names)
    (CellReplay.Cached.ofState p.plan.replayState) p.units

variable {input : Closing.Input} {r : input.ObjectColdRead} {p : Replay}
  {A : Type} {d : Decoder A} {x : A}

/-- The only source equation checked by reduction. It includes graph validity
and reads every observed field of the object at the reader's own name. -/
noncomputable def Replay.decodeAt (p : Replay) (extended : Bool)
    (view : State → SourceValue → View)
    (n : Name) (d : Decoder A) :
    Option A := do
  let (value, final) ← p.run
  let .heap i := value n | none
  if i < final.view.next ∧ Graph.rooted extended final.view i = true then
    d.run (view final.view (.heap i))
  else none

/-- Read the object designated by this once cell. -/
noncomputable def Replay.decode (p : Replay) (r : input.ObjectColdRead) (d : Decoder A) :
    Option A := p.decodeAt false source r.name d

/-- Caller domain independent of the claimed Lean result. The slot holds
the object from the successful ordered replay in the caller's embedding. -/
def Warm (p : Replay) (r : input.ObjectColdRead) (m : Memory.State) : Prop :=
  ∃ value final i, p.run = some (value, final) ∧ value r.name = .heap i ∧
    Ready r final.view i m

/-- A source run for this cell, decoding to the original Lean value, and an
actual placement and publication witness for the same run. -/
def ReadbackAt (view : State → SourceValue → View) (p : Replay) (r : input.ObjectColdRead) (d : Decoder A) (x : A) : Prop :=
  (r.name, r.declaration.type, r.slot, r.cell) ∈ p.units.map CellUnit.cell ∧
  ∃ value final i, p.run = some (value, final) ∧ value r.name = .heap i ∧
    (∀ static ∈ (p.plan.statics p.items p.names).pointers,
      value static.1 = .heap ((p.plan.statics p.items p.names).address static.1)) ∧
    InitializersRun value p.units p.plan.state final.view ∧
    d.run (view final.view (.heap i)) = some x ∧ ∃ m, Published r final.view i m

/-- A readback requiring only the ordinary observations of every warm graph. -/
def Readback (p : Replay) (r : input.ObjectColdRead) (d : Decoder A) (x : A) : Prop :=
  ReadbackAt source p r d x

/-- The checked replay has the indicated static pointers and actual initializer runs. -/
theorem Replay.sound {value : Name → SourceValue} {final : CellReplay.Cached}
    (ran : p.run = some (value, final)) :
    (∀ static ∈ (p.plan.statics p.items p.names).pointers,
      value static.1 = .heap ((p.plan.statics p.items p.names).address static.1)) ∧
    InitializersRun value p.units p.plan.state final.view := by
  rw [Replay.run, StaticPlan.replayState_eq] at ran
  obtain ⟨kept, runs⟩ := CellReplay.run_sound ran
  refine ⟨?_, runs⟩
  intro static mem
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
  exact kept entry.1 (List.mem_map_of_mem inside)

/-- A successful check identifies the actual index, graph and nested source value. -/
theorem Replay.decodedAt {extended : Bool} {view : State → SourceValue → View} {n : Name}
    (checked : p.decodeAt extended view n d = some x) :
    ∃ value final i, p.run = some (value, final) ∧ value n = .heap i ∧
      i < final.view.next ∧ Graph.rooted extended final.view i = true ∧
      d.run (view final.view (.heap i)) = some x := by
  obtain ⟨⟨value, final⟩, ran, decoded⟩ := Option.bind_eq_some_iff.mp checked
  cases root : value n <;> simp only [root] at decoded <;> try contradiction
  split at decoded <;> try contradiction
  next h => exact ⟨_, _, _, ran, root, h.1, h.2, decoded⟩

/-- A successful check identifies the actual index, graph and nested source value. -/
theorem Replay.decoded (checked : p.decode r d = some x) :
    ∃ value final i, p.run = some (value, final) ∧ value r.name = .heap i ∧
      i < final.view.next ∧ Graph.check final.view = true ∧
      d.run (source final.view (.heap i)) = some x :=
  Replay.decodedAt checked

/-- The replayed heap has no objects beyond its allocation frontier, for
every source run starting with the installed statics. -/
def Replay.Bounded (p : Replay) : Prop :=
  ∀ (value : Name → SourceValue) (final : State),
    (∀ static ∈ (p.plan.statics p.items p.names).pointers,
      value static.1 = .heap ((p.plan.statics p.items p.names).address static.1)) →
    InitializersRun value p.units p.plan.state final → final.HeapBelowNext

/-- The source claim names this cell. Its execution relates every successful
source run to a placed heap, so the final heap has no object beyond its frontier. -/
structure Linked (p : Replay) (r : input.ObjectColdRead) : Prop where
  cell : (r.name, r.declaration.type, r.slot, r.cell) ∈ p.units.map CellUnit.cell
  below : ∀ (value : Name → SourceValue) (final : State),
    (∀ static ∈ (p.plan.statics p.items p.names).pointers,
      value static.1 = .heap ((p.plan.statics p.items p.names).address static.1)) →
    InitializersRun value p.units p.plan.state final → final.HeapBelowNext

/-- Ordinary ordered initialization from a checked static plan. -/
theorem Linked.cells (p : Replay) (r : input.ObjectColdRead)
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)} {after : AfterCells}
    (executed : EvaluatedStaticRuns base program p.items ids p.plan p.names members p.units
      inits ownMembers ownPointers [(r.name, r.declaration.type, r.slot, r.cell)] after) :
    Linked p r := by
  refine ⟨executed.1.1.2.2 List.mem_cons_self, ?_⟩
  intro value final kept runs
  obtain ⟨_, _, _, _, init⟩ := executed.1.2 .witness
  obtain ⟨_, _, _, _, ready, _⟩ := init value final kept runs
  exact (ready noCode).1.sourceWellFormed.heapBelowNext

/-- Split the replay at the assignment boundary and use the same table for both parts. -/
theorem Replay.Bounded.constants (p : Replay)
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {constants cells : List CellUnit} {inits : List (Name × Clight.Ident)}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {after : AfterCells}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (executed : EvaluatedStaticConstantRuns base program ids p.items p.plan p.names members
      constants cells inits ownMembers ownPointers
      own after)
    (order : p.units = constants ++ cells) : p.Bounded := by
  intro value final kept runs
  rw [order] at runs
  obtain ⟨mid, first, second⟩ := CellReplay.split runs
  obtain ⟨_, _, _, _, init⟩ := executed.1.2 .witness
  obtain ⟨_, _, _, _, _, _, ready, _⟩ := init value mid final kept first second
  exact (ready noCode).1.sourceWellFormed.heapBelowNext

/-- Direct constants can precede the once cells. Split the single replay at
that boundary and use both runs with their common table of values. -/
theorem Linked.constants (p : Replay) (r : input.ObjectColdRead)
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {constants cells : List CellUnit} {inits : List (Name × Clight.Ident)}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {after : AfterCells}
    (executed : EvaluatedStaticConstantRuns base program ids p.items p.plan p.names members
      constants cells inits ownMembers ownPointers
      [(r.name, r.declaration.type, r.slot, r.cell)] after)
    (order : p.units = constants ++ cells) : Linked p r := by
  constructor
  · rw [order, List.map_append]
    exact List.mem_append_right _ (executed.1.1.2.2 List.mem_cons_self)
  exact Replay.Bounded.constants p executed order

/-- Interleaving direct assignments does not remove any once cell. -/
private theorem in_order (order : InitializerOrder) : order.cells ⊆ order.units := by
  induction order with
  | done => exact List.Subset.refl _
  | assign _ _ ih => exact fun _ mem => List.mem_cons_of_mem _ (ih mem)
  | fill _ _ ih => exact List.cons_subset_cons _ ih

/-- Both direct stores and once cells share the heap of the final ordered run. -/
theorem Replay.Bounded.ordered (p : Replay)
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {order : InitializerOrder} {inits : List (Name × Clight.Ident)}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {after : AfterCells}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (executed : EvaluatedOrderedRuns base program ids p.items p.plan p.names members
      p.units order inits ownMembers ownPointers
      own after) : p.Bounded := by
  intro value final kept runs
  obtain ⟨_, _, _, _, init⟩ := executed.1.2.2 .witness
  obtain ⟨_, _, _, _, ready, _⟩ := init value final kept runs
  exact (ready noCode).1.sourceWellFormed.heapBelowNext

/-- The mixed order uses the exact replay of direct and once initializers,
including any direct initializer depending on an earlier once cell. -/
theorem Linked.ordered (p : Replay) (r : input.ObjectColdRead)
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {order : InitializerOrder} {inits : List (Name × Clight.Ident)}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {after : AfterCells}
    (executed : EvaluatedOrderedRuns base program ids p.items p.plan p.names members
      p.units order inits ownMembers ownPointers
      [(r.name, r.declaration.type, r.slot, r.cell)] after) : Linked p r := by
  constructor
  · rw [executed.1.1]
    exact (List.map_subset CellUnit.cell (in_order order)) (executed.1.2.1.2.2 List.mem_cons_self)
  exact Replay.Bounded.ordered p executed

/-- The initializer program may include extra imports. Its checked source
replay is published in the actual reader file at the same name, slot and cell. -/
theorem ReadbackAt.of_replay (extended : Bool) (view : State → SourceValue → View)
    (p : Replay) (r : input.ObjectColdRead) (d : Decoder A) (x : A)
    (linked : Linked p r)
    (reader : ∀ value : Name → SourceValue,
      (∀ e ∈ [(r.name, r.declaration.type, r.slot, r.cell)], GeneratedValueType (value e.1) e.2.1) →
      OnceCallRefines input.program ⟨[(r.name, r.slot, r.cell)], value⟩
        input.function input.declaration input.code)
    (object : Direct.ofImpureType r.declaration.type = .ok Surface.CType.leanObjectPointer)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(r.name, r.slot, r.cell)] (fun _ => .int64) = true)
    (checked : p.decodeAt extended view r.name d = some x) : ReadbackAt view p r d x := by
  obtain ⟨value, final, i, ran, hit, lt, graph, decoded⟩ := Replay.decodedAt checked
  obtain ⟨kept, runs⟩ := Replay.sound ran
  have below := linked.below value final.view kept runs
  have typed : GeneratedValueType (.heap i) r.declaration.type := .heap i _ object
  exact ⟨linked.cell, value, final, i, ran, hit, kept, runs, decoded,
    publish graph below lt defined (reader (fun _ => .heap i) (by simpa using typed))⟩

/-- A check with the ordinary observations permits every warm caller. -/
theorem Readback.of_replay (p : Replay) (r : input.ObjectColdRead) (d : Decoder A) (x : A)
    (linked : Linked p r)
    (reader : ∀ value : Name → SourceValue,
      (∀ e ∈ [(r.name, r.declaration.type, r.slot, r.cell)], GeneratedValueType (value e.1) e.2.1) →
      OnceCallRefines input.program ⟨[(r.name, r.slot, r.cell)], value⟩
        input.function input.declaration input.code)
    (object : Direct.ofImpureType r.declaration.type = .ok Surface.CType.leanObjectPointer)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(r.name, r.slot, r.cell)] (fun _ => .int64) = true)
    (checked : p.decode r d = some x) : Readback p r d x :=
  ReadbackAt.of_replay false source p r d x linked reader object defined checked

/-- The source value is fixed by the actual replay alone. -/
theorem ReadbackAt.value {view} (ok : ReadbackAt view p r d x) {value : Name → SourceValue}
    {final : CellReplay.Cached} (ran : p.run = some (value, final)) :
    d.run (view final.view (value r.name)) = some x := by
  obtain ⟨_, _, _, _, other, hit, _, _, decoded, _⟩ := ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans other))
  rw [hit]
  exact decoded

/-- The decoded result at any successful replay of an ordinary getter. -/
theorem Readback.value (ok : Readback p r d x) {value : Name → SourceValue}
    {final : CellReplay.Cached} (ran : p.run = some (value, final)) :
    d.run (source final.view (value r.name)) = some x :=
  ReadbackAt.value ok ran

/-- Inputs constructed from the checked static plan and initializer replay.
The relation requires a layout and the actual publication steps, with no
claim about execution of the getter or the Lean value it should return. -/
def Posted (p : Replay) (r : input.ObjectColdRead) (m : Memory.State) : Prop :=
  ∃ value final i, p.run = some (value, final) ∧ value r.name = .heap i ∧
    Published r final.view i m

/-- Any placement followed by publication puts the getter on its warm path. -/
theorem Posted.warm {m : Memory.State} (posted : Posted p r m) : Warm p r m := by
  obtain ⟨value, final, i, ran, hit, posted⟩ := posted
  exact ⟨value, final, i, ran, hit, posted.ready⟩

/-- Construct an entry memory from the actual global image. -/
theorem ReadbackAt.caller {view} (ok : ReadbackAt view p r d x) : ∃ m, Posted p r m := by
  obtain ⟨_, value, final, i, ran, hit, _, _, _, m, posted⟩ := ok
  exact ⟨m, value, final, i, ran, hit, posted⟩

/-- An ordinary replay also supplies such a caller. -/
theorem Readback.caller (ok : Readback p r d x) : ∃ m, Posted p r m :=
  ReadbackAt.caller ok

/-- In particular there is a caller satisfying the full warm precondition. -/
theorem Readback.inhabited (ok : Readback p r d x) : ∃ m, Warm p r m := by
  obtain ⟨m, posted⟩ := ok.caller
  exact ⟨m, posted.warm⟩

/-- The ordered source run, an inhabited warm domain and total correctness
in every runtime for every warm caller, including nested calls. -/
structure WarmTotal (p : Replay) (r : input.ObjectColdRead) (d : Decoder A) (x : A) : Prop where
  readback : Readback p r d x
  total : ∀ (rt : Runtime.Interface) (m : Memory.State), Warm p r m →
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (callsFrom input.program rt m)
      ((d.result dispatcherIds).outputs input.program rt) (fun _ => x)

/-- Every execution from a warm caller ends with a word whose final-memory
decoding equals the original Lean value. -/
theorem Readback.warm {label dest tmp : Clight.Ident} {skip : Bool}
    (ok : Readback p r d x) (getter : Getter r label dest tmp skip) :
    WarmTotal p r d x := by
  refine ⟨ok, ?_⟩
  rintro rt m ⟨_, _, _, ran, hit, ready⟩
  have decoded := ok.value ran
  rw [hit] at decoded
  exact ready.total getter decoded rt

/-- A call can use any placement and publication of the source graph.
Only `covers` uses the existence proof. -/
def inputs (p : Replay) (r : input.ObjectColdRead) (rt : Runtime.Interface)
    (existsCall : ∃ m, Posted p r m) : Inputs Unit (ClightCall input.program rt) where
  Rep _ call := call.arguments = [] ∧ Posted p r call.memory ∧ call.continuation.IsCall
  covers _ := by
    obtain ⟨m, posted⟩ := existsCall
    exact ⟨⟨[], m, .stop⟩, rfl, posted, trivial⟩

/-- A proof about every published memory gives total correctness on the
whole domain, including calls with nested continuations. -/
private theorem afterPublication (existsCall : ∃ m, Posted p r m) (rt : Runtime.Interface)
    (done : ∀ m, Posted p r m →
      TotalCorrect (clightMemorySystem input.program rt input.function)
        (callsFrom input.program rt m)
        ((d.result dispatcherIds).outputs input.program rt) (fun _ => x)) :
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (inputs p r rt existsCall)
      ((d.result dispatcherIds).outputs input.program rt) (fun _ => x) := by
  constructor
  · rintro arg call ⟨args, posted, cont⟩
    exact (done call.memory posted).1 arg call ⟨args, rfl, cont⟩
  · rintro arg call ⟨args, posted, cont⟩
    exact (done call.memory posted).2 arg call ⟨args, rfl, cont⟩

/-- The constructed setup discharges the entire warm premise. Neither
placement nor the stores identify a particular cold initializer execution. -/
theorem WarmTotal.constructed (ok : WarmTotal p r d x) (rt : Runtime.Interface) :
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (inputs p r rt ok.readback.caller)
      ((d.result dispatcherIds).outputs input.program rt) (fun _ => x) :=
  afterPublication _ rt fun m posted => ok.total rt m posted.warm

/-- A replay that inspects scalar arrays uses the element loads established
by publication. The caller can choose any such placement of the graph. -/
theorem ReadbackAt.constructed {label dest tmp : Clight.Ident} {skip : Bool}
    (ok : ReadbackAt arrayView p r d x) (getter : Getter r label dest tmp skip)
    (rt : Runtime.Interface) :
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (inputs p r rt ok.caller)
      ((d.result dispatcherIds).outputs input.program rt) (fun _ => x) := by
  apply afterPublication
  rintro m ⟨_, _, _, ran, hit, published⟩
  have decoded := ok.value ran
  rw [hit] at decoded
  obtain ⟨a, slot, cell, placed, lt, hs, hc, vs, vc, ready, cached⟩ := published.arrays
  exact getter.total rt hs hc vs vc ready cached fun _ kept =>
    Decoder.readbackArrays dispatcherIds placed (EmbeddedValueRelation.heap_iff.mpr ⟨lt, rfl⟩)
      decoded kept

end CertiLean.EndToEnd.Cached
