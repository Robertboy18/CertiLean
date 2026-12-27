/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Ground.String
public import CertiLean.EndToEnd.Closing.Pack.Helpers
public import CertiLean.EndToEnd.Closing.Pack.Transition
public import CertiLean.EndToEnd.Closing.StoredReader

/-! # One publication stage of a once initializer

`MemberInputs` states the caller world of a stage: valid reserved blocks including the slot and
the cell, the state relation with ready counts, an uncounted source heap, typed and persistent
table values, and warm tables. `compute` runs the initializer with `runWith?` and the `invokeWith` handler,
and `Single` checks that it allocates exactly one object and returns it. `Segment` states that the
publication run of the stage ends related and warm, with the root persistent, a `Transition` from
the caller world and a postcondition. `Segment.of_checked` proves it from
`Publication.ModuleClaim`, the success of `compute` on all inputs, `cellsDefinedCheck` of the slot
and cell of the cold read, an initializer of the same program that is the cold read's
`initFunction` and has no parameters, and `after`: the postcondition holds in every related world
whose reserved blocks are valid, in which the root is persistent and the cell is warm with it.
`Returns` is the last stage, ending with a getter that returns the root, and `Fresh` an
intermediate stage with one fresh root; each has an `of_checked` theorem.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Ownership.Invariant
open CertiLean.Tactic.Certify.ArrayCall
open CertiLean.CompCert.V318.Concrete.Laws

/-- A table of once cells: for each cell the name of its closed term, its IR type, and the
identifiers of its value slot and of its once-cell. -/
abbrev Cells := List (Name × Expr × Clight.Ident × Clight.Ident)
/-- A table of statics: for each static the name of its declaration and the identifier of its
`lean_object *` global, as in `StaticValues.pointers`. -/
abbrev Pointers := List (Name × Clight.Ident)

/-- The caller world of an initializer with its tables of statics and cells. The input heap may
contain static objects and the results of earlier publications. Only their pointer slots, not the
objects, must be reserved. -/
def TableInputs (program : CheckedProgram) (members : List Input) (pointers : Pointers)
    (table : Cells) (value : Name → SourceValue) (reserved : Block → Prop)
    (allocation : BlockAllocation) (s : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  (∀ b, reserved b → memory.validBlock b) ∧
  AllocationStateRelation dispatcherIds reserved allocation s memory ∧
  CountsReady 0 allocation s memory ∧
  (∀ a o, s.heap a = some o → o.header.references = .uncounted) ∧
  (∀ e ∈ table, GeneratedValueType (value e.1) e.2.1) ∧
  (∀ n ∈ pointers.map Prod.fst ++ table.map Prod.fst,
    s.Persistent (value n) ∧ PresentValue s (value n)) ∧
  TablesWarm members program.input pointers table value reserved allocation memory

/-- `TableInputs` with the slot and the cell of `read` reserved. -/
def MemberInputs (input : Input) (members : List Input) (read : input.ObjectColdRead) (pointers : Pointers)
    (table : Cells) (value : Name → SourceValue) (reserved : Block → Prop)
    (allocation : BlockAllocation) (s : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  (∀ b, (Global.ofProgram input.program.input).findSymbol read.slot = some b → reserved b) ∧
  (∀ b, (Global.ofProgram input.program.input).findSymbol read.cell = some b → reserved b) ∧
  TableInputs input.program members pointers table value reserved allocation s memory

/-- The direct case has just the initializer itself as a member. -/
abbrev Inputs (input init : Input) := MemberInputs input [init]

/-- Run an initializer and any direct helpers within the checked module.
The depth bound permits a call chain through all module members. -/
def compute (init : Input) (members : List Input) (pointers : Pointers) (table : Cells)
    (v : Name → SourceValue) (s : CertiLean.Runtime.State) :=
  let decls := members.map Input.declaration
  let stored := tablesStored pointers table v
  let names := pointers.map Prod.fst ++ table.map Prod.fst
  runWith? true (invokeWith true decls stored names v members.length) decls stored names v (Source.Model.enter s) init.code

/-- Symbolically check that the returned pointer covers the entire fresh
interval. A single allocated root may refer to any earlier objects. -/
def Single (init : Input) (members : List Input) (pointers : Pointers) (table : Cells) : Prop :=
  ∀ (v : Name → SourceValue) (s : CertiLean.Runtime.State),
    (compute init members pointers table v s).map
        (fun out => (out.1.next, out.2)) = some (s.next + 1, s.next)

/-- After marking the only fresh object the entire heap is persistent.
This also covers repeated references and persistent children of any kind. -/
theorem Graph.allOfSingle {base : Nat} {s : CertiLean.Runtime.State}
    (g : Graph base s) (size : s.next = base + 1) (persistent : s.Persistent (.heap base)) :
    ∀ a o, s.heap a = some o → o.header.references = .uncounted := by
  intro a o found
  apply Classical.byContradiction
  intro nz
  obtain ⟨_, _, _, _, lower, _⟩ := g.fields a o found nz
  have upper := g.below a o found
  rw [size] at upper
  have eq : a = base := Nat.le_antisymm (Nat.le_of_lt_succ upper) lower
  subst a
  obtain ⟨_, same, zero⟩ := persistent _ rfl
  exact nz (by rw [Option.some.inj (found.symm.trans same)]; exact zero)

/-- A complete mark walk keeps the source allocation frontier. -/
theorem markNext {xs ys} {s t : CertiLean.Runtime.State}
    (run : CertiLean.Runtime.MarkPersistentRun xs s ys t) : t.next = s.next := by
  induction run with
  | refl => rfl
  | tail step _ ih => rw [ih]; cases step <;> rfl

/-- The source run of an initializer from the state `s` over its tables, returning `a` at `last`. -/
def Runs (init : Input) (members : List Input) (pointers : Pointers) (table : Cells)
    (value : Name → SourceValue) (s last : CertiLean.Runtime.State) (a : SourceAddress) : Prop :=
  Exec (machine (members.map Input.declaration) (tablesStored pointers table value))
    .empty (Source.Model.enter s) init.code (.returned (.heap a) last)

/-- **The call of a certified initializer in its caller world**, for every program. When `compute`
succeeds, the initializer has a source run, whose result has a finite mark walk, and its Clight
function returns a related pointer to every caller frame. The memory it leaves is ready for that
walk, which meets no global. -/
theorem TableInputs.call {init : Input} {members : List Input} {pointers : Pointers}
    {table : Cells} {value : Name → SourceValue} {reserved : Block → Prop}
    {allocation : BlockAllocation} {before : CertiLean.Runtime.State} {memory : Memory.State}
    (inputs : TableInputs init.program members pointers table value reserved allocation before memory)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (exec : (compute init members pointers table value before).isSome = true)
    (moduleProof : Publication.ModuleClaim init members table pointers)
    (globals : ∀ b, TaggedPublication.globals init.program b → memory.validBlock b) :
    ∃ last address final,
      compute init members pointers table value before = some (last, address) ∧
      Runs init members pointers table value before last address ∧
      Graph before.next (Source.Model.leave before last) ∧
      CertiLean.Runtime.MarkPersistent (.heap address) (Source.Model.leave before last) final ∧
      (∀ a o, before.heap a = some o → (Source.Model.leave before last).heap a = some o) ∧
      ∀ caller locals temps k dst, ∃ target later next traces,
        ClightSemantics.Steps (clightModel init.program (dispatcher init.program))
          (Clight1FunctionEntry init.program (dispatcher init.program))
          (.calling (.internal init.function) [] (.call (some dst) caller locals temps k) memory)
          traces (.executing caller .skip k locals (temps.set dst target) later) ∧
        allocation.Extends next ∧ memory.PreservesReservedBlocks reserved later ∧
        MarkState dispatcherIds reserved next 0 (Source.Model.leave before last) later ∧
        next.ValueRelation (.heap address) target ∧
        GeneratedValueType (.heap address) init.declaration.type ∧
        OffGlobals init.program.input next (Source.Model.leave before last) := by
  obtain ⟨valid, relation, counts, all, typed, roots, warm⟩ := inputs
  have found : ∀ n ∈ pointers.map Prod.fst ++ table.map Prod.fst,
      tablesStored pointers table value n = some (value n) := by
    intro n mem
    rcases List.mem_append.mp mem with p | c
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp p
      exact tablesStored_of_static member
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp c
      exact tablesStored_of_cell member
  have g : Graph before.next before :=
    ⟨Nat.le_refl _, relation.sourceWellFormed.heapBelowNext,
      fun a o h nz => (nz (all a o h)).elim⟩
  obtain ⟨last, address, final, run, graph, mark, computed, saved⟩ :=
    buildWith (invokeWith_sound found members.length) found roots g exec
  refine ⟨last, address, final, computed, run, graph, mark, saved, ?_⟩
  intro caller locals temps k dst
  unfold Publication.ModuleClaim at moduleProof
  obtain ⟨target, later, next, traces, steps, ext, frame, rel, budget, _, related, type⟩ :=
    moduleProof value typed [] before (Source.Model.enter before) (.heap address) last
      (by rw [empty]; exact .nil) (by rw [empty]; rfl) run
      reserved allocation memory [] caller locals temps k dst warm relation counts
      trivial valid .nil (by rw [noArgs]; exact .nil)
  refine ⟨target, later, next, traces, steps, ext, frame,
    MarkState.of_constructors rel budget (by
      intro a o lookup nz
      obtain ⟨vs, us, bs, payload, _⟩ := graph.fields a o lookup nz
      exact ⟨vs, us, bs, payload⟩), related, type, ?_⟩
  intro a o lookup nz id sym
  obtain ⟨_, _, _, _, lower, _⟩ := graph.fields a o lookup nz
  have old := globals _ ⟨id, sym⟩
  unfold Memory.State.validBlock at old
  rw [relation.targetNext_eq] at old
  rw [relation.sourceNext_eq] at lower
  exact Nat.not_lt.mpr (ext.fresh lower (rel.heapAddressBelow lookup)) old

/-- A publication stage may be followed by a getter or by another
initializer. Its postcondition sees the same memory and source root. -/
def Segment (input init : Input) (read : input.ObjectColdRead) (members : List Input)
    (pointers : Pointers) (table : Cells)
    (post : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → SourceAddress → Memory.State → Prop) : Prop :=
  ∀ (value : Name → SourceValue) reserved allocation state initial memory,
    Global.initialMemory input.program.input = some initial →
    Access input.program reserved initial memory →
    MemberInputs input members read pointers table value reserved allocation state memory →
    Publication.Run input.program (dispatcher input.program) read memory fun released =>
      ∃ next final address,
        AllocationStateRelation dispatcherIds reserved next final released ∧
        CountsReady 0 next final released ∧
        final.Persistent (.heap address) ∧
        Transition input.program reserved read.slot read.cell initial memory released
          allocation next state final ∧
        (OnceStatics.mk [(read.name, read.slot, read.cell)] fun _ => .heap address).Warm
          input.program.input reserved next released ∧
        (Single init members pointers table →
          ∀ a o, final.heap a = some o → o.header.references = .uncounted) ∧
        post reserved next final address released

/-- Use the counted module certificate for the exact initializer and
its helpers, then discharge the memory protocol and continue. -/
theorem Segment.of_checked (input : Input) (read : input.ObjectColdRead) (init : Input)
    (members : List Input) (pointers : Pointers) (table : Cells)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (exec : ∀ (v : Name → SourceValue) (s : CertiLean.Runtime.State),
      (compute init members pointers table v s).isSome = true)
    (moduleProof : Publication.ModuleClaim init members table pointers)
    (post : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → SourceAddress → Memory.State → Prop)
    (after : ∀ reserved next final address released,
      AllocationStateRelation dispatcherIds reserved next final released →
      (∀ b, reserved b → released.validBlock b) →
      final.Persistent (.heap address) →
      (OnceStatics.mk [(read.name, read.slot, read.cell)] fun _ => .heap address).Warm
        input.program.input reserved next released →
      post reserved next final address released) :
    Segment input init read members pointers table post := by
  intro value reserved allocation before initial memory initialized kept inputs
  obtain ⟨rs, rc, inputs⟩ := inputs
  have all := inputs.2.2.2.1
  rw [← same] at inputs
  obtain ⟨last, address, final, computed, run, graph, mark, saved, call⟩ :=
    inputs.call empty noArgs (exec value before) moduleProof (fun b h => kept.valid b (same ▸ h))
  obtain ⟨slot, cell, hs, hc, distinct, ws, wc, wl⟩ :=
    TaggedPublication.writable read initialized cells
  have slotPerm := kept.permissions slot (rs slot hs) ⟨_, hs⟩
  have cellPerm := kept.permissions cell (rc cell hc) ⟨_, hc⟩
  intro caller locals temps k dst
  rw [same] at call
  obtain ⟨target, later, next, traces, steps, ext, frame, start, related, _, fresh⟩ :=
    call caller locals temps k dst
  rw [function] at steps
  have sr := rs slot hs
  have cr := rc cell hc
  obtain ⟨stored, walked, published, released, store, walk, publish, release, loaded, ready, hot⟩ :=
    start.publishOffGlobals read.name related trivial fresh sr cr hs hc distinct
      (by rw [← (frame.agrees _ sr).validAccess, slotPerm]; exact ws)
      (by rw [← (frame.agrees _ cr).validAccess, cellPerm]; exact wc)
      (by rw [← (frame.agrees _ cr).validAccess, cellPerm]; exact wl) mark
  have validAfter : ∀ b, reserved b → released.validBlock b := by
    intro b rb
    unfold Memory.State.validBlock
    rw [ready.relation.targetNext_eq, ← start.relation.targetNext_eq]
    exact frame.validBlock (inputs.1 b rb)
  have persistent := CertiLean.Runtime.MarkPersistent.persistent mark
  have effect := Effect.of_stores store walk publish release
  have transition := effect.transition hs hc kept ext frame (s := before) (t := final)
    (fun a o h => markKeeps mark (saved a o h) (all a o h))
    (steps.preservesReadOnlyBlocks (dispatcher_preservesReadOnlyBlocks input.program))
  refine ⟨target, later, traces, released, steps, ⟨slot, cell, stored, walked, published,
    hs, hc, store, walk, publish, release, loaded⟩, next, final, address, ready.relation,
    ready.counts, persistent, transition, hot, ?_, after _ _ _ _ _ ready.relation validAfter persistent hot⟩
  intro single
  have eq := single value before
  rw [computed] at eq
  obtain ⟨size, sameAddress⟩ := Prod.mk.inj (Option.some.inj eq)
  change address = before.next at sameAddress
  subst address
  exact (graph.mark mark).allOfSingle ((markNext mark).trans size) persistent

/-- A reader at the end of a constructor-building chain runs after its own
initializer and the publication stores. -/
def Returns (input init : Input) (read : input.ObjectColdRead) (pointers : Pointers) (table : Cells) : Prop :=
  Segment input init read [init] pointers table fun reserved next final address released =>
    ∀ caller locals temps k dst,
          ClightCallReturns input.program (dispatcher input.program) dispatcherIds
            reserved reserved input.function []
            caller locals temps k dst released next (GeneratedValueType · input.declaration.type)
            final (.heap address)

/-- The last stage reuses the reader certificate at the resulting warm cell. -/
theorem Returns.of_checked (input : Input) (read : input.ObjectColdRead) (init : Input)
    (pointers : Pointers) (table : Cells)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (object : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (args : input.declaration.params.toList = []) (params : input.function.parameters = [])
    (getter : readsStored read.name input.code = true)
    (exec : ∀ (v : Name → SourceValue) (s : CertiLean.Runtime.State),
      (compute init [init] pointers table v s).isSome = true)
    (moduleProof : Publication.ModuleClaim init [init] table pointers)
    (reader : Publication.ReaderClaim input read) : Returns input init read pointers table := by
  refine Segment.of_checked input read init [init] pointers table same function empty noArgs
    cells exec moduleProof _ ?_
  intro reserved next final address released rel valid persistent hot
  have certified := reader (fun _ => .heap address) (by
    intro e mem; obtain rfl := List.mem_singleton.mp mem; exact .heap _ _ object)
  have runs := certified.atWarm rel valid hot
  exact runs.getter (name := read.name) (slot := read.slot)
    (cell := read.cell) List.mem_cons_self persistent args params getter

/-- An intermediate stage prepares the next call. It publishes exactly
one fresh root and proves the validity of later caller blocks. -/
def Fresh (input init : Input) (read : input.ObjectColdRead)
    (members : List Input) (pointers : Pointers) (table : Cells) : Prop :=
  Single init members pointers table ∧
  Segment input init read members pointers table
    fun reserved _ _ _ released => ∀ b, reserved b → released.validBlock b

/-- A single fresh return lets the evaluator infer success directly. -/
theorem Fresh.of_checked (input : Input) (read : input.ObjectColdRead) (init : Input)
    (members : List Input) (pointers : Pointers) (table : Cells)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (shape : Single init members pointers table)
    (moduleProof : Publication.ModuleClaim init members table pointers) :
    Fresh input init read members pointers table := by
  refine ⟨shape, Segment.of_checked input read init members pointers table same function
    empty noArgs cells ?_ moduleProof _ (fun _ _ _ _ _ _ valid _ _ => valid)⟩
  intro v s
  have eq := shape v s
  cases h : compute init members pointers table v s with
  | none => rw [h] at eq; contradiction
  | some => rfl
end CertiLean.EndToEnd.Closing.Pack
