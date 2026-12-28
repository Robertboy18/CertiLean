/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Inspect

/-!
# Calls after a mixture of direct initializers and lazy constants

The table of source calls is in dependency order. The static plan supplies the starting
heap, including initially cold flags and storage for direct assignments. Replay proves
the source runs from exactly that heap.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- What the initializer calls did, including their stores at the same memories. -/
abbrev StartupCalls :=
  CheckedProgram → Runtime.Interface → List (Name × Clight.Ident) → (Name → SourceValue) →
    InitializerOrder → Memory.State → Memory.State → Prop

/-- Source executions in the dependency order of the compiled cells. -/
abbrev StartupSource :=
  (Name → SourceValue) → List CellUnit → CertiLean.Runtime.State → CertiLean.Runtime.State → Prop

/-- The startup calls are checked at the digit ghost of the starting world.
The first call may add a contract at this very ghost. The reader, later calls
and initial call use the same table. -/
def StartupAt (source : StartupSource) (calls : MpzGhost → StartupCalls)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  let statics := plan.statics items names
  let pointers := statics.pointers ++ order.assignments.map CellUnit.pointer
  let cells := order.cells.map (·.cell)
  let reserved := constantReserved program.input statics.pointers statics.address
    order.assignments order.cells
  units = order.units ∧
    (ownMembers ⊆ members ∧ ownPointers ⊆ pointers ∧ own ⊆ cells) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (first : BlockAllocation),
      first.digits = digits ∧
      plan.Start program.input items noCode reserved first plan.state memory ∧
      let runtime := base (MpzGhost.withMalloc first plan.state.heap).headed
      ∀ value final,
        (∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1)) →
        source value units plan.state final →
        ∃ world last, world.digits = digits ∧
          calls digits.ghost program runtime inits value order memory last ∧
          (∀ codes, ClosureCallerReady projectionIds codes world final last reserved) ∧
          Closing.TablesWarm members program.input pointers cells value reserved world last ∧
          after value reserved world final last

/-- The source executions may specialize primitive operations. All the initializers run in one
runtime, `base` at the ghost of the initial heap. The final tables, source heap and reader
are always those reached by the concrete calls and stores. The claim holds at every
table of digits, which is the same for the calls and for the reader. -/
def StartupWith (source : StartupSource) (calls : StartupCalls)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  StartupAt source (fun _ => calls) base program projectionIds items
    plan names members units order inits ownMembers ownPointers own after

/-- `StartupWith` for the ordinary source runs of the initializers. -/
def StartupRuns (calls : StartupCalls)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  StartupWith InitializersRun calls base program projectionIds items
    plan names members units order inits ownMembers ownPointers own after

/-- For each source run in dependency order, Clight calls the initializers and performs
their stores in that order. The reader's conclusion holds at the resulting source and target
states. The separate unit list lets the report name every initializer in order. -/
def OrderedRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  StartupRuns InitializerOrder.Called base program projectionIds items plan names members units
    order inits ownMembers ownPointers own after

/-- A reader can use the full relation at the last publication, including
the heap and memory just before marking, and the actual tables afterward. -/
def AfterCells.FromPublication (after : AfterCells) (need : RouteConfig)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (order : InitializerOrder) (inspect : CellReplay.Inspect)
    (accept : (Name → SourceValue) → CertiLean.Runtime.State → Bool) : Prop :=
  ∀ ⦃value reserve world state memory⦄,
    (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) →
    (∀ b, reserve b → memory.validBlock b) →
    Closing.TablesWarm members program.input pointers cells value reserve world memory →
    accept value state = true →
    ∀ ⦃entry⦄, TieHeld ids reserve 0
      (RouteTie need noCode (RouteStrings program) world.digits.ghost entry) world state memory →
    (∀ n, order.finalCell? = some n → (inspect.method need).Published ids reserve
      (RouteTie need noCode (RouteStrings program) world.digits.ghost entry)
      program.input (value n) world state memory) →
    after value reserve world state memory

/-- A witnessed source initialization and the corresponding Clight calls,
stores, warm tables and reader at exactly the memory reached by those stores. -/
def PublicationRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident))
    (after : InitializerOrder → AfterCells) : Prop :=
  let statics := plan.statics items names
  let pointers := statics.pointers ++ order.assignments.map CellUnit.pointer
  let cells := order.cells.map (·.cell)
  let reserve := constantReserved program.input statics.pointers statics.address
    order.assignments order.cells
  units = order.units ∧
    (ownMembers ⊆ members ∧ ownPointers ⊆ pointers ∧ own ⊆ cells) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (first : BlockAllocation)
        (value : Name → SourceValue) (final : CertiLean.Runtime.State)
        (world : BlockAllocation) (last : Memory.State),
      first.digits = digits ∧
      plan.Start program.input items noCode reserve first plan.state memory ∧
      (∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1)) ∧
      InitializersRun value units plan.state final ∧
      world.digits = digits ∧
      order.Called program (base (MpzGhost.withMalloc first plan.state.heap).headed)
        inits value memory last ∧
      (∀ codes, ClosureCallerReady ids codes world final last reserve) ∧
      Closing.TablesWarm members program.input pointers cells value reserve world last ∧
      after order value reserve world final last

section

variable {after : AfterCells} {readerAt : InitializerOrder → AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (free : plan.closureFree = true)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (checked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}

include sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all

/-- Any proof that executes the initializer order at its actual starting memory
can be composed with the reader. The launch supplies the calls, and the shared
store proof establishes both tables in the memory where the reader starts. -/
theorem AfterCells.FromTie.startupAt {source : StartupSource} {calls : MpzGhost → StartupCalls}
    {boot : MpzGhost → Runtime.Interface}
    (put : ∀ g value m last,
      order.Started input.program (boot g) (base g) inits value m last →
        calls g input.program (base g) inits value order m last)
    (launch : ∀ (entry : BlockAllocation) (reserved : Block → Prop) (memory : Memory.State)
        (value : Name → SourceValue) (final : CertiLean.Runtime.State),
      Global.initialMemory input.program.input = some memory →
      (∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
        b.toNat < entry.targetNext.toNat) →
      source value order.units plan.state final →
      let ghost := MpzGhost.withMalloc entry plan.state.heap
      InitializerOrder.LaunchWith need noCode (RouteStrings input.program) ghost entry entry input.program
        (boot ghost.headed) (base ghost.headed) projectionIds inits members value pointers [] order plan.state final
          reserved entry memory)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    StartupAt source calls base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own after := by
  subst pointers units
  refine ⟨rfl, within, fun digits => ?_⟩
  obtain ⟨memory, first, table, start, _, held, _, placed⟩ :=
    input.constantStart digits need projectionIds (constants := order.assignments)
      (cells := order.cells) sound free reads disjoint
  subst table
  refine ⟨memory, first, rfl, start, ?_⟩
  dsimp only
  intro value final same source
  have globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      b.toNat < first.targetNext.toNat := by
    rw [← held.relation.targetNext_eq]
    exact fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup start.1 symbol
  obtain ⟨world, last, digits, called, tied, good, tables, typed, _⟩ :=
    start.runFramed (input := input) (order := order) (names := names)
      objectsChecked checked defined distinctNames apart (fun _ inside => inside) placed same
      (launch first _ memory value final start.1 globals source)
  rw [← digits] at tied
  exact ⟨world, last, digits, put first.digits.ghost _ _ _ called, tied.caller all.2.2.1, tables,
    runs (fun c mem => typed c (within.2.2 mem)) tied good⟩

/-- When the initial cell uses the ordinary runtime too, the entire order is a single chain. -/
theorem AfterCells.FromTie.startupWith {source : StartupSource} {calls : StartupCalls}
    (put : ∀ rt value m last,
      order.Called input.program rt inits value m last →
        calls input.program rt inits value order m last)
    (launch : ∀ (entry : BlockAllocation) (reserved : Block → Prop) (memory : Memory.State)
        (value : Name → SourceValue) (final : CertiLean.Runtime.State),
      Global.initialMemory input.program.input = some memory →
      (∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
        b.toNat < entry.targetNext.toNat) →
      source value order.units plan.state final →
      let ghost := MpzGhost.withMalloc entry plan.state.heap
      InitializerOrder.Launch need noCode (RouteStrings input.program) ghost entry entry input.program
        (base ghost.headed) projectionIds inits members value pointers [] order plan.state final
          reserved entry memory)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    StartupWith source calls base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own after :=
  runs.startupAt (boot := base) (source := source) (calls := fun _ => calls)
    sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all
    (fun _ _ _ _ started => put _ _ _ _ started.uniform) launch within

/-- Use a first-call extension on top of the ordinary contract runtime.
The first certificate needs only the actual starting heap. The resulting
run uses the same supplied digit table throughout. -/
theorem AfterCells.FromTie.startup {boot : Runtime.Interface → Runtime.Interface}
    {calls : StartupCalls}
    (put : ∀ rt value m last,
      order.Started input.program (boot rt) rt inits value m last →
        calls input.program rt inits value order m last)
    (ready : ∀ (entry : BlockAllocation) (reserved : Block → Prop) (memory : Memory.State)
        (value : Name → SourceValue),
      Global.initialMemory input.program.input = some memory →
      (∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
        b.toNat < entry.targetNext.toNat) →
      let ghost := MpzGhost.withMalloc entry plan.state.heap
      let runtime := contractArrayRuntimeOver (base ghost.headed) ghost.headed
      InitializerOrder.Begins need (RouteStrings input.program) ghost entry entry input.program
        (boot runtime) runtime projectionIds input.recording.internalized.declarations.toList
        inits members pointers [] value reserved entry plan.state memory order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    StartupRuns calls (fun g => contractArrayRuntimeOver (base g) g) input.program projectionIds
      input.programCertificate.surfaceUnit.items plan names members units order inits
      ownMembers ownPointers own after := by
  refine runs.startupAt (source := InitializersRun) (calls := fun _ => calls)
    (base := fun g => contractArrayRuntimeOver (base g) g)
    (boot := fun g => boot (contractArrayRuntimeOver (base g) g))
    sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all
    (fun _ => put _) ?_ within
  intro entry reserved memory value final initialized globals source
  exact (ready entry reserved memory value initialized globals).launch all globals source

/-- Disjoint storage and a certificate for each prefix suffice for the full order,
including a direct initializer reading a value produced by a lazy initializer. -/
theorem AfterCells.FromTie.orderedRuns
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      InitializerOrder.Ready (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers [] order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    OrderedRuns base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own after :=
  runs.startupWith (source := InitializersRun) (calls := InitializerOrder.Called)
    sound free reads table objectsChecked sequence checked disjoint defined distinctNames apart all
    (fun _ _ _ _ called => called)
    (fun entry _ _ _ _ _ globals source =>
      ((ready entry plan.state.heap).stages all globals source).launch) within

/-- Replay the source, retaining its checked observations at the matching
publication in the C trace. The initializer certificates still run at
every entry allocation and heap. -/
theorem AfterCells.FromPublication.ordered
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      InitializerOrder.Ready (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers [] order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {inspect : CellReplay.Inspect}
    {accept : (Name → SourceValue) → CertiLean.Runtime.State → Bool}
    (reader : (readerAt order).FromPublication need input.program projectionIds ownMembers ownPointers own
      order inspect accept)
    (fuel : Nat)
    (ok : inspect.replay accept plan input.programCertificate.surfaceUnit.items names
      fuel units = true) :
    PublicationRuns base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own readerAt := by
  subst pointers units
  obtain ⟨value, final, same, replay, accepted⟩ := CellReplay.Inspect.replay_sound ok
  refine ⟨rfl, within, fun digits => ?_⟩
  obtain ⟨memory, first, table, start, _, held, _, placed⟩ :=
    input.constantStart digits need projectionIds (constants := order.assignments)
      (cells := order.cells) sound free reads disjoint
  subst table
  have globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      b.toNat < first.targetNext.toNat := by
    rw [← held.relation.targetNext_eq]
    exact fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup start.1 symbol
  obtain ⟨source, launch⟩ := CellReplay.Inspect.launch
    (ghost := MpzGhost.withMalloc first plan.state.heap) all globals replay
    (ready first plan.state.heap)
  obtain ⟨world, last, digits, called, tied, good, tables, typed, pub, _⟩ :=
    start.runPublished (input := input) (order := order) (names := names)
      objectsChecked checked defined distinctNames apart (fun _ inside => inside) placed same
        (@launch _ first memory)
  rw [← digits] at tied pub
  exact ⟨memory, first, value, _, world, last, rfl, start, same, source, digits,
    (called.project rfl).uniform, tied.caller all.2.2.1, tables,
    reader (fun c mem => typed c (within.2.2 mem)) good
      (tables.subset within.1 within.2.1 within.2.2) accepted tied pub⟩

end

section
variable {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {items : List Surface.ExternalItem} {ids : ProjectionHeaderClight.Identifiers}
  {plan : StaticPlan} {names : List (Name × String)} {members : List Closing.Input}
  {units : List CellUnit} {order : InitializerOrder} {inits : List (Name × Clight.Ident)}
  {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
  {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}

/-- The ordered claim together with a witnessed run from the static state. -/
def EvaluatedOrderedRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  OrderedRuns base program ids items plan names members units order inits ownMembers ownPointers own
    after ∧ plan.Ran items names units

/-- Check the execution in dependency order, with the initial values of the plan. -/
theorem OrderedRuns.replay
    (claim : OrderedRuns base program ids items plan names members units order inits ownMembers
      ownPointers own after)
    (fuel : Nat) (checked : CellReplay.fromPlan plan items names fuel units = true) :
    EvaluatedOrderedRuns base program ids items plan names members units order inits ownMembers
      ownPointers own after :=
  ⟨claim, CellReplay.fromPlan_sound checked⟩

end
end CertiLean.EndToEnd
