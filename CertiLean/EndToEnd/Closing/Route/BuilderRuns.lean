module

public import CertiLean.EndToEnd.Closing.FilledClosures
public import CertiLean.EndToEnd.Closing.Route.BuilderStages
public import CertiLean.EndToEnd.Closing.Route.CellSmall
public import CertiLean.EndToEnd.Closing.Route.CellState
public import CertiLean.EndToEnd.Closing.Static.Filled

/-! # Calling a reader after closure-building once initializers -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Use the initializer's own partial application arities for its source steps. -/
def CellBuilder.arities (table : List (Name × GlobalInfo)) (unit : CellUnit) : GlobalInfo :=
  (table.lookup unit.cell.1).getD (GlobalInfo.ofDecls unit.calls)

/-- A reader works in any heap left by the initializers. Keep their code map,
including its entries for any closures that they allocated. -/
def ReaderAtCodes.Ready (after : ReaderAtCodes) (need : RouteConfig) (program : CheckedProgram)
    (context : Direct.Context) (ids : ProjectionHeaderClight.Identifiers)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Prop :=
  ∀ (codes : Name → Value), CodePointers program context codes →
    ∀ ⦃value : Name → SourceValue⦄ ⦃reserved : Block → Prop⦄
      ⦃entry world : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
      (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) →
      ClosureCallerReady ids codes world state memory reserved →
      TieHeld ids reserved 0 (RouteTie need codes (RouteStrings program) world.digits.ghost entry)
        world state memory →
      (∀ block, reserved block → memory.validBlock block) →
      after codes value reserved world state memory

section Reader

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {context : Direct.Context} {ids : ProjectionHeaderClight.Identifiers}
  {own : List Closing.Input} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
  {fn : Clight.Function} {decl : Decl .impure} {code : Code .impure}
  {externs : Source.Model.Externs} {smallTags scalars : Bool}

/-- A closure builder can keep using the established map after startup. -/
theorem RouteBuiltModuleCallRefines.onCodes (layout : need.scalars = scalars)
    (reader : ∀ value : Name → SourceValue,
      (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) →
      RouteBuiltModuleCallRefines need base program context ids own pointers cells value globals
        P fn decl code externs smallTags) :
    (ReaderAtCodes.plain base program ids own pointers cells globals P fn decl code externs
      smallTags scalars).Ready need program context ids cells :=
  fun codes atCodes _ _ _ _ _ _ typed caller held valid =>
    (reader _ typed codes atCodes).runsAfterCodes layout caller held valid

/-- A reader independent of the code map works with the map established at startup. -/
theorem RouteTablesModuleCallRefinesOver.onCodes (layout : need.scalars = scalars)
    (context : Direct.Context)
    (reader : ∀ value : Name → SourceValue,
      (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) →
      RouteTablesModuleCallRefinesOver need base program ids own pointers cells value P
        fn decl code externs smallTags) :
    (ReaderAtCodes.plain base program ids own pointers cells (GlobalInfo.ofDecls P) P fn decl code
      externs smallTags scalars).Ready need program context ids cells :=
  RouteBuiltModuleCallRefines.onCodes layout fun value typed codes _ => reader value typed codes

/-- For a reader that applies closures, preserve the condition on external calls
at every nesting depth. Only the filled-heap and code-pointer obligations are discharged. -/
theorem RouteClosuresModuleCallRefines.onCodes (layout : need.scalars = scalars)
    (reader : ∀ value : Name → SourceValue,
      (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) →
      RouteClosuresModuleCallRefines need base program context ids own pointers cells value globals
        built P fn decl code externs smallTags) :
    (ReaderAtCodes.applications need base program ids own pointers cells globals built P fn decl code
      externs smallTags scalars).Ready need program context ids cells :=
  fun codes atCodes _ _ _ _ _ _ typed caller held valid
      warm transport mono placed calls depth foreign =>
    (reader _ typed codes atCodes warm transport mono placed calls depth foreign).runsAfterCodes
      layout caller held valid

end Reader

/-- What a sequence of initializers that can build closures leaves for a reader: their replay in the source, the
C calls `called`, and the final memory with the heap relation and the value types that callers need who allocate
their own objects. `reserved` holds the blocks of the static objects and of the slots, `available` the pointers of the
tables and `filledCells` the cells that are filled. The map `codes` of the function pointers is fixed. The statement
holds at every table of digits, which is the same for the initializers and for the reader. -/
def BuilderEndOver (leaf : CellBuilder.Leaf CellReplay.Cached)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (ids : ProjectionHeaderClight.Identifiers)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (codes : Name → Value) (arities : CellUnit → GlobalInfo)
    (reserved : Block → Prop) (available : List (Name × Clight.Ident))
    (filledCells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (called : Runtime.Interface → (Name → SourceValue) → Memory.State → Memory.State → Prop)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (scalars : Bool) (need : RouteConfig) (after : AfterCells) : Prop :=
  let statics := plan.statics items names
  ∀ digits : DigitTable, ∃ memory start value last world filled fuel,
    let ghost := (MpzGhost.withMalloc start plan.state.heap).headed
    let state := CellReplay.Stored.view (σ := CellReplay.Cached) last
    start.digits = digits ∧ world.digits = digits ∧
    plan.Start program.input items codes reserved start plan.state memory ∧
    (∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1)) ∧
    CellReplay.Replayed (CellBuilder.replayUsing leaf.eval start.sourceNext fuel arities) value units
      (CellReplay.Cached.ofState plan.state) last ∧
    called (base ghost) value memory filled ∧
    ClosureCallerReady ids codes world state filled reserved ∧
    Closing.TablesWarm members program.input available filledCells value reserved world filled ∧
    (scalars = true → ScalarHeapReady world state filled) ∧
    (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) ∧
    TieHeld ids reserved 0 (RouteTie need codes (RouteStrings program) ghost start)
      world state filled ∧
    (∀ block, reserved block → filled.validBlock block) ∧
    after value reserved world state filled

/-- What a successful replay of ordinary primitives leaves for the reader. -/
def BuilderEnd := BuilderEndOver CellBuilder.ordinary

section ReaderArguments

variable (leaf : CellBuilder.Leaf CellReplay.Cached)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (ids : ProjectionHeaderClight.Identifiers)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident)) (codes : Name → Value)
    (context : Direct.Context)
    (arities : CellUnit → GlobalInfo) (own : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (scalars : Bool) (need : RouteConfig)

/-- A source and Clight sequence of once initializers with a fixed map of function pointers (`BuilderEnd`). -/
def BuilderRunOver (after : AfterCells) : Prop :=
  let statics := plan.statics items names
  let filledCells := units.map (·.cell)
  (own ⊆ members ∧ pointers ⊆ statics.pointers ∧ cells ⊆ filledCells) ∧
  BuilderEndOver leaf base program items ids plan names members units codes arities
    (Closing.groundCellReserved program.input statics.pointers statics.address filledCells)
    statics.pointers filledCells
    (fun runtime value => InitializersCalled program runtime inits value filledCells)
    cells scalars need after

/-- A source execution and a C execution using ordinary primitives. -/
def BuilderRun := BuilderRunOver CellBuilder.ordinary

/-- Initialization and the reader use the same program pointers. Pointers for names
outside the program are arbitrary, so callers may supply their own closures. -/
def BuilderRunsOver (after : ReaderAtCodes) : Prop :=
  ∀ other : Name → Value,
    let codes := codePointerMap program context other
    BuilderRunOver leaf base program items ids plan names members units inits codes arities own
      pointers cells scalars need (after codes)

end ReaderArguments

/-- The ordinary builder theorem at every assignment of code pointers. -/
def BuilderRuns := BuilderRunsOver CellBuilder.ordinary

/-- Run all initializers in their order from the static plan, which determines both the initial heap and
the values read by the first one. The heap of the replay is a search tree. -/
noncomputable def CellBuilder.Leaf.check (leaf : CellBuilder.Leaf CellReplay.Cached)
    (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit)
    (arities : CellUnit → GlobalInfo) : Bool :=
  (CellReplay.runWith
    (cachedUsing leaf.eval plan.positions.length fuel arities)
    fuel (names.map Prod.fst)
    (plan.replayValue items names) (CellReplay.Cached.ofState plan.replayState) units).isSome

/-- The ordinary optimized check with a fast path for small results. -/
noncomputable def CellBuilder.check (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit)
    (arities : CellUnit → GlobalInfo) : Bool :=
  (CellReplay.runWith
    (cachedUsing (CellReplay.smallSteps CellReplay.primitiveAt) plan.positions.length fuel arities)
    fuel (names.map Prod.fst)
    (plan.replayValue items names) (CellReplay.Cached.ofState plan.replayState) units).isSome

/-- Instantiate the code map with the program symbols. Replay supplies the source executions
and the bounds for marking. The checked module certificates then give all the C calls. -/
theorem BuilderRunsOver.checked (leaf : CellBuilder.Leaf CellReplay.Cached)
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {ids : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    {context : Direct.Context} (named : plan.Named context)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {members : List Closing.Input}
    (objects : Closing.Input.tableObjectsCheck members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers = true)
    {units : List CellUnit}
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((units.map (·.cell)).map fun e => (e.1, e.2.2)) (OnceStatics.cellChunk (units.map (·.cell))) = true)
    (apart : plan.apartCheck input.programCertificate.surfaceUnit.items names
      (units.map (·.cell)) = true)
    (distinctNames : ((units.map (·.cell)).map (·.1)).Nodup)
    (distinct : ((units.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2]).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)} {decls : List (Decl .impure)}
    {arities : CellUnit → GlobalInfo}
    (ready : ∀ other, CellBuilder.SequenceOver leaf.basis need (codePointerMap input.program context other)
      arities base input.program ids decls inits members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers [] units)
    {fuel : Nat} {own : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : own ⊆ members ∧
      pointers ⊆ (plan.statics input.programCertificate.surfaceUnit.items names).pointers ∧
      cells ⊆ units.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context ids cells)
    (replay : leaf.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    BuilderRunsOver leaf base input.program input.programCertificate.surfaceUnit.items ids plan names
      members units inits context arities own pointers cells scalars need after := by
  intro other
  let codes := codePointerMap input.program context other
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  let reserved := Closing.groundCellReserved input.program.input statics.pointers statics.address
    (units.map (·.cell))
  refine ⟨within, fun digits => ?_⟩
  obtain ⟨memory, start, table, first, placed, globals⟩ := input.cellStart digits sound
    (named.codesAt (codePointers_codePointerMap input.program context other)) reads apart
  subst table
  obtain ⟨initialized, world, outside, _⟩ := first
  rw [CellBuilder.Leaf.check, CellBuilder.cachedUsing_eq,
    StaticPlan.replayValue_eq, StaticPlan.replayState_eq] at replay
  obtain ⟨⟨value, last⟩, ran⟩ := Option.isSome_iff_exists.mp replay
  obtain ⟨kept, runs⟩ := CellReplay.runWith_sound ran
  rw [← world.sourceNext_eq] at runs
  have same : ∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1) := by
    intro p mem
    obtain ⟨_, inside, rfl⟩ := List.mem_map.mp mem
    exact kept _ (List.mem_map_of_mem inside)
  have initial : (StaticValues.mk statics.pointers value).Placed input.program.input reserved
      start memory := by
    intro p mem
    obtain ⟨block, symbol, inside, allocated, load⟩ := placed p mem
    refine ⟨block, _, symbol, .inl inside, ?_, load, ?_⟩ <;> dsimp only <;> rw [same p mem]
    · trivial
    · exact EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩
  have caller := world.closureCallerReady (ids := ids) fun source below inside =>
    (outside _ inside).2 source below rfl
  have framed := MpzGhost.withMalloc_framed start plan.state.heap
  have held : TieHeld ids reserved 0 (RouteTie need codes (RouteStrings input.program)
      (MpzGhost.withMalloc start plan.state.heap).headed start) start plan.state memory :=
    ⟨caller.1, caller.2.1, world.writerTie (input := input) initialized _ _ _⟩
  have steps := leaf.stages (heap := plan.state.heap) all
    (fun id block symbol => by
      rw [← held.relation.targetNext_eq]
      exact globals id block symbol) runs (ready other)
  have separate : ∀ p ∈ statics.pointers, ∀ u ∈ units, p.2 ≠ u.cell.2.2.1 ∧ p.2 ≠ u.cell.2.2.2 := by
    intro p mem u inside
    obtain ⟨n, listed, rfl⟩ := List.mem_map.mp mem
    exact ((StaticPlan.of_apartCheck apart (List.mem_map_of_mem inside)).1 n listed).2
  obtain ⟨later, filled, _, called, final, valid, stillPlaced, warm, _, typed⟩ :=
    steps.calledAfter framed distinct separate nofun (.refl start)
      (fun _ below => world.persistent below) held (fun b h => (outside b h).1)
      (fun m h => initial.placedAt (Closing.Input.of_tableObjectsCheck objects m h)) (.nil rfl)
      (Closing.Input.coldUnit initialized checked distinctNames start _ _ value)
  have final := final.withDigits start.digits
  have ready : ClosureCallerReady ids codes (later.withDigits start.digits) (CellReplay.Stored.view last)
      filled reserved :=
    ⟨final.relation, final.counts, final.tied.closureHeap all.2.2.1⟩
  exact ⟨memory, start, value, last, later.withDigits start.digits, filled, fuel, rfl, rfl,
    ⟨initialized, world, outside, rfl⟩,
    same, runs, called, ready, ⟨stillPlaced, warm.warm⟩,
    (fun on => final.tied.scalarHeap (layout.trans on)),
    (fun c h => typed c (within.2.2 h)), final, valid,
    reader codes (codePointers_codePointerMap _ _ _) (fun c h => typed c (within.2.2 h))
      ready final valid⟩

/-- Ordinary initializer simulation with the small-step optimization removed by equality. -/
theorem BuilderRuns.checked {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {ids : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    {context : Direct.Context} (named : plan.Named context)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {members : List Closing.Input}
    (objects : Closing.Input.tableObjectsCheck members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers = true)
    {units : List CellUnit}
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((units.map (·.cell)).map fun e => (e.1, e.2.2)) (OnceStatics.cellChunk (units.map (·.cell))) = true)
    (apart : plan.apartCheck input.programCertificate.surfaceUnit.items names
      (units.map (·.cell)) = true)
    (distinctNames : ((units.map (·.cell)).map (·.1)).Nodup)
    (distinct : ((units.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2]).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)} {decls : List (Decl .impure)}
    {arities : CellUnit → GlobalInfo}
    (ready : ∀ other, CellBuilder.Sequence need (codePointerMap input.program context other)
      arities base input.program ids decls inits members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers [] units)
    {fuel : Nat} {own : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : own ⊆ members ∧
      pointers ⊆ (plan.statics input.programCertificate.surfaceUnit.items names).pointers ∧
      cells ⊆ units.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context ids cells)
    (replay : CellBuilder.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    BuilderRuns base input.program input.programCertificate.surfaceUnit.items ids plan names
      members units inits context arities own pointers cells scalars need after := by
  rw [CellBuilder.check, CellReplay.smallSteps_eq] at replay
  exact BuilderRunsOver.checked CellBuilder.ordinary sound named reads objects checked apart
    distinctNames distinct all ready within layout reader replay

end CertiLean.EndToEnd
