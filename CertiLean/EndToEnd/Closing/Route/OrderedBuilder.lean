module

public import CertiLean.EndToEnd.Closing.Route.BuilderRuns
public import CertiLean.EndToEnd.Closing.Route.OrderedRuns
public import CertiLean.EndToEnd.Closing.Route.OrderedStages

/-! # A checked reader after direct stores and once calls that read or build closures -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

section ReaderArguments

variable (leaf : CellBuilder.Leaf CellReplay.Cached)
    (calls : StartupCalls) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram)
    (items : List Surface.ExternalItem) (ids : ProjectionHeaderClight.Identifiers)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident)) (codes : Name → Value)
    (context : Direct.Context)
    (arities : CellUnit → GlobalInfo) (order : InitializerOrder) (own : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (scalars : Bool) (need : RouteConfig)

/-- A source and Clight sequence of direct stores and once initializers with a fixed map of function pointers
(`BuilderEnd`). The relation `calls` says how the initializers are called in C. -/
def StartupBuilderRunOver (after : AfterCells) : Prop :=
  let statics := plan.statics items names
  let available := statics.pointers ++ order.assignments.map CellUnit.pointer
  let filledCells := order.cells.map (·.cell)
  units = order.units ∧
  (own ⊆ members ∧ pointers ⊆ available ∧ cells ⊆ filledCells) ∧
  BuilderEndOver leaf base program items ids plan names members units codes arities
    (constantReserved program.input statics.pointers statics.address order.assignments order.cells)
    available filledCells (fun runtime value => calls program runtime inits value order)
    cells scalars need after

/-- Initialization and reader with ordinary primitives. -/
def StartupBuilderRun := StartupBuilderRunOver CellBuilder.ordinary

/-- Initialization and the reader use the same program pointers. Pointers for names
outside the program are arbitrary, so callers may supply their own closures. -/
def StartupBuilderRunsOver (after : ReaderAtCodes) : Prop :=
  ∀ other : Name → Value,
    let codes := codePointerMap program context other
    StartupBuilderRunOver leaf calls base program items ids plan names members units inits codes arities
      order own pointers cells scalars need (after codes)

end ReaderArguments

/-- The ordinary claim for all assignments of extra code pointers. -/
def StartupBuilderRuns := StartupBuilderRunsOver CellBuilder.ordinary

/-- `StartupBuilderRun` where the runtime of the reader serves every call (`InitializerOrder.Called`). -/
def OrderedBuilderRun := StartupBuilderRun InitializerOrder.Called

/-- `StartupBuilderRuns` where the runtime of the reader serves every call (`InitializerOrder.Called`). -/
def OrderedBuilderRuns := StartupBuilderRuns InitializerOrder.Called

section

variable {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    {context : Direct.Context} (named : plan.Named context)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (slotsChecked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}

include sound named reads table objectsChecked sequence slotsChecked disjoint defined distinctNames
  apart all

/-- The direct stores and once calls execute in the source dependency order. The premise `launch`
gives the C calls for a successful replay from the initial memory, where the first call may use
the globals as the program initializes them (`InitializerOrder.Launch`). -/
theorem StartupBuilderRunsOver.of_launch (leaf : CellBuilder.Leaf CellReplay.Cached)
    {calls : StartupCalls} {arities : CellUnit → GlobalInfo}
    {fuel : Nat}
    (put : ∀ runtime value memory last,
      order.Called input.program runtime inits value memory last →
        calls input.program runtime inits value order memory last)
    (launch : ∀ (other : Name → Value) (entry : BlockAllocation) (reserved : Block → Prop)
        (memory : Memory.State) (value : Name → SourceValue) (final : CellReplay.Cached),
      Global.initialMemory input.program.input = some memory →
      (∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
        b.toNat < entry.targetNext.toNat) →
      CellReplay.Replayed (CellBuilder.replayUsing leaf.eval entry.sourceNext fuel arities) value order.units
        (CellReplay.Cached.ofState plan.state) final →
      let ghost := MpzGhost.withMalloc entry plan.state.heap
      order.Launch need (codePointerMap input.program context other) (RouteStrings input.program)
        ghost entry entry input.program (base ghost.headed) projectionIds inits members value
        pointers [] plan.state (CellReplay.Stored.view final) reserved entry memory)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context projectionIds own)
    (replay : leaf.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    StartupBuilderRunsOver leaf calls base input.program input.programCertificate.surfaceUnit.items
      projectionIds plan names members units inits context arities order ownMembers ownPointers own
      scalars need after := by
  subst pointers units
  intro other
  have atCodes := codePointers_codePointerMap input.program context other
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  let reserved := constantReserved input.program.input statics.pointers statics.address
    order.assignments order.cells
  refine ⟨rfl, within, fun digits => ?_⟩
  obtain ⟨memory, first, table, start, old, held, valid, placed⟩ :=
    input.constantStartAt digits need projectionIds (constants := order.assignments)
      (cells := order.cells) sound (named.codesAt atCodes) reads disjoint
  subst table
  rw [CellBuilder.Leaf.check, CellBuilder.cachedUsing_eq,
    StaticPlan.replayValue_eq, StaticPlan.replayState_eq] at replay
  obtain ⟨⟨value, final⟩, ran⟩ := Option.isSome_iff_exists.mp replay
  obtain ⟨kept, runs⟩ := CellReplay.runWith_sound ran
  rw [← start.2.1.sourceNext_eq] at runs
  have same : ∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1) := by
    intro p mem
    obtain ⟨_, inside, rfl⟩ := List.mem_map.mp mem
    exact kept _ (List.mem_map_of_mem inside)
  obtain ⟨types, slots⟩ := of_constantCheck start.1 slotsChecked
  obtain ⟨unique, distinct, separate⟩ := List.nodup_append.mp apart
  have values := GroundStatics.placedValues placed same
  have globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      b.toNat < first.targetNext.toNat := by
    rw [← held.relation.targetNext_eq]
    exact fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup start.1 symbol
  rw [List.map_append, List.map_append, List.nodup_append] at distinctNames
  have framed := MpzGhost.withMalloc_framed first plan.state.heap
  obtain ⟨world, last, called, tied, good, tables, typed⟩ :=
    InitializerOrder.runStages framed (launch other first reserved memory value final start.1 globals
      runs) unique types distinct
      (fun static listed cell member =>
        let h := separate _ (List.mem_map_of_mem listed)
        ⟨h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_self⟩),
          h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩)
      nofun (.refl _) old held valid (fun member h => values.placedAt
        (Closing.Input.of_tableObjectsCheck objectsChecked member h))
      (.nil rfl) (slots _ _ _ _)
      (fun u h t => (Closing.Input.coldUnit start.1 defined distinctNames.2.1 first _ _ value
        u h t).mono fun _ => .inl)
  have tied := tied.withDigits first.digits
  have caller : ClosureCallerReady projectionIds (codePointerMap input.program context other)
      (world.withDigits first.digits) (CellReplay.Stored.view final) last reserved :=
    ⟨tied.relation, tied.counts, tied.tied.closureHeap all.2.2.1⟩
  exact ⟨memory, first, value, final, world.withDigits first.digits, last, fuel, rfl, rfl, start, same,
    runs,
    put _ _ _ _ called, caller, tables, (fun on => tied.tied.scalarHeap (layout.trans on)),
    (fun c h => typed c (within.2.2 h)), tied, good,
    reader _ atCodes (fun c h => typed c (within.2.2 h)) caller tied good⟩

/-- Specialize the launch construction to the portable source machine. -/
theorem StartupBuilderRuns.of_launch {calls : StartupCalls} {arities : CellUnit → GlobalInfo}
    {fuel : Nat}
    (put : ∀ runtime value memory last,
      order.Called input.program runtime inits value memory last →
        calls input.program runtime inits value order memory last)
    (launch : ∀ (other : Name → Value) (entry : BlockAllocation) (reserved : Block → Prop)
        (memory : Memory.State) (value : Name → SourceValue) (final : CellReplay.Cached),
      Global.initialMemory input.program.input = some memory →
      (∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
        b.toNat < entry.targetNext.toNat) →
      CellReplay.Replayed (CellBuilder.replay entry.sourceNext fuel arities) value order.units
        (CellReplay.Cached.ofState plan.state) final →
      let ghost := MpzGhost.withMalloc entry plan.state.heap
      order.Launch need (codePointerMap input.program context other) (RouteStrings input.program)
        ghost entry entry input.program (base ghost.headed) projectionIds inits members value
        pointers [] plan.state (CellReplay.Stored.view final) reserved entry memory)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context projectionIds own)
    (replay : CellBuilder.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    StartupBuilderRuns calls base input.program input.programCertificate.surfaceUnit.items
      projectionIds plan names members units inits context arities order ownMembers ownPointers own
      scalars need after := by
  rw [CellBuilder.check, CellReplay.smallSteps_eq] at replay
  exact StartupBuilderRunsOver.of_launch sound named reads table objectsChecked sequence
    slotsChecked disjoint defined distinctNames apart all CellBuilder.ordinary put launch
    within layout reader replay

/-- Every initializer is certified at the same code map as the reader. The direct
stores and once calls execute in the source dependency order. -/
theorem StartupBuilderRunsOver.checked (leaf : CellBuilder.Leaf CellReplay.Cached)
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    (ready : ∀ other, CellBuilder.OrderedOver leaf.basis need (codePointerMap input.program context other)
      arities base input.program projectionIds decls inits members pointers [] order)
    {fuel : Nat}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context projectionIds own)
    (replay : leaf.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    StartupBuilderRunsOver leaf InitializerOrder.Called base input.program input.programCertificate.surfaceUnit.items projectionIds
      plan names members units inits context arities order ownMembers ownPointers own scalars need after :=
  StartupBuilderRunsOver.of_launch sound named reads table objectsChecked sequence
    slotsChecked disjoint defined distinctNames apart all leaf (fun _ _ _ _ called => called)
    (fun other _ _ _ _ _ _ globals runs =>
      (leaf.orderedStages all globals runs (ready other)).launch)
    within layout reader replay

/-- The original ordered startup rule, using ordinary primitive calls. -/
theorem OrderedBuilderRuns.checked
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    (ready : ∀ other, CellBuilder.Ordered need (codePointerMap input.program context other)
      arities base input.program projectionIds decls inits members pointers [] order)
    {fuel : Nat}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context projectionIds own)
    (replay : CellBuilder.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    OrderedBuilderRuns base input.program input.programCertificate.surfaceUnit.items projectionIds
      plan names members units inits context arities order ownMembers ownPointers own scalars need after := by
  rw [CellBuilder.check, CellReplay.smallSteps_eq] at replay
  exact StartupBuilderRunsOver.checked sound named reads table objectsChecked sequence
    slotsChecked disjoint defined distinctNames apart all CellBuilder.ordinary ready within
    layout reader replay

end

end CertiLean.EndToEnd
