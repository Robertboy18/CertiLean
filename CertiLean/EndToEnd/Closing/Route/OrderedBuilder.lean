import CertiLean.EndToEnd.Closing.Route.OrderedStages
import CertiLean.EndToEnd.Closing.Route.BuilderRuns
import CertiLean.EndToEnd.Closing.Route.OrderedRuns

/-! # A checked reader after direct stores and once calls with static closures -/

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- A source and Clight initializer sequence with a fixed map of function pointers.
Keep the final heap relation and value types for callers that allocate their own objects. -/
def OrderedBuilderRun (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (ids : ProjectionHeaderClight.Identifiers)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident)) (codes : Name → Value)
    (order : InitializerOrder) (own : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (scalars : Bool) (need : RouteConfig) (after : AfterCells) : Prop :=
  let statics := plan.statics items names
  let available := statics.pointers ++ order.assignments.map CellUnit.pointer
  let filledCells := order.cells.map (·.cell)
  let reserved := constantReserved program.input statics.pointers statics.address
    order.assignments order.cells
  units = order.units ∧
  (own ⊆ members ∧ pointers ⊆ available ∧ cells ⊆ filledCells) ∧
  ∃ memory start value state world filled fuel,
    let ghost := (MpzGhost.withMalloc start plan.state.heap).headed
    plan.Start program.input items codes reserved start plan.state memory ∧
    (∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1)) ∧
    CellReplay.Replayed (CellBuilder.orderedReplay start.sourceNext fuel) value units plan.state state ∧
    order.Called program (contractArrayRuntimeOver (base ghost) ghost) inits value
      memory filled ∧
    ClosureCallerReady ids codes world state filled reserved ∧
    Closing.TablesWarm members program.input available filledCells value
      reserved world filled ∧
    (scalars = true → ScalarHeapReady world state filled) ∧
    (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) ∧
    TieHeld ids reserved 0 (RouteTie need codes (RouteStrings program) ghost start)
      world state filled ∧
    (∀ block, reserved block → filled.validBlock block) ∧
    after value reserved world state filled

/-- Initialization and the reader use the same program pointers. Pointers for names
outside the program are arbitrary, so callers may supply their own closures. -/
def OrderedBuilderRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (ids : ProjectionHeaderClight.Identifiers)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident)) (context : Direct.Context)
    (order : InitializerOrder) (own : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (scalars : Bool) (need : RouteConfig) (after : ReaderAtCodes) : Prop :=
  ∀ other : Name → Value,
    let codes := codePointerMap program context other
    OrderedBuilderRun base program items ids plan names members units inits codes order own
      pointers cells scalars need (after codes)

/-- Run all initializers in dependency order from the checked static plan. -/
def CellBuilder.checkOrdered (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit) : Bool :=
  (CellReplay.runWith (orderedReplay plan.positions.length fuel) fuel (names.map Prod.fst)
    (plan.value items names) plan.state units).isSome

/-- Every initializer is certified at the same code map as the reader. The direct
stores and once calls execute in the source dependency order. -/
theorem OrderedBuilderRuns.checked {need : RouteConfig}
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
    {decls : List (Decl .impure)}
    (ready : ∀ other, CellBuilder.Ordered need (codePointerMap input.program context other)
      base input.program projectionIds decls inits members pointers [] order)
    {fuel : Nat}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context projectionIds own)
    (replay : CellBuilder.checkOrdered plan input.programCertificate.surfaceUnit.items
      names fuel units = true) :
    OrderedBuilderRuns base input.program input.programCertificate.surfaceUnit.items projectionIds
      plan names members units inits context order ownMembers ownPointers own scalars need after := by
  subst pointers units
  intro other
  have atCodes := codePointers_codePointerMap input.program context other
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  let reserved := constantReserved input.program.input statics.pointers statics.address
    order.assignments order.cells
  obtain ⟨memory, first, start, old, held, valid, placed⟩ :=
    input.constantStartAt need projectionIds (constants := order.assignments) (cells := order.cells)
      sound (named.codesAt atCodes) reads disjoint
  obtain ⟨⟨value, state⟩, ran⟩ := Option.isSome_iff_exists.mp replay
  obtain ⟨kept, runs⟩ := CellReplay.runWith_sound ran
  rw [← start.2.1.sourceNext_eq] at runs
  have same : ∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1) := by
    intro p mem
    obtain ⟨_, inside, rfl⟩ := List.mem_map.mp mem
    exact kept _ (List.mem_map_of_mem inside)
  obtain ⟨types, slots⟩ := of_constantCheck start.1 checked
  obtain ⟨unique, distinct, separate⟩ := List.nodup_append.mp apart
  have values := GroundStatics.placedValues placed same
  have globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      b.toNat < first.targetNext.toNat := by
    rw [← held.relation.targetNext_eq]
    exact fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup start.1 symbol
  rw [List.map_append, List.map_append, List.nodup_append] at distinctNames
  have framed := MpzGhost.withMalloc_framed first plan.state.heap
  have steps := CellBuilder.orderedStages (heap := plan.state.heap) all globals runs (ready other)
  obtain ⟨world, last, called, tied, good, tables, typed⟩ :=
    InitializerOrder.runStages framed steps.launch unique types distinct
      (fun static listed cell member =>
        let h := separate _ (List.mem_map_of_mem listed)
        ⟨h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_self⟩),
          h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩)
      nofun (.refl _) old held valid (fun member h => values.placedAt
        (Closing.Input.of_tableObjectsCheck objectsChecked member h))
      (.nil rfl) (slots _ _ _ _)
      (fun u h t => (Closing.Input.coldUnit start.1 defined distinctNames.2.1 first _ _ value
        u h t).mono fun _ => .inl)
  have caller : ClosureCallerReady projectionIds (codePointerMap input.program context other)
      world state last reserved :=
    ⟨tied.relation, tied.counts, tied.tied.closureHeap all.2.2⟩
  exact ⟨rfl, within, memory, first, value, state, world, last, fuel, start, same, runs, called.uniform,
    caller, tables, (fun on => tied.tied.scalarHeap (layout.trans on)),
    (fun c h => typed c (within.2.2 h)), tied, good,
    reader _ atCodes (fun c h => typed c (within.2.2 h)) caller framed tied good⟩

end CertiLean.EndToEnd
