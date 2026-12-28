/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.Reader

/-! # Reading a checked file with fresh thunk or reference roots -/

@[expose] public section

namespace CertiLean.EndToEnd.CellPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Replay from the existing static plan. The ordinary runner keeps
the name checks, earlier values, and the same fuel at each call. -/
noncomputable def check (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (order : InitializerOrder)
    (arities : CellUnit → GlobalInfo)
    (verify : (Name → SourceValue) → CellReplay.Cached → Bool) : Bool :=
  (CellReplay.runWith
    (prepare (order.assignments.map fun u => u.cell.1)
      (CellBuilder.cachedUsing step plan.positions.length fuel arities))
    fuel (names.map Prod.fst) (plan.replayValue items names)
    (CellReplay.Cached.ofState plan.replayState) order.units).any (fun p => verify p.1 p.2)

/-- The source and Clight executions begin at the recorded plan and
initial memory. Each direct store has its usual mark and each once
call has the concrete mark relation of this module. The reader uses
the same code pointers and all of its own initialized tables. -/
def Runs (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (arities : CellUnit → GlobalInfo) (own : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (ids : ProjectionHeaderClight.Identifiers) (base : MpzGhost → Runtime.Interface)
    (need : RouteNeeds) (after : AfterCells) : Prop :=
  let p := input.program.input
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  let available := statics.pointers ++ order.assignments.map CellUnit.pointer
  let filled := order.cells.map (·.cell)
  let reserve := constantReserved p statics.pointers statics.address order.assignments order.cells
  units = order.units ∧ (own ⊆ members ∧ pointers ⊆ available ∧ cells ⊆ filled) ∧
  ∃ drops : need.drops = true, ∀ digits : DigitTable, ∃ orig first value final world last fuel,
    let ghost := (MpzGhost.withMalloc first plan.state.heap).headed
    let state := CellReplay.Stored.view (σ := CellReplay.Cached) final
    first.digits = digits ∧ world.digits = digits ∧
    plan.Start p items codes reserve first plan.state orig ∧
    (∀ x ∈ statics.pointers, value x.1 = .heap (statics.address x.1)) ∧
    CellReplay.Replayed (prepare (order.assignments.map fun u => u.cell.1)
      (replay first.sourceNext fuel arities)) value units
      (CellReplay.Cached.ofState plan.state) final ∧
    SourceRuns arities value order plan.state state ∧
    InitializerOrder.CalledWith (method need drops) input.program (base ghost)
      inits value (base ghost) order orig last ∧
    TieHeld ids reserve 0 (RouteTie need codes (RouteStrings input.program) ghost first)
      world state last ∧
    Closing.TablesWarm members p available filled value reserve world last ∧
    (∀ c ∈ filled, GeneratedValueType (value c.1) c.2.1) ∧
    (∀ b, reserve b → last.validBlock b) ∧
    after value reserve world state last

/-- Give the reader the actual final world. No imported cell or
postulated mark is required for any initializer. -/
theorem checked {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {projectionIds : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)}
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
      ((order.cells.map (·.cell)).map fun e => (e.1, e.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    (ready : ∀ other, CellBuilder.Ordered need (codePointerMap input.program context other)
      arities base input.program projectionIds decls inits members pointers [] order)
    {fuel : Nat}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (noWrites : need.byteWrites = false)
    (drops : need.drops = true)
    {verify : (Name → SourceValue) → CellReplay.Cached → Bool}
    {after : (Name → Value) → AfterCells}
    (reader : ∀ other, Ready need.toRouteNeeds (codePointerMap input.program context other)
      input.program ownMembers ownPointers own verify (after other))
    (replayed : check plan input.programCertificate.surfaceUnit.items names fuel order arities
      verify = true) :
    ∀ other, Runs (codePointerMap input.program context other) input plan names members units order
      inits arities ownMembers ownPointers own projectionIds base need.toRouteNeeds (after other) := by
  subst pointers units
  cases need with
  | mk layout writes =>
  change writes = false at noWrites
  subst writes
  intro other
  have atCodes := codePointers_codePointerMap input.program context other
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  let reserved := constantReserved input.program.input statics.pointers statics.address
    order.assignments order.cells
  refine ⟨rfl, within, drops, fun digits => ?_⟩
  obtain ⟨memory, first, table, start, old, held, valid, placed⟩ :=
    input.constantStartAt digits layout projectionIds (constants := order.assignments)
      (cells := order.cells) sound (named.codesAt atCodes) reads disjoint
  subst table
  rw [check, CellBuilder.cachedUsing_eq,
    StaticPlan.replayValue_eq, StaticPlan.replayState_eq] at replayed
  obtain ⟨⟨value, final⟩, ran, verified⟩ := (Option.any_eq_true _ _).mp replayed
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
  obtain ⟨source, stages⟩ := launch (heap := plan.state.heap) (fuel := fuel) (arities := arities)
    (direct := order.assignments.map fun u => u.cell.1) all drops globals
    (fun _ h => List.mem_map_of_mem h) runs (ready other)
  have framed := MpzGhost.withMalloc_framed first plan.state.heap
  obtain ⟨world, last, called, tied, good, tables, typed, _⟩ :=
    InitializerOrder.runStagesUsing framed (@stages reserved first memory) unique types distinct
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
  have heap := TieHeld.heapHeld (digits := first.digits) tied good
  refine ⟨memory, first, value, final, world.withDigits first.digits, last, fuel, rfl, rfl,
    start, same, runs, source, called, tied, tables, typed, good, reader other verified ?_⟩
  exact ⟨fun c h => typed c (within.2.2 h), heap, tables.subset within.1 within.2.1 within.2.2⟩

end CertiLean.EndToEnd.CellPublication
