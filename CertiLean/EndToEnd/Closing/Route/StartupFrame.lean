/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Order
public import CertiLean.EndToEnd.Closing.Route.RunStatic

/-! # Reserved globals during ordered initialization

The writable slots may include more than the initialized tables. Keep every
other reserved global unchanged, including its contents and permissions.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Execute the checked publication walk, keeping its pre-mark state for
the final lazy slot. The layout uses the initial allocation's digits. -/
theorem StaticPlan.Start.runPublished {input : Closing.Input} {plan : StaticPlan}
    {names : List (Name × String)} {members : List Closing.Input} {order : InitializerOrder}
    {codes : Name → Value} {reserve : Block → Prop} {first : BlockAllocation}
    {memory : Memory.State} {value : Name → SourceValue} {final : CertiLean.Runtime.State}
    {need : RouteConfig} {method : CellWalk need}
    {ids : ProjectionHeaderClight.Identifiers}
    {boot runtime : Runtime.Interface} {inits : List (Name × Clight.Ident)}
    (start : plan.Start input.program.input input.programCertificate.surfaceUnit.items
      codes reserve first plan.state memory)
    (objects : Closing.Input.tableObjectsCheck members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers = true)
    (checked : constantCheck input members order.assignments = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun c => (c.1, c.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      (((statics.pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
        ((order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2])).Nodup)
    (more : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      ∀ b, constantReserved input.program.input statics.pointers statics.address
        order.assignments order.cells b → reserve b)
    (placed : (plan.statics input.programCertificate.surfaceUnit.items names).Placed
      input.program.input reserve first memory)
    (same : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      ∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1))
    (launch : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      let ghost := MpzGhost.withMalloc first plan.state.heap
      InitializerOrder.LaunchUsing method codes (RouteStrings input.program) ghost first first
        input.program runtime ids inits members value boot statics.pointers [] order
        plan.state final reserve first memory) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    ∃ world last, world.digits = first.digits ∧
      order.CalledWith method input.program runtime inits value boot memory last ∧
      TieHeld ids reserve 0 (RouteTie need codes (RouteStrings input.program)
        first.digits.ghost first) world final last ∧
      (∀ b, reserve b → last.validBlock b) ∧
      Closing.TablesWarm members input.program.input
        (statics.pointers ++ order.assignments.map CellUnit.pointer)
        (order.cells.map (·.cell)) value reserve world last ∧
      (∀ c ∈ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1) ∧
      (∀ n, order.finalCell? = some n → method.Published ids reserve
        (RouteTie need codes (RouteStrings input.program) first.digits.ghost first)
        input.program.input (value n) world final last) ∧
      ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b → reserve b →
        (∀ u ∈ order.assignments, id ≠ u.pointer.2) →
        (∀ u ∈ order.cells, id ≠ u.cell.2.2.1 ∧ id ≠ u.cell.2.2.2) →
        memory.AgreesAt last b := by
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  obtain ⟨types, slots⟩ := of_constantCheck start.1 checked
  obtain ⟨unique, distinct, separate⟩ := List.nodup_append.mp apart
  have values := GroundStatics.placedValues placed same
  rw [List.map_append, List.map_append, List.nodup_append] at distinctNames
  have world := start.2.1
  have outside := start.2.2.1
  have held : TieHeld ids reserve 0 (RouteTie need codes (RouteStrings input.program)
      (MpzGhost.withMalloc first plan.state.heap).headed first) first plan.state memory :=
    ⟨world.relation (fun a h inReserve => (outside _ inReserve).2 a h rfl),
      world.countsReady 0, world.writerTie (input := input) start.1 _ _ _⟩
  obtain ⟨w, last, called, tied, good, tables, typed, _, pub, frame⟩ :=
    InitializerOrder.runStagesPublished (MpzGhost.withMalloc_framed first plan.state.heap)
      launch unique types distinct
      (fun static listed cell member =>
        let h := separate _ (List.mem_map_of_mem listed)
        ⟨h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_self⟩),
          h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩)
      nofun (.refl _) (fun _ below => world.persistent below) held
      (fun b inside => (outside b inside).1)
      (fun member h => values.placedAt (Closing.Input.of_tableObjectsCheck objects member h))
      (.nil rfl) (by
        intro u h t
        obtain ⟨b, symbol, inside, access⟩ :=
          slots statics.pointers statics.address order.cells value u h t
        exact ⟨b, symbol, more _ inside, access⟩)
      (fun u h t => (Closing.Input.coldUnit start.1 defined distinctNames.2.1 first
        statics.pointers statics.address value u h t).mono (fun b inside => more b (.inl inside)))
  refine ⟨w.withDigits first.digits, last, rfl, called, tied.withDigits first.digits,
    good, tables, typed, ?_, frame⟩
  intro n last
  obtain ⟨s, m, target, slot, cell, mark, initial, related, slotIn, cellIn, stores⟩ := pub n last
  exact ⟨s, m, target, slot, cell, mark, initial.withDigits first.digits, related, slotIn, cellIn,
    stores⟩

/-- Execute all stages at the given static world, retaining any additional
reserved blocks. The final allocation uses the original digit table. -/
theorem StaticPlan.Start.runFramed {input : Closing.Input} {plan : StaticPlan}
    {names : List (Name × String)} {members : List Closing.Input} {order : InitializerOrder}
    {codes : Name → Value} {reserve : Block → Prop} {first : BlockAllocation}
    {memory : Memory.State} {value : Name → SourceValue} {final : CertiLean.Runtime.State}
    {need : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}
    {boot runtime : Runtime.Interface} {inits : List (Name × Clight.Ident)}
    (start : plan.Start input.program.input input.programCertificate.surfaceUnit.items
      codes reserve first plan.state memory)
    (objects : Closing.Input.tableObjectsCheck members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers = true)
    (checked : constantCheck input members order.assignments = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun c => (c.1, c.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      (((statics.pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
        ((order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2])).Nodup)
    (more : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      ∀ b, constantReserved input.program.input statics.pointers statics.address
        order.assignments order.cells b → reserve b)
    (placed : (plan.statics input.programCertificate.surfaceUnit.items names).Placed
      input.program.input reserve first memory)
    (same : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      ∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1))
    (launch : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      let ghost := MpzGhost.withMalloc first plan.state.heap
      InitializerOrder.LaunchWith need codes (RouteStrings input.program) ghost first first
        input.program boot runtime ids inits members value statics.pointers [] order
        plan.state final reserve first memory) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    ∃ world last, world.digits = first.digits ∧
      order.Started input.program boot runtime inits value memory last ∧
      TieHeld ids reserve 0 (RouteTie need codes (RouteStrings input.program)
        first.digits.ghost first) world final last ∧
      (∀ b, reserve b → last.validBlock b) ∧
      Closing.TablesWarm members input.program.input
        (statics.pointers ++ order.assignments.map CellUnit.pointer)
        (order.cells.map (·.cell)) value reserve world last ∧
      (∀ c ∈ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1) ∧
      ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b → reserve b →
        (∀ u ∈ order.assignments, id ≠ u.pointer.2) →
        (∀ u ∈ order.cells, id ≠ u.cell.2.2.1 ∧ id ≠ u.cell.2.2.2) →
        memory.AgreesAt last b := by
  obtain ⟨w, m, digits, calls, tied, valid, tables, types, _, frame⟩ :=
    start.runPublished (input := input) (order := order) (names := names)
      objects checked defined distinctNames apart more placed same launch.ordinary
  exact ⟨w, m, digits, calls.ordinary, tied, valid, tables, types, frame⟩

end CertiLean.EndToEnd
