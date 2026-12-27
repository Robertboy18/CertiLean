/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.FilledCells
public import CertiLean.EndToEnd.Closing.Static.ByteArea
public import CertiLean.EndToEnd.Closing.Static.Runs

/-!
# Filled once cells beside the statics of the program

A function whose module reads once cells has its claim after their initializers
(`EndToEnd.FilledCellRuns`), which run from the initial memory. The world of that claim holds
strings and constructors without scalar fields. This module starts from the world of the statics of
a plan (`EndToEnd.StaticPlan`), which holds closed terms of every kind of static object.

* `StaticPlan.closureFree`: no static of the plan is a closure. The initializers are certified at
  the code map `noCode`, at which no heap has a closure (`EmbeddedClosureHeapRelation.no_closures`),
  so the result below does not cover a plan with a static closure.
* `StaticPlan.apartCheck`: the blocks of the once cells are apart from those of the statics.
* `AfterCells.FromTie.staticFilledRuns`: **what holds of a function after the initializers, from the
  statics of the plan at the initial memory of the program** (`StaticFilledRuns`), for strings,
  names, arrays, byte arrays and constructors with any scalar fields.

All results hold for every program, plan of its statics, table of cells, module and body, for each
form of the claim of the counted route (`AfterCells`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.ToClight
open CertiLean.ListPositions (allAt allAt_sound)

/-! ## The start at the statics of a plan -/

/-- No static of the plan is a closure, by one pass over the decoded items (`allAt`), for increasing
positions. -/
def StaticPlan.closureFree (plan : StaticPlan) : Bool :=
  allAt (fun _ shape =>
    match shape with
    | some (.closure _ _ _) => false
    | _ => true) 0 plan.table plan.positions

/-- A plan without a closure asks nothing of the code map. -/
theorem StaticPlan.codesAt_of_closureFree {plan : StaticPlan} (free : plan.closureFree = true)
    (environment : Global.Environment) (codes : Name → Value) :
    plan.CodesAt environment codes := by
  intro position member cName arity fixed target shape_eq _
  obtain ⟨shape, found, here⟩ := (allAt_sound free).2 position member
  rw [StaticPlan.shape?, found] at shape_eq
  cases (shape_eq : shape = _)
  cases here

attribute [local instance high] Utf8.Name.bytesDecEq Utf8.Name.bytesBEq in
/-- The check that the once cells `cells` are apart from the closed terms `names`, each with its C
name, and from the statics of the plan: no cell has the name of a closed term, and neither its slot
nor its cell is the pointer global of a closed term or a static of the plan. -/
def StaticPlan.apartCheck (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Bool :=
  let differs := fun (cName : String) (cell : Name × Expr × Clight.Ident × Clight.Ident) =>
    decide (LP64ClightContext.sourceIdentifier cName ≠ cell.2.2.1) &&
      decide (LP64ClightContext.sourceIdentifier cName ≠ cell.2.2.2)
  cells.all fun cell =>
    (names.all fun static => decide (static.1 ≠ cell.1) && differs static.2 cell) &&
      plan.positions.all fun position =>
        (globalDefinitionAt? items position).all fun definition => differs definition.name cell

attribute [local instance high] Utf8.Name.bytesDecEq Utf8.Name.bytesBEq in
/-- `apartCheck` is sound. -/
theorem StaticPlan.of_apartCheck {plan : StaticPlan} {items : List Surface.ExternalItem}
    {names : List (Name × String)} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : plan.apartCheck items names cells = true)
    {cell : Name × Expr × Clight.Ident × Clight.Ident} (member : cell ∈ cells) :
    (∀ static ∈ names, static.1 ≠ cell.1 ∧
      LP64ClightContext.sourceIdentifier static.2 ≠ cell.2.2.1 ∧
        LP64ClightContext.sourceIdentifier static.2 ≠ cell.2.2.2) ∧
      ∀ position ∈ plan.positions, ∀ definition,
        globalDefinitionAt? items position = some definition →
          LP64ClightContext.sourceIdentifier definition.name ≠ cell.2.2.1 ∧
            LP64ClightContext.sourceIdentifier definition.name ≠ cell.2.2.2 := by
  have here := List.all_eq_true.mp checked cell member
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at here
  refine ⟨here.1, fun position inside definition definition_eq => ?_⟩
  have there := here.2 position inside
  rw [definition_eq] at there
  simpa only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] using there

/-- A checked slot or state block cannot hold an object of the static plan. -/
theorem StaticWorld.notCellAt {codes : Name → Value} {input : Closing.Input} {plan : StaticPlan}
    {names : List (Name × String)} {units : List CellUnit} {allocation : BlockAllocation}
    {memory : Memory.State}
    (world : StaticWorld input.program.input input.programCertificate.surfaceUnit.items codes
      plan allocation memory)
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (apartChecked : plan.apartCheck input.programCertificate.surfaceUnit.items names
      (units.map (·.cell)) = true)
    {block : Block} (inside : OnceStatics.CellBlock input.program.input
      ((units.map (·.cell)).map fun entry => (entry.1, entry.2.2)) block) :
    ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block := by
  obtain ⟨entry, member, symbol⟩ := inside
  obtain ⟨cell, listed, rfl⟩ := List.mem_map.mp member
  have injective := (Global.ofProgram_symbolsDistinct input.program.input).injective
  intro source below same
  obtain ⟨position, inPlan, rfl⟩ := StaticPlan.exists_address (plan := plan) sound.nodup
    (world.sourceNext_eq ▸ below)
  obtain ⟨definition, _, static⟩ := sound.statics position inPlan
  obtain ⟨-, found⟩ := world.linked position inPlan definition static.definition_eq
  have differs := (StaticPlan.of_apartCheck apartChecked listed).2 position inPlan definition
    static.definition_eq
  subst same
  exact symbol.elim (fun symbol => differs.1 (injective _ _ _ found symbol))
    (fun symbol => differs.2 (injective _ _ _ found symbol))

/-- Disjointness specialized to a closure-free plan. -/
theorem StaticWorld.notCell {input : Closing.Input} {plan : StaticPlan}
    {names : List (Name × String)} {units : List CellUnit} {allocation : BlockAllocation}
    {memory : Memory.State}
    (world : StaticWorld input.program.input input.programCertificate.surfaceUnit.items noCode
      plan allocation memory)
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (apartChecked : plan.apartCheck input.programCertificate.surfaceUnit.items names
      (units.map (·.cell)) = true)
    {block : Block} (inside : OnceStatics.CellBlock input.program.input
      ((units.map (·.cell)).map fun entry => (entry.1, entry.2.2)) block) :
    ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block :=
  world.notCellAt sound apartChecked inside

/-- Place the plan and reserve disjoint blocks for all once cells, at any code map
that gives the static closures their actual code pointers, in a world with the table of digits
`digits`. -/
theorem Closing.Input.cellStart (digits : DigitTable) {input : Closing.Input} {codes : Name → Value}
    {plan : StaticPlan} {names : List (Name × String)} {units : List CellUnit}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (apartChecked : plan.apartCheck input.programCertificate.surfaceUnit.items names
      (units.map (·.cell)) = true) :
    let items := input.programCertificate.surfaceUnit.items
    let statics := plan.statics items names
    ∃ memory allocation, allocation.digits = digits ∧
      plan.Start input.program.input items codes
        (Closing.groundCellReserved input.program.input statics.pointers statics.address
          (units.map (·.cell))) allocation plan.state memory ∧
      statics.Placed input.program.input (statics.PointerBlock input.program.input) allocation memory ∧
      ∀ identifier block, (Global.ofProgram input.program.input).findSymbol identifier = some block →
        memory.validBlock block := by
  obtain ⟨memory, initialized, first, world⟩ := input.staticWorld sound
  obtain ⟨allocation, same, world⟩ : ∃ allocation : BlockAllocation, allocation.digits = digits ∧
      StaticWorld input.program.input input.programCertificate.surfaceUnit.items codes plan
        allocation memory :=
    ⟨first.withDigits digits, rfl, (world codes coded).withDigits digits⟩
  obtain ⟨placed, pointerBlocks⟩ := input.staticWorld_placed initialized world reads
  have globals : ∀ identifier block,
      (Global.ofProgram input.program.input).findSymbol identifier = some block →
        memory.validBlock block := fun _ _ symbol =>
    Global.initialMemory_findSymbol_validBlock input.programCertificate.definitionNamesNodup
      initialized symbol
  -- The blocks of the closed terms and the cells are valid blocks that no static has.
  have outside : ∀ block,
      Closing.groundCellReserved input.program.input
          (plan.statics input.programCertificate.surfaceUnit.items names).pointers
          (plan.statics input.programCertificate.surfaceUnit.items names).address
          (units.map (·.cell)) block →
        memory.validBlock block ∧
          ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block := by
    rintro block (inside | ⟨entry, member, symbol⟩)
    · exact pointerBlocks block inside
    · exact ⟨symbol.elim (globals _ _) (globals _ _),
        world.notCellAt sound apartChecked ⟨entry, member, symbol⟩⟩
  exact ⟨memory, allocation, same, ⟨initialized, world, outside, rfl⟩, placed, globals⟩

/-- **What holds of a function after the initializers of its once cells, from the statics of a
program.** At every table of digits the initial memory of `program` is a world of the statics of
`plan` (`StaticPlan.Start` at `noCode`), with the blocks of the pointer globals of the closed terms `names` and of the cells of
`units` reserved, and there `FilledRunsAt` holds at the source state of the statics: for all
terminating source runs of the initializers, they run in C and fill the cells, and `after` holds at
the world that they leave, with no premise on the memory. The module of the function has the inputs
`ownMembers` and reads the closed terms `ownPointers` and the cells `own`, which are parts of
`members`, `names` and the cells of `units`. -/
def StaticFilledRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (projectionIds : ProjectionHeaderClight.Identifiers)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  (ownMembers ⊆ members ∧ ownPointers ⊆ (plan.statics items names).pointers ∧
      own ⊆ units.map (·.cell)) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (allocation : BlockAllocation),
      allocation.digits = digits ∧
      plan.Start program.input items noCode
          (Closing.groundCellReserved program.input (plan.statics items names).pointers
            (plan.statics items names).address (units.map (·.cell)))
          allocation plan.state memory ∧
        FilledRunsAt base program projectionIds members (plan.statics items names).pointers units
          inits (plan.statics items names).address allocation plan.state memory after

/-- **The counted route after the initializers of the once cells, from the statics of the program.**
Let `plan` be a sound plan of the statics of the program of `input` without a closure (`free`), let
the closed terms `names` point to statics of the plan (`reads`), at object types in the direct
context of every member (`objects`), and let the cells of `units` pass the checks of the kernel
(`cellsChecked`, `apartChecked`), with distinct names and identifiers. Let every initializer be
ready after the cells before it, at every entry world (`ready`). Then a statement about the function
that holds wherever the counted route can start (`runs`), at all values of the cells `own` of its
module of their types, holds after the initializers (`StaticFilledRuns`), when the tables of its
module are among these (`within`). For every need at which the walk of `lean_mark_persistent` can
mark every object but a closure (`RouteNeeds.MarksAll`), statement, base runtime, input, module and
tables. -/
theorem AfterCells.FromTie.staticFilledRuns {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (free : plan.closureFree = true)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {members : List Closing.Input}
    (objects : Closing.Input.tableObjectsCheck members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers = true)
    {units : List CellUnit}
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((units.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (units.map (·.cell))) = true)
    (apartChecked : plan.apartCheck input.programCertificate.surfaceUnit.items names
      (units.map (·.cell)) = true)
    (distinctNames : ((units.map (·.cell)).map (·.1)).Nodup)
    (distinct : ((units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)} {declarations : List (Decl .impure)}
    (ready : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CellsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds declarations inits members
        (plan.statics input.programCertificate.surfaceUnit.items names).pointers [] units)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧
      ownPointers ⊆ (plan.statics input.programCertificate.surfaceUnit.items names).pointers ∧
        own ⊆ units.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    StaticFilledRuns base input.program input.programCertificate.surfaceUnit.items projectionIds
      plan names members units inits ownMembers ownPointers own after := by
  refine ⟨within, fun digits => ?_⟩
  obtain ⟨memory, allocation, same, ⟨initialized, world, outside, _⟩, placed, globals⟩ :=
    input.cellStart digits sound (plan.codesAt_of_closureFree free _ noCode) reads apartChecked
  have caller := world.closureCallerReady (ids := projectionIds) fun source below inside =>
    (outside _ inside).2 source below rfl
  refine ⟨memory, allocation, same, ⟨initialized, world, outside, rfl⟩,
    runs.filledRunsAt all distinct ?_ globals (fun _ below => world.persistent below)
      ⟨caller.1, caller.2.1, world.writerTie (input := input) initialized _ _ _⟩ (fun block inside => (outside block inside).1)
      (placed.mono fun _ => .inl) objects ?_ (ready _ _) within.2.2⟩
  · intro static member unit inside
    obtain ⟨named, namedIn, rfl⟩ := List.mem_map.mp member
    exact ((StaticPlan.of_apartCheck apartChecked (List.mem_map_of_mem inside)).1 named namedIn).2
  · exact Closing.Input.coldUnit initialized cellsChecked distinctNames allocation _ _

end CertiLean.EndToEnd
