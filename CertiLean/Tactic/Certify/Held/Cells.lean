/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.OrderedRuns
public import CertiLean.Tactic.Certify.Route.Built

/-!
# Held heaps after the initializers of a module

The world that the initializers leave is a built memory for each code map. The cells of
the module are warm there. A caller may then extend the world with its own objects while
preserving the reserved blocks.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {need : RouteNeeds} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}

/-- The values of the module's cells have their declared types and the heap is held at
every code map. -/
def AfterCells.held (need : RouteNeeds) (program : CheckedProgram)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : AfterCells :=
  fun value reserved world state memory =>
    (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) ∧
    ∀ codes, HeapHeld need codes (RouteStrings program) reserved world state memory

/-- The result of `InitializersRun.called` meets the held heap condition. The tie at
`noCode` suffices at every code map by `RouteTie.changeCode`. -/
theorem AfterCells.held_fromTie :
    (AfterCells.held need program cells).FromTie need program projectionIds cells :=
  fun _ _ _ _ _ _ typed tied valid =>
    ⟨typed, fun codes =>
      TieHeld.heapHeld ⟨tied.relation, tied.counts, tied.tied.changeCode codes⟩ valid⟩

/-- The module can start here with its cells filled. -/
def AfterCells.builtMemory (need : RouteNeeds) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : AfterCells :=
  fun value reserved world state memory =>
    (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) ∧
    ∀ codes, BuiltMemory need codes program
      (Closing.TablesWarm members program.input pointers cells value) reserved world state memory

/-- A final reader step may use exactly the entries of the static and
once tables that its own module reads. -/
def AfterCells.WithTables (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (before after : AfterCells) : Prop :=
  ∀ ⦃value reserved world state memory⦄,
    Closing.TablesWarm members program.input pointers cells value reserved world memory →
    before value reserved world state memory → after value reserved world state memory

/-- Retain the initializer's full storage configuration, including the
write permissions of byte buffers, at a specified code map and at the ghost of the world's table of digits. -/
def AfterCells.tied (need : RouteConfig) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (codes : Name → Value)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : AfterCells :=
  fun value reserved world state memory =>
    (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) ∧
    (∀ b, reserved b → memory.validBlock b) ∧
    ∃ entry, TieHeld ids reserved 0
      (RouteTie need codes (RouteStrings program) world.digits.ghost entry) world state memory

/-- For an initializer that installs no closure, the tie at `noCode`
is valid at the caller's choice of code pointers. -/
theorem AfterCells.tied_fromTie {more : RouteConfig} {codes : Name → Value} :
    (AfterCells.tied more program projectionIds codes cells).FromTie
      more program projectionIds cells :=
  fun _ _ entry _ _ _ typed held valid =>
    ⟨typed, valid, entry, held.relation, held.counts, held.tied.changeCode codes⟩

section

variable {base : MpzGhost → Runtime.Interface} {declarations : List (Decl .impure)}
  {strings names : List (Name × String)} {members ownMembers : List Closing.Input}
  {pointers ownPointers inits : List (Name × Clight.Ident)} {units constants : List CellUnit}
  {items : List Surface.ExternalItem} {plan : StaticPlan}

/-- Warm tables at a held memory provide the reader's launch condition. -/
theorem AfterCells.held.withTables :
    AfterCells.WithTables program members pointers cells (AfterCells.held need program cells)
      (AfterCells.builtMemory need program members pointers cells) :=
  fun _ _ _ _ _ warm held => ⟨held.1, fun codes => ⟨held.2 codes, warm⟩⟩

/-- Project the warm tables of the initializer sequence to the reader's tables. -/
theorem AfterCells.held.project {allCells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {reserved : Block → Prop} {world : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ∧ cells ⊆ allCells)
    (warm : Closing.TablesWarm members program.input pointers allCells value reserved world memory)
    (held : AfterCells.held need program cells value reserved world state memory) :
    AfterCells.builtMemory need program ownMembers ownPointers cells value reserved world state memory :=
  AfterCells.held.withTables (warm.subset within.1 within.2.1 within.2.2) held

variable {before after : AfterCells}

-- Keep the witnessed start (ground or static) and initializer calls (with or without assignments).
local macro "mapWarm" runs:ident step:ident : tactic => `(tactic| (
  obtain ⟨within, claim⟩ := $runs:ident
  refine ⟨within, fun digits => ?_⟩
  first
  | obtain ⟨m, a, b, objects, table, initialized, ground, run⟩ := claim digits
    refine ⟨m, a, b, objects, table, initialized, ground, ?_⟩
  | obtain ⟨m, a, table, start, run⟩ := claim digits
    refine ⟨m, a, table, start, ?_⟩
  try dsimp only
  first
  | intro value state statics execution
    obtain ⟨w, f, same, called, ready, warm, held⟩ := run value state statics execution
    exact ⟨w, f, same, called, ready, warm,
      $step:ident (warm.subset within.1 within.2.1 within.2.2) held⟩
  | intro value middle final statics direct once
    obtain ⟨s, w, f, same, stored, called, ready, warm, held⟩ :=
      run value middle final statics direct once
    exact ⟨s, w, f, same, stored, called, ready, warm,
      $step:ident (warm.subset within.1 within.2.1 within.2.2) held⟩))

/-- Apply the reader step to the warm tables left by the initializers. -/
theorem FilledCellRuns.mapWarm
    (step : AfterCells.WithTables program ownMembers ownPointers cells before after)
    (runs : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells before) :
    FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells
        after := by mapWarm runs step

/-- Apply the reader step to the warm tables left by the initializers. -/
theorem StaticFilledRuns.mapWarm
    (step : AfterCells.WithTables program ownMembers ownPointers cells before after)
    (runs : StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells before) :
    StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells
        after := by mapWarm runs step

/-- Apply the reader step to the warm tables left by the initializers. -/
theorem FilledConstantRuns.mapWarm
    (step : AfterCells.WithTables program ownMembers ownPointers cells before after)
    (runs : FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells before) :
    FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells
        after := by mapWarm runs step

/-- Use the tables of a mixed sequence without changing any calls or stores. -/
theorem StartupWith.mapWarm {source : StartupSource} {calls : StartupCalls}
    {order : InitializerOrder}
    (step : AfterCells.WithTables program ownMembers ownPointers cells before after)
    (runs : StartupWith source calls base program projectionIds items plan names members
      units order inits ownMembers ownPointers cells before) :
    StartupWith source calls base program projectionIds items plan names members
      units order inits ownMembers ownPointers cells after := by
  obtain ⟨sequence, within, claim⟩ := runs
  refine ⟨sequence, within, fun digits => ?_⟩
  obtain ⟨m, w, table, start, run⟩ := claim digits
  refine ⟨m, w, table, start, ?_⟩
  dsimp only
  intro value state statics execution
  obtain ⟨world, last, same, called, ready, warm, held⟩ := run value state statics execution
  exact ⟨world, last, same, called, ready, warm, step (warm.subset within.1 within.2.1 within.2.2) held⟩

/-- Apply the reader step to the warm tables left by the initializers. -/
theorem OrderedRuns.mapWarm {order : InitializerOrder}
    (step : AfterCells.WithTables program ownMembers ownPointers cells before after)
    (runs : OrderedRuns base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells before) :
    OrderedRuns base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        after :=
  StartupWith.mapWarm (source := InitializersRun) (calls := InitializerOrder.Called) step runs

/-- Apply the reader step to the warm tables left by the initializers. -/
theorem StaticConstantRuns.mapWarm
    (step : AfterCells.WithTables program ownMembers ownPointers cells before after)
    (runs : StaticConstantRuns base program projectionIds items plan names members constants units
      inits ownMembers ownPointers cells before) :
    StaticConstantRuns base program projectionIds items plan names members constants units
      inits ownMembers ownPointers cells
        after := by mapWarm runs step

/-- The reader's held memory after once cells. -/
theorem FilledCellRuns.builtMemory
    (runs : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  FilledCellRuns.mapWarm AfterCells.held.withTables runs

/-- The reader's held memory after once cells from a static plan. -/
theorem StaticFilledRuns.builtMemory
    (runs : StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  StaticFilledRuns.mapWarm AfterCells.held.withTables runs

/-- The reader's held memory after direct assignments and once cells. -/
theorem FilledConstantRuns.builtMemory
    (runs : FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  FilledConstantRuns.mapWarm AfterCells.held.withTables runs

/-- Any source semantics and startup runtime yield a built heap at the
reader's actual tables by the same projection of the final tie. -/
theorem StartupWith.builtMemory {source : StartupSource} {calls : StartupCalls}
    {order : InitializerOrder}
    (runs : StartupWith source calls base program projectionIds items plan names members
      units order inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    StartupWith source calls base program projectionIds items plan names members
      units order inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  StartupWith.mapWarm AfterCells.held.withTables runs

/-- After a mixture of direct and once initializers, the reader may use the held heap
and the exact subset of the two tables that its own certificate requires. -/
theorem StartupRuns.builtMemory {calls : StartupCalls} {order : InitializerOrder}
    (runs : StartupRuns calls base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    StartupRuns calls base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  StartupWith.builtMemory (source := InitializersRun) (calls := calls) runs

/-- The ordinary initializer chain supplies a built memory at the same calls. -/
theorem OrderedRuns.builtMemory {order : InitializerOrder}
    (runs : OrderedRuns base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    OrderedRuns base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  StartupRuns.builtMemory (calls := InitializerOrder.Called) runs

/-- The reader's held memory after direct assignments and once cells from a static plan. -/
theorem StaticConstantRuns.builtMemory
    (runs : StaticConstantRuns base program projectionIds items plan names members constants units
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    StaticConstantRuns base program projectionIds items plan names members constants units
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  StaticConstantRuns.mapWarm AfterCells.held.withTables runs

end

/-- The call from the filled memory or any subsequent held heap in an extended world
that preserves its reserved blocks. The caller need not establish the tables again. -/
theorem BuiltRuns.afterCells {codes : Name → Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    {reserved : Block → Prop} {world : BlockAllocation} {initial : CertiLean.Runtime.State}
    {filled : Memory.State}
    (runs : BuiltRuns need codes warm program runtime primitives function declaration code)
    (transport : WarmTransport warm)
    (start : BuiltMemory need codes program warm reserved world initial filled)
    {arguments state entryState result bodyState}
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
      (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model primitives) .empty entryState code
      (.returned result bodyState)) :
    CallRunsIn (fun blocks allocation source memory =>
      blocks = reserved ∧ world.Extends allocation ∧ filled.PreservesReservedBlocks blocks memory ∧
      HeapHeld need codes (RouteStrings program) blocks allocation source memory)
      (BuiltMemory need codes program warm) program runtime function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result := by
  apply (runs _ _ _ _ _ typed bound execution).mono _ (fun final => final)
  rintro blocks allocation memory ⟨rfl, extension, frame, held⟩
  exact ⟨held, transport _ _ _ _ _ start.2 extension frame⟩

end CertiLean.EndToEnd
