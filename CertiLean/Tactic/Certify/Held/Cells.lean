/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.OrderedRuns
import CertiLean.Tactic.Certify.Route.Built

/-!
# Held heaps after the initializers of a module

The world that the initializers leave is a built memory for each code map. The cells of
the module are warm there. A caller may then extend the world with its own objects while
preserving the reserved blocks.
-/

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
  fun _ _ _ _ _ _ _ typed _ tied valid =>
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

section

variable {base : MpzGhost → Runtime.Interface} {declarations : List (Decl .impure)}
  {strings names : List (Name × String)} {members ownMembers : List Closing.Input}
  {pointers ownPointers inits : List (Name × Clight.Ident)} {units constants : List CellUnit}
  {items : List Surface.ExternalItem} {plan : StaticPlan}

/-- Project the warm tables of the initializer sequence to the reader's tables. -/
theorem AfterCells.held.project {allCells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {reserved : Block → Prop} {world : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ∧ cells ⊆ allCells)
    (warm : Closing.TablesWarm members program.input pointers allCells value reserved world memory)
    (held : AfterCells.held need program cells value reserved world state memory) :
    AfterCells.builtMemory need program ownMembers ownPointers cells value reserved world state memory :=
  ⟨held.1, fun codes =>
    ⟨held.2 codes, warm.subset within.1 within.2.1 within.2.2⟩⟩

-- Keep the witnessed start (ground or static) and initializer calls (with or without assignments).
local macro "projectHeld" runs:ident : tactic => `(tactic| (
  first
  | obtain ⟨within, m, a, b, objects, initialized, ground, run⟩ := $runs:ident
    refine ⟨within, m, a, b, objects, initialized, ground, ?_⟩
  | obtain ⟨within, m, a, start, run⟩ := $runs:ident
    refine ⟨within, m, a, start, ?_⟩
  try dsimp only
  first
  | intro value state statics execution
    obtain ⟨w, f, called, ready, warm, held⟩ := run value state statics execution
    exact ⟨w, f, called, ready, warm, AfterCells.held.project within warm held⟩
  | intro value middle final statics direct once
    obtain ⟨s, w, f, stored, called, ready, warm, held⟩ := run value middle final statics direct once
    exact ⟨s, w, f, stored, called, ready, warm, AfterCells.held.project within warm held⟩))

/-- The reader's held memory after once cells. -/
theorem FilledCellRuns.builtMemory
    (runs : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) := by projectHeld runs

/-- The reader's held memory after once cells from a static plan. -/
theorem StaticFilledRuns.builtMemory
    (runs : StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) := by projectHeld runs

/-- The reader's held memory after direct assignments and once cells. -/
theorem FilledConstantRuns.builtMemory
    (runs : FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) := by projectHeld runs

/-- After a mixture of direct and once initializers, the reader may use the held heap
and the exact subset of the two tables that its own certificate requires. -/
theorem StartupRuns.builtMemory {calls : StartupCalls} {order : InitializerOrder}
    (runs : StartupRuns calls base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    StartupRuns calls base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) := by
  obtain ⟨sequence, within, m, w, start, run⟩ := runs
  refine ⟨sequence, within, m, w, start, ?_⟩
  dsimp only
  intro value state statics execution
  obtain ⟨world, last, called, ready, warm, held⟩ := run value state statics execution
  exact ⟨world, last, called, ready, warm, AfterCells.held.project within warm held⟩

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
        (AfterCells.builtMemory need program ownMembers ownPointers cells) := by projectHeld runs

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
