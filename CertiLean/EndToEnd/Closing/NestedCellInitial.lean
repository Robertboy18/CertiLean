/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.CellInitial

/-!
# Once cells whose initializers read other once cells

`ContractOnceClosedCellRunsAt` pairs the run of a body from the initial memory with its once cells
stored with `OnceInitRefinesAt` of each initializer: its call returns the stored value from every
world. An initializer that reads another once cell (a closed term built from other closed terms,
as `-1` from `1`) returns its value only where the cells it reads hold theirs. This module states
the initializers of a table of cells that way, over a closure of the cells they read:

* `OnceInitWarmAt`: the call of an initializer returns its stored value from every caller world
  in which the cells it reads are warm at their stored values (`OnceStatics.Warm`), at a runtime
  map of entry worlds and heaps;
* `ContractOnceCallRefinesOver.initWarm`: the claim of the contract once route at the body of an
  initializer without parameters, with the source run of that body to the stored value, gives
  `OnceInitWarmAt` at the cells the body reads;
* `ReadsBefore`: each cell of a closure reads only cells after it in the closure. By induction
  from the last cell, the values of the closure are the values that the initializers compute one
  after the other, each from the cells before it already filled;
* `OnceInitReachedAt`: the call of an initializer returns its stored value from every memory
  reached from an initial world with statics (`ClosureStaticReached`) in which the cells it reads
  are warm, at the runtime of the caller's world and heap, as the counted claims run;
  `OnceInitRefinesAt.initReached` from a run from every world, `OnceInitWarmAt.initReached` from
  a run from every warm world (a reached memory is related, tied and valid), and
  `CountedStaticReachedRuns.initReached` from the counted claim of the initializer's body with the
  source run of that body to the stored value;
* `CellsInitializedReachedAt` and `CountedNestedCellRuns`: the closure of the cells with
  `OnceInitReachedAt` of each initializer, and `CountedClosedCellRuns` with the initializers that
  read cells justified so, each at the runtime map and the projection identifiers of its own
  claim (the initializers of one closure can be certified by different routes).

## Scope

Every program, every base runtime and every table of cells. The claims start from a memory with
the cells already stored and relate each stored value to its initializer through the call of the
initializer from a world where the cells it reads are filled. They do not prove the first call,
which runs the initializers on the cold path (`lean_obj_once_cold`), nor the startup of the whole
program.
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

/-- The initializer `initFunction` of a once cell that stores `value` and reads the once cells of
`statics`, at the runtime map `runtime`: `initFunction` has no parameter, and at every entry world
`entry` and source heap `entryHeap`, in `clightModel program (runtime entry entryHeap)`, from every
source state `state` and every caller world related to it at the projection identifiers
`projectionIds` whose memory the ghost `MpzGhost.withWord entry entryHeap` ties to the source heap
(`MpzTied`), whose reserved blocks are valid and in which the cells of `statics` are warm at the
`reserved` blocks (`OnceStatics.Warm`), its call from every caller frame returns a word of
`value`, keeps every reserved block, and leaves the world related to `state`
(`ClightCallReturns`). -/
def OnceInitWarmAt (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (statics : OnceStatics)
    (initFunction : Clight.Function) (value : CertiLean.Runtime.Value) : Prop :=
  initFunction.parameters = [] ∧
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) state
      (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (runtime entry entryHeap)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (runtime entry entryHeap)))
      (continuation : ClightSemantics.Continuation (clightModel program (runtime entry entryHeap)))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      statics.Warm program.input reserved allocation memory →
      ClightCallReturns program (runtime entry entryHeap) projectionIds reserved reserved
        initFunction [] caller callerLocals callerTemps continuation temporary memory allocation
        (fun _ => True) state value

/-- **An initializer from the claim of its body.** An initializer `initFunction` without
parameters that is the generated function of a declaration `declaration` without parameters, whose
claim `ContractOnceCallRefinesOver base program projectionIds statics` holds on its body `code`, and
whose body returns `value` from every source state in the model that reads the cells of `statics`,
leaving the state as it was (`Source.Model.leave`), meets `OnceInitWarmAt` at `statics`: its call
from every world where those cells are warm is the call of the claim at no argument. -/
theorem ContractOnceCallRefinesOver.initWarm {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {statics : OnceStatics} {initFunction : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {value : CertiLean.Runtime.Value}
    (parameters : initFunction.parameters = [])
    (noParams : declaration.params.toList = [])
    (refines : ContractOnceCallRefinesOver base program projectionIds statics initFunction
      declaration code)
    (run : ∀ state, ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty (Source.Model.enter state) code (.returned value bodyState) ∧
      Source.Model.leave state bodyState = state) :
    OnceInitWarmAt program
      (fun entry entryHeap => ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds statics initFunction value := by
  refine ⟨parameters, fun entry entryHeap state reserved allocation memory caller callerLocals
    callerTemps continuation temporary related tied valid warm => ?_⟩
  obtain ⟨bodyState, execution, left⟩ := run state
  have casted : ArgumentsCasted program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) memory
      (initFunction.parameters.map Prod.snd) [] := by
    rw [parameters]
    exact .nil
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, -, valueRelated, -⟩ :=
    refines entry entryHeap [] state (Source.Model.enter state) value bodyState
      (by rw [noParams]; exact .nil) (by rw [noParams]; rfl) execution reserved allocation memory
      [] caller callerLocals callerTemps continuation temporary related tied valid warm .nil casted
  rw [left] at finalRelated
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, valueRelated, trivial⟩

/-- Each cell of the closure `closure` (a cell `(name, slot, cell)` with the table of the cells
its initializer reads) reads only cells after it: the read tables of the first entry are cells of
the rest, and so on down the list. -/
def ReadsBefore :
    List ((Name × Clight.Ident × Clight.Ident) × List (Name × Clight.Ident × Clight.Ident)) → Prop
  | [] => True
  | entry :: rest => (∀ read ∈ entry.2, read ∈ rest.map Prod.fst) ∧ ReadsBefore rest

/-- The initializer `initFunction` of a once cell that stores `value` and reads the once cells of
`statics`, at the runtime map `runtime` of a counted claim: `initFunction` has no parameter, and
from every code map, reserved set `reserved`, world `allocation`, source state `state` and memory
reached from an initial world with statics (`ClosureStaticReached`) in which the cells of `statics`
are warm at `reserved` (`OnceStatics.Warm`), its call in
`clightModel program (runtime allocation state.heap)` from every caller frame returns a word of
`value`, keeps every reserved block, and leaves the world related to `state` at the projection
identifiers `projectionIds` (`ClightCallReturns`). -/
def OnceInitReachedAt (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (statics : OnceStatics)
    (initFunction : Clight.Function) (value : CertiLean.Runtime.Value) : Prop :=
  initFunction.parameters = [] ∧
    ∀ (codeMap : Name → Value) (reserved : Block → Prop) (allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment
        (clightModel program (runtime allocation state.heap)))
      (callerTemps : ClightSemantics.TempEnvironment
        (clightModel program (runtime allocation state.heap)))
      (continuation : ClightSemantics.Continuation
        (clightModel program (runtime allocation state.heap)))
      (temporary : Clight.Ident),
      ClosureStaticReached program codeMap reserved allocation state memory →
      statics.Warm program.input reserved allocation memory →
      ClightCallReturns program (runtime allocation state.heap) projectionIds reserved reserved
        initFunction [] caller callerLocals callerTemps continuation temporary memory allocation
        (fun _ => True) state value

/-- **An initializer that runs from every world, at reached memories.** `OnceInitRefinesAt` at a
runtime map gives `OnceInitReachedAt` there at `dispatcherIds` and every table `statics`: a
reached memory is related to its state at the reserved blocks, which are valid
(`ClosureStaticReached.ready`). -/
theorem OnceInitRefinesAt.initReached {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (refines : OnceInitRefinesAt program runtime initFunction value) (statics : OnceStatics) :
    OnceInitReachedAt program runtime dispatcherIds statics initFunction value := by
  refine ⟨refines.1, fun codeMap reserved allocation state memory caller callerLocals callerTemps
    continuation temporary reached _ => ?_⟩
  obtain ⟨⟨related, -⟩, valid⟩ := reached.ready dispatcherIds
  have casted : ArgumentsCasted program (runtime allocation state.heap) memory
      (initFunction.parameters.map Prod.snd) [] := by
    rw [refines.1]
    exact .nil
  exact refines.2 allocation state.heap state reserved allocation memory [] caller callerLocals
    callerTemps continuation temporary related valid .nil casted

/-- **An initializer that runs from warm worlds, at reached memories.** `OnceInitWarmAt` gives
`OnceInitReachedAt` at the same runtime map, projection identifiers and table: a reached memory is
related to its state at the reserved blocks, which are valid (`ClosureStaticReached.ready`), and
every ghost ties it to its heap (`ClosureStaticReached.mpzTied`), with the entry world the
caller's world and the entry heap the caller's heap. -/
theorem OnceInitWarmAt.initReached {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {statics : OnceStatics}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (warm : OnceInitWarmAt program runtime projectionIds statics initFunction value) :
    OnceInitReachedAt program runtime projectionIds statics initFunction value := by
  refine ⟨warm.1, fun codeMap reserved allocation state memory caller callerLocals callerTemps
    continuation temporary reached held => ?_⟩
  obtain ⟨⟨related, -⟩, valid⟩ := reached.ready projectionIds
  exact warm.2 allocation state.heap state reserved allocation memory caller callerLocals
    callerTemps continuation temporary related
    (reached.mpzTied (MpzGhost.withWord allocation state.heap)) valid held

/-- **An initializer from its counted claim.** An initializer `initFunction` without parameters
that is the generated function of a declaration `declaration` without parameters, whose counted
claim `CountedStaticReachedRuns` holds at the caller premise `Closing.TablesWarm` of the members
`members`, no ground static and the once cells `cells` with the values `cellValue`, whose
argument map sends no argument to no argument and whose premise holds at no argument, and whose
body returns `value` from every source state in the model of `primitives`, leaving the state as it
was (`Source.Model.leave`), meets `OnceInitReachedAt` at the cells `cells`: the tables are warm
where the cells are, since no static is placed. -/
theorem CountedStaticReachedRuns.initReached {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {members : List Closing.Input} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {cellValue : Name → SourceValue} {initFunction : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {value : CertiLean.Runtime.Value}
    (parameters : initFunction.parameters = [])
    (noParams : declaration.params.toList = [])
    (noEntries : entries [] = [])
    (premise : ∀ state, pre [] state)
    (refines : CountedStaticReachedRuns program runtime projectionIds primitives entries
      (Closing.TablesWarm members program.input [] cells cellValue) initFunction declaration code
      pre)
    (run : ∀ state, ∃ bodyState,
      Exec (CertiLean.Runtime.model primitives) .empty (Source.Model.enter state) code
        (.returned value bodyState) ∧
      Source.Model.leave state bodyState = state) :
    OnceInitReachedAt program runtime projectionIds
      (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) cellValue) initFunction
      value := by
  refine ⟨parameters, fun codeMap reserved allocation state memory caller callerLocals
    callerTemps continuation temporary reached warm => ?_⟩
  obtain ⟨bodyState, execution, left⟩ := run state
  have casted : ArgumentsCasted program (runtime allocation state.heap) memory
      (initFunction.parameters.map Prod.snd) [] := by
    rw [parameters]
    exact .nil
  have related : allocation.ArgumentsRelation (entries []) [] := by
    rw [noEntries]
    exact .nil
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, valueRelated, -⟩ :=
    refines [] state (Source.Model.enter state) value bodyState (by rw [noParams]; exact .nil)
      (premise state) (by rw [noParams]; rfl) execution codeMap reserved allocation memory []
      reached ⟨fun _ _ _ placed => (nomatch placed), warm⟩ related casted caller callerLocals
      callerTemps continuation temporary
  rw [left] at finalRelated
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, valueRelated, trivial⟩

/-- The initializers of the closure `closure` return their values `cellValue` from the reached
memories where the cells they read are warm: each cell reads only cells after it (`ReadsBefore`),
and for each entry `((c, slot, cell), reads)`, the identifier `init` of `c` in `inits` names a
function `initFunction` defined in the program with `OnceInitReachedAt` at the table `reads` of the
values `cellValue`, at the runtime map `runtime c` and the projection identifiers
`projectionIds c` of `c`. -/
def CellsInitializedReachedAt (program : CheckedProgram)
    (runtime : Name → BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : Name → ProjectionHeaderClight.Identifiers)
    (closure :
      List ((Name × Clight.Ident × Clight.Ident) × List (Name × Clight.Ident × Clight.Ident)))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue) : Prop :=
  ReadsBefore closure ∧
    ∀ entry ∈ closure, ∃ init initFunction, inits.lookup entry.1.1 = some init ∧
      (init, .function (.internal initFunction)) ∈ program.input.definitions ∧
      OnceInitReachedAt program (runtime entry.1.1) (projectionIds entry.1.1)
        (OnceStatics.mk entry.2 cellValue) initFunction (cellValue entry.1.1)

/-- `CountedCellInitialRuns` with each cell of `cells` in the closure `closure`, whose initializers
`inits` return the values `cellValue` from the reached memories where the cells they read are
warm (`CellsInitializedReachedAt` at the runtime maps `initRuntime` and the projection identifiers
`initIds` of the cells, those of the claims of their initializers): it is `CountedClosedCellRuns`
with the initializers that read cells justified by the cells they read, and the premise left is
`pre`. -/
def CountedNestedCellRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (initRuntime : Name → BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (initIds : Name → ProjectionHeaderClight.Identifiers)
    (primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (closure :
      List ((Name × Clight.Ident × Clight.Ident) × List (Name × Clight.Ident × Clight.Ident)))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  CountedCellInitialRuns program runtime projectionIds primitives entries members pointers cells
      cellValue function declaration code pre ∧
    (∀ entry ∈ cells, (entry.1, entry.2.2) ∈ closure.map Prod.fst) ∧
    CellsInitializedReachedAt program initRuntime initIds closure inits cellValue

end CertiLean.EndToEnd
