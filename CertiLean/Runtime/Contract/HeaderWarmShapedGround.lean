/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.HeaderWarmShapedInitial
import CertiLean.EndToEnd.Closing.CountedInitial

/-!
# The warm claim of a shaped body at ground statics, at the initial memory

`HeaderContractWarmShapedCallRefines` (Runtime/Contract/HeaderWarmShaped.lean) states the run of a
body that reads a table of statics and a table of once cells from every caller world where the
counts are ready (`CountsReady`), the predicate `good` holds, the statics are placed at the
emitter context and the cells are warm. This file states that claim, with no once cell, from the
world of the initial memory whose objects are the string and constructor objects of the statics
(`GroundValueInitialWorld`, built by `Closing.Input.groundValueInitialWorld`).

A warm read of a static returns its stored value when that value is persistent in the source state
(`WarmCellRead.read`). In that world the stored value of each static is the heap address of its
object, and every such object is uncounted, so the read applies there
(`GroundValueInitialWorld.persistent`). The world is related to its source state at every
projection identifiers (`GroundValueInitialWorld.allocationStateRelation_ids`,
EndToEnd/Closing/CountedInitial.lean), its pointer blocks are valid, and
the statics are placed at the signatures of a context that gives their names object types.

The run needs the counts (`CountsReady`) at the source state of the world: the objects of the
statics live in `const` globals, whose count words are not writable, and `CountsReady` asks a
writable count word of every counted object of the source heap. Every object of the world is
uncounted, so the counts hold at every table (`GroundValueInitialWorld.countsReady`,
EndToEnd/Closing/CountedInitial.lean). So the run from the world has no premise on the counts
(`HeaderWarmShapedStaticInitialRuns`).

* `GroundValueInitialWorld.persistent`, `GroundValueInitialWorld.persistent_values`: the heap value
  of the address of every static is persistent in the source state of the world.
* `HeaderWarmShapedStaticInitialRuns`, `HeaderContractWarmShapedCallRefines.staticInitialRuns`:
  the run from the world of the initial memory with the objects of the statics.

## Scope

Every input, every predicate `good` that holds at every state at its own entry world, every table
of ground statics that passes the kernel's checks, every parameter shape and every body: the
theorems are not about one example. They state a call from one world, not the startup of the
whole program.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext)

/-- **The statics of the initial world are persistent.** In the world `GroundValueInitialWorld`,
the heap value of the address of every name of the table `pointers` is persistent in the source
state `GroundStatics.initialSourceOf` of the world: the address is below the frontier
(`GroundStatics.Placed`), so that state holds its object, which is the uncounted object of a
string or a constructor static (`GroundValueAt`). -/
theorem GroundValueInitialWorld.persistent {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    {entry : Name × Clight.Ident} (member : entry ∈ pointers) :
    (GroundStatics.initialSourceOf allocation.sourceNext objects).Persistent
      (.heap (address entry.1)) := by
  rintro _ ⟨⟩
  obtain ⟨-, -, -, below, -⟩ := world.1 entry member
  refine ⟨_, GroundStatics.initialSourceOf_heap below, ?_⟩
  rcases world.2.2.2.2.2.1 entry member with
    ⟨string, -, -, heap, -⟩ | ⟨static, -, -, tag, fields, -, heap⟩
  · rw [heap]
    rfl
  · rw [heap]
    rfl

/-- The value of every name of the table `pointers` in the table with the heap values of the
addresses (`GroundStatics.values`) is persistent in the source state of the world
(`GroundValueInitialWorld.persistent`). -/
theorem GroundValueInitialWorld.persistent_values {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    {entry : Name × Clight.Ident} (member : entry ∈ pointers) :
    (GroundStatics.initialSourceOf allocation.sourceNext objects).Persistent
      ((GroundStatics.mk pointers address).values.value entry.1) :=
  world.persistent member

/--
The run of a shaped body that reads ground statics and no once cell, from the world of the initial
memory with the objects of the statics: `program` has an initial memory `memory` and, at some
source addresses `address`, world `allocation` and objects `objects`, the world
`GroundValueInitialWorld` holds and the body runs from that world, memory and source state
`GroundStatics.initialSourceOf` with the pointer blocks of the table as the reserved set and the heap values of the
addresses as the stored values (`HeaderWarmShapedRunsFrom`).
-/
def HeaderWarmShapedStaticInitialRuns
    (good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (shapes : ShapeContext) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ address allocation objects,
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      HeaderWarmShapedRunsFrom good program shapes pointers []
        (GroundStatics.mk pointers address).values.value
        ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
        (GroundStatics.initialSourceOf allocation.sourceNext objects) function declaration code

/-- **The warm claim of a shaped body with ground statics and no once cell, at the initial
memory.** For the table `pointers` of the names `names` with the LP64 identifiers of their C names,
whose pointer globals pass `Closing.Input.groundReadCheck`, whose objects pass
`Closing.Input.groundValueCheck` at the strings `strings`, and whose names the direct context
gives only object types (`Closing.Input.groundTableCheck`), a predicate `good` that holds at every
state at its own entry world (`start`, for instance `MpzGhost.withWord_mpzTied`) and the claim
`HeaderContractWarmShapedCallRefines` with no once cell at every map of values give
`HeaderWarmShapedStaticInitialRuns`: at the world of `Closing.Input.groundValueInitialWorld` the
source state is related at the generated-main projection identifiers
(`GroundValueInitialWorld.allocationStateRelation_ids`), its heap is below its frontier, the pointer blocks are valid,
the statics are placed at the signatures of the context (`GroundStatics.placed_iff`,
`StaticValues.Placed.placedAt`), the empty table of cells is warm (`OnceStatics.warm_nil`) and the
counts hold (`GroundValueInitialWorld.countsReady`). -/
theorem HeaderContractWarmShapedCallRefines.staticInitialRuns {input : Closing.Input}
    {good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    (start : ∀ allocation (state : CertiLean.Runtime.State) memory,
      good allocation state.heap allocation state memory)
    {shapes : ShapeContext} {names : List (Name × String)} {pointers : List (Name × Clight.Ident)}
    (table : pointers = names.map fun entry =>
      (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    (objects : input.groundTableCheck pointers = true)
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      HeaderContractWarmShapedCallRefines good input.program shapes input.directContext pointers
        [] value function declaration code) :
    HeaderWarmShapedStaticInitialRuns good input.program
      input.recording.internalized.declarations.toList pointers strings shapes function
      declaration code := by
  obtain ⟨memory, initialized, address, allocation, heapObjects, world⟩ :=
    Closing.Input.groundValueInitialWorld table read checked
  refine ⟨memory, initialized, address, allocation, heapObjects, world, ?_⟩
  intro arguments entryState bodyState result typed shaped bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines _ allocation _ arguments _ entryState bodyState result typed shaped
    world.2.2.2.2.1.sourceWellFormed.heapBelowNext bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary
    (world.allocationStateRelation_ids _) ⟨GroundValueInitialWorld.countsReady world 0, start _ _ _⟩ world.2.1
    ⟨(GroundStatics.placed_iff.mp world.1).placedAt
      (Closing.Input.objects_of_groundTableCheck objects).2,
      OnceStatics.warm_nil _ _ _ _ _⟩ related casted

end CertiLean.EndToEnd
