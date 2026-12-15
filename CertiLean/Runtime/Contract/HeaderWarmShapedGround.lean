/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.HeaderWarmShapedInitial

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
projection identifiers (`AllocationStateRelation.withIds`: the relation reads object fields at a
pointer type, whose access does not depend on the identifiers), its pointer blocks are valid, and
the statics are placed at the signatures of a context that gives their names object types.

The counts are a premise: the objects of the statics live in `const` globals, whose count words are
not writable, and `CountsReady` asks every object of the source heap for a writable count word. So
the run (`HeaderWarmShapedStaticInitialRuns`) is stated under `CountsReady` at that world, which
holds when the table is empty (`GroundValueInitialWorld.countsReady_nil`).

* `GroundValueInitialWorld.persistent`, `GroundValueInitialWorld.persistent_values`: the heap value
  of the address of every static is persistent in the source state of the world.
* `AllocationStateRelation.withIds`: the relation at other projection identifiers.
* `HeaderWarmShapedStaticInitialRuns`, `HeaderContractWarmShapedCallRefines.staticInitialRuns`:
  the run from the world of the initial memory with the objects of the statics, under the counts.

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

/-- `AllocationStateRelation` at the projection identifiers `ids` holds at every projection
identifiers `other`: the identifiers enter it only through the pointer type at which the object
fields of the constructor blocks are read, and every pointer type is read as a 64-bit word. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.withIds
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (other : ProjectionHeaderClight.Identifiers) :
    AllocationStateRelation other reserved allocation source memory :=
  { relation with
    constructors := fun address object objectFields usizeFields scalarBytes lookup payload =>
      have block := relation.constructors address object objectFields usizeFields scalarBytes
        lookup payload
      { layout :=
          { validBlock := block.layout.validBlock
            tagFits := block.layout.tagFits
            tagRead := block.layout.tagRead
            objectFieldRead := block.layout.objectFieldRead }
        objectFieldsAllocated := block.objectFieldsAllocated
        headerRead := block.headerRead } }

/--
The run of a shaped body that reads ground statics and no once cell, from the world of the initial
memory with the objects of the statics, under the counts: `program` has an initial memory `memory`
and, at some source addresses `address`, world `allocation` and objects `objects`, the world
`GroundValueInitialWorld` holds, and when the source state `GroundStatics.initialSourceOf` of the
world is `CountsReady` at headroom `0` in it, the body runs from that world, memory and source
state with the pointer blocks of the table as the reserved set and the heap values of the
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
      (CountsReady 0 allocation (GroundStatics.initialSourceOf allocation.sourceNext objects)
          memory →
        HeaderWarmShapedRunsFrom good program shapes pointers []
          (GroundStatics.mk pointers address).values.value
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          (GroundStatics.initialSourceOf allocation.sourceNext objects) function declaration code)

/-- **The warm claim of a shaped body with ground statics and no once cell, at the initial
memory.** For the table `pointers` of the names `names` with the LP64 identifiers of their C names,
whose pointer globals pass `Closing.Input.groundReadCheck`, whose objects pass
`Closing.Input.groundValueCheck` at the strings `strings`, and whose names the direct context
gives only object types (`Closing.Input.groundTableCheck`), a predicate `good` that holds at every
state at its own entry world (`start`, for instance `MpzGhost.withWord_mpzTied`) and the claim
`HeaderContractWarmShapedCallRefines` with no once cell at every map of values give
`HeaderWarmShapedStaticInitialRuns`: at the world of `Closing.Input.groundValueInitialWorld` the
source state is related at the generated-main projection identifiers
(`AllocationStateRelation.withIds`), its heap is below its frontier, the pointer blocks are valid,
the statics are placed at the signatures of the context (`GroundStatics.placed_iff`,
`StaticValues.Placed.placedAt`) and the empty table of cells is warm (`OnceStatics.warm_nil`). -/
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
  refine ⟨memory, initialized, address, allocation, heapObjects, world, fun counts => ?_⟩
  intro arguments entryState bodyState result typed shaped bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines _ allocation _ arguments _ entryState bodyState result typed shaped
    world.2.2.2.2.1.sourceWellFormed.heapBelowNext bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary
    (world.2.2.2.2.1.withIds _) ⟨counts, start _ _ _⟩ world.2.1
    ⟨(GroundStatics.placed_iff.mp world.1).placedAt
      (Closing.Input.objects_of_groundTableCheck objects).2,
      OnceStatics.warm_nil _ _ _ _ _⟩ related casted

end CertiLean.EndToEnd
