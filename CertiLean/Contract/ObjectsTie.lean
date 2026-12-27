/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.AtBlocks
public import CertiLean.Simulation.Contract.RouteLine

/-!
# Ties of every heap object to its block

A tie that relates every object of the source heap to its block (`AtBlocks held`) has the laws of
`TieKeeps` once for every `held` that reads the memory only at the block and survives in a later
world (`BlockLocal held`):

* `AtBlocks.write`, `AtBlocks.freeList`: the tie survives the write of a source local with the
  assignment of a local block, and the release of the local blocks of a generated function;
* `AtBlocks.tieKeeps`: the laws of `TieKeeps`, when every constructor object has `held` at every
  block.

`ObjectsTie good` is its instance at a `good` that does not read the world: every object of the
source heap of `state` has `good object memory block` at the block `block` of its address. When
`good` is stable (`ObjectsTie.Stable good`: it holds of every memory that agrees with the memory at
the block), the laws above are laws of the tie: `ObjectsTie.preserveTarget`, `.write`, `.heap`,
`.freeList`, `.allocateConstructor`, `.allocate`, `.replace`, `.eraseObject` and `.keeps`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace AtBlocks

variable
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- The facts survive the write of a source local with the assignment of a local block of the
generated function: the block of a heap object is not a local block. -/
theorem write {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}
    (transport : BlockLocal held) (holds : AtBlocks held allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    AtBlocks held allocation (state.write fvarId value) laterMemory :=
  holds.ofAgreesAt transport rfl fun _ _ found =>
    Memory.assignLocation_agreesAt_of_ne (fun equal =>
      laterRelation.runtime.heapBlock_not_reserved found
        (by rw [equal]; exact laterRelation.localBlock lookup)) assignment

/-- The facts survive the release of blocks of `reserved` at a source heap related to the released
memory, whose world avoids `reserved`. -/
theorem freeList {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (transport : BlockLocal held) (holds : AtBlocks held allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    AtBlocks held allocation state freed :=
  holds.ofAgreesAt transport rfl fun address _ found => memory.freeList_agreesAt_of_blocks_ne
    (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
      (by rw [equal]; exact freedReserved range member)) freedEquation

/-- **The facts of the heap objects at their blocks have the laws of `TieKeeps`**, when they are
`BlockLocal` and every new constructor object has the fact at every block. -/
theorem tieKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (transport : BlockLocal held)
    (constructors : ∀ allocation info fields memory block,
      held allocation (CertiLean.Runtime.HeapObject.initialConstructor info fields) memory block) :
    TieKeeps projectionIds (AtBlocks held) where
  preserve := fun _ _ _ _ _ _ holds relation extension preserved =>
    keepsPreserveTarget transport relation extension preserved holds
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ holds laterRelation lookup assignment =>
    write transport holds laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ holds relation freedReserved freedEquation =>
    freeList transport holds relation freedReserved freedEquation
  heap := fun _ _ _ _ holds same =>
    holds.ofAgreesAt transport same fun _ _ _ => Memory.State.AgreesAt.refl _ _
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ holds relation extension agrees =>
    holds.allocate transport relation rfl extension
      (fun _ _ found => (agrees found).agrees _ rfl) (constructors _ _ _ _ _)

end AtBlocks

/-- **The tie of every heap object to its block.** Every object `object` at an address `address`
of the source heap of `state` has `good object memory (allocation.embedding address)`: `AtBlocks`
at a relation that does not read the world. -/
def ObjectsTie (good : CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  AtBlocks (fun _ => good) allocation state memory

/-- `good` reads the memory only at the block: it holds of every memory that agrees with the
memory at the block. -/
def ObjectsTie.Stable (good : CertiLean.Runtime.HeapObject → Memory.State → Block → Prop) :
    Prop :=
  ∀ ⦃object memory later block⦄, good object memory block → memory.AgreesAt later block →
    good object later block

namespace ObjectsTie

variable {good : CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- A stable `good` is `BlockLocal`: it does not read the world. -/
theorem Stable.blockLocal (stable : Stable good) : BlockLocal fun _ => good :=
  fun _ _ _ _ _ _ _ agrees holds => stable holds agrees

/-- The tie survives every memory `later` that preserves the existing blocks of `memory`, in every
world that extends `allocation`. -/
theorem preserveTarget {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State}
    (stable : Stable good)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : ObjectsTie good allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    ObjectsTie good laterAllocation state later :=
  AtBlocks.keepsPreserveTarget stable.blockLocal relation extension preservation tie

/-- The tie survives the write of a source local with the assignment of a local block of the
generated function. -/
theorem write {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}
    (stable : Stable good)
    (tie : ObjectsTie good allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    ObjectsTie good allocation (state.write fvarId value) laterMemory :=
  AtBlocks.write stable.blockLocal tie laterRelation lookup assignment

/-- The tie reads the source state only through its heap. -/
theorem heap {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (tie : ObjectsTie good allocation state memory)
    (same : later.heap = state.heap) : ObjectsTie good allocation later memory :=
  fun _ _ found => tie _ _ (same ▸ found)

/-- The tie survives the release of blocks of `reserved` at a source heap related to the released
memory, whose world avoids `reserved`. -/
theorem freeList {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (stable : Stable good)
    (tie : ObjectsTie good allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    ObjectsTie good allocation state freed :=
  AtBlocks.freeList stable.blockLocal tie relation freedReserved freedEquation

/-- The tie survives the allocation of a constructor object and the write of a source local, at
every later world and every memory that keeps the block of each allocated source address, when
every constructor object has `good` at every block (`constructor`). -/
theorem allocateConstructor {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (stable : Stable good)
    (constructor : ∀ info fields memory block,
      good (CertiLean.Runtime.HeapObject.initialConstructor info fields) memory block)
    (tie : ObjectsTie good allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    ObjectsTie good laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
      laterMemory :=
  AtBlocks.allocate stable.blockLocal tie relation rfl extension (fun _ _ found => agrees found)
    (constructor info fields _ _)

/-- **The tie survives the replacement of a heap object.** At a source heap related to `memory`,
the replacement of the object `o` at `a` by `replacement` keeps the tie in every memory `later`
that agrees with `memory` at every block other than that of `a` (`agree`), when `replacement` has
`good` at the block of `a` in `later` (`held`): every other object keeps its block, apart from that
of `a` by the injectivity of the world below `next`. -/
theorem replace {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (stable : Stable good)
    (tie : ObjectsTie good allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block)
    (held : good replacement later (allocation.embedding a)) :
    ObjectsTie good allocation (state.replaceObject a replacement) later :=
  AtBlocks.replace stable.blockLocal tie relation found agree held

/-- **The tie survives the erasure of a heap object.** At a source heap related to `memory`, the
erasure of the object `o` at `a` keeps the tie in every memory `later` that agrees with `memory` at
every block other than that of `a` (`agree`): every other object keeps its block, apart from that
of `a` by the injectivity of the world below `next`. -/
theorem eraseObject {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject}
    (stable : Stable good)
    (tie : ObjectsTie good allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    ObjectsTie good allocation (state.eraseObject a) later :=
  AtBlocks.eraseObject stable.blockLocal tie relation found agree

/-- The tie survives the allocation of an object `object` that has `good` at its new block
(`fresh`), in every memory that preserves the existing blocks of `memory` and every world that
extends `allocation`. -/
theorem allocate {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {object : CertiLean.Runtime.HeapObject}
    (stable : Stable good)
    (tie : ObjectsTie good allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (fresh : good object later (laterAllocation.embedding state.next)) :
    ObjectsTie good laterAllocation (state.allocate object).1 later :=
  AtBlocks.allocate stable.blockLocal tie relation rfl extension
    (fun _ _ found => preservation.agrees _ (relation.heapBlockValid found)) fresh

/-- The tie has the laws of `TieKeeps` when `good` is `stable` and holds of every constructor
object at every block, so it goes beside the other ties (`TieKeeps.and`). -/
theorem keeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (stable : Stable good)
    (constructor : ∀ info fields memory block,
      good (CertiLean.Runtime.HeapObject.initialConstructor info fields) memory block) :
    TieKeeps projectionIds (ObjectsTie good) :=
  AtBlocks.tieKeeps projectionIds stable.blockLocal fun _ => constructor

end ObjectsTie

end CertiLean.CompCert.V318.Concrete.Runtime
