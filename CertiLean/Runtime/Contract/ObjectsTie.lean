/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.RouteLine

/-!
# Ties of every heap object to its block

`ObjectsTie good allocation state memory`: every object of the source heap of `state` has
`good object memory block` at the block `block` of its address in the world `allocation`. When
`good` reads the memory only at that block (`ObjectsTie.Stable good`: it holds of every memory that
agrees with the memory at the block), the tie has the laws of `TieKeeps` once for every such `good`:

* `ObjectsTie.preserveTarget`, `ObjectsTie.write`, `ObjectsTie.heap`, `ObjectsTie.freeList`: the
  tie survives every memory that preserves the existing blocks, the write of a source local, a
  change of the source state that keeps the heap, and the release of the local blocks of a
  generated function;
* `ObjectsTie.allocateConstructor`, `ObjectsTie.allocate`: the allocation of a constructor object
  or of an object that has `good` at its new block;
* `ObjectsTie.replace`: the replacement of an object by one that has `good` at the block of its
  address, in every memory that agrees with the memory at every other block;
  `ObjectsTie.eraseObject`: the erasure of an object, in every such memory;
* `ObjectsTie.keeps`: the laws of `TieKeeps`, when every constructor object has `good`
  everywhere.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **The tie of every heap object to its block.** Every object `object` at an address `address`
of the source heap of `state` has `good object memory (allocation.embedding address)`. -/
def ObjectsTie (good : CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  ∀ address object, state.heap address = some object →
    good object memory (allocation.embedding address)

/-- `good` reads the memory only at the block: it holds of every memory that agrees with the
memory at the block. -/
def ObjectsTie.Stable (good : CertiLean.Runtime.HeapObject → Memory.State → Block → Prop) :
    Prop :=
  ∀ ⦃object memory later block⦄, good object memory block → memory.AgreesAt later block →
    good object later block

namespace ObjectsTie

variable {good : CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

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
    ObjectsTie good laterAllocation state later := fun address _ found => by
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact stable (tie _ _ found) (preservation.agrees _ (relation.heapBlockValid found))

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
    ObjectsTie good allocation (state.write fvarId value) laterMemory := fun _ _ found =>
  stable (tie _ _ (by rwa [CertiLean.Runtime.State.write_heap] at found))
    (Memory.assignLocation_agreesAt_of_ne (fun equal =>
      laterRelation.runtime.heapBlock_not_reserved found
        (by rw [equal]; exact laterRelation.localBlock lookup)) assignment)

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
    ObjectsTie good allocation state freed := fun address _ found =>
  stable (tie _ _ found) (memory.freeList_agreesAt_of_blocks_ne
    (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
      (by rw [equal]; exact freedReserved range member)) freedEquation)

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
      laterMemory := by
  intro address object found
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    exact constructor info fields _ _
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact stable (tie _ _ old) (agrees old)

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
    ObjectsTie good allocation (state.replaceObject a replacement) later := by
  intro address object found'
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    exact held
  · have old : state.heap address = some object := by
      dsimp only [CertiLean.Runtime.State.replaceObject] at found'
      rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found'
    exact stable (tie _ _ old) (agree _ fun same => here (allocation.embedding.injective_below
      (relation.heapAddressBelow old) (relation.heapAddressBelow found) same))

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
    ObjectsTie good allocation (state.eraseObject a) later := by
  intro address object found'
  by_cases same : address = a
  · subst same
    simp [CertiLean.Runtime.State.eraseObject] at found'
  · have before : state.heap address = some object := by
      simpa [CertiLean.Runtime.State.eraseObject,
        CertiLean.Runtime.Heap.erase_other _ _ _ same] using found'
    exact stable (tie _ _ before) (agree _ fun equal => same (allocation.embedding.injective_below
      (relation.heapAddressBelow before) (relation.heapAddressBelow found) equal))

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
    ObjectsTie good laterAllocation (state.allocate object).1 later := by
  intro address object' found
  by_cases new : address = state.next
  · subst new
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    exact fresh
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address new] at found
    exact preserveTarget stable relation tie preservation extension _ _ found

/-- The tie has the laws of `TieKeeps` when `good` is `stable` and holds of every constructor
object at every block, so it goes beside the other ties (`TieKeeps.and`). -/
theorem keeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (stable : Stable good)
    (constructor : ∀ info fields memory block,
      good (CertiLean.Runtime.HeapObject.initialConstructor info fields) memory block) :
    TieKeeps projectionIds (ObjectsTie good) where
  preserve := fun _ _ _ _ _ _ tie relation extension preserved =>
    preserveTarget stable relation tie preserved extension
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie laterRelation lookup assignment =>
    write stable tie laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ tie relation freedReserved freedEquation =>
    freeList stable tie relation freedReserved freedEquation
  heap := fun _ _ _ _ tie same => heap tie same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ tie relation extension agrees =>
    allocateConstructor stable constructor tie relation extension fun _ _ found =>
      (agrees found).agrees _ rfl

end ObjectsTie

end CertiLean.CompCert.V318.Concrete.Runtime
