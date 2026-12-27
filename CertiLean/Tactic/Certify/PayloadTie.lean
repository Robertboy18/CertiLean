/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.External
public import CertiLean.Simulation.Concrete.Data.LetCall
public import CertiLean.Simulation.Contract.Route

/-!
# Heap objects and their contents in memory

* `PayloadTie.preserveTarget`, `PayloadTie.write`, `PayloadTie.heap`, `PayloadTie.freeList`,
  `PayloadTie.allocateConstructor`: for every `held` that reads a block only through its contents
  and permissions (`HeldAgrees`), the tie survives every memory that preserves the existing
  blocks, the write of a source local with the assignment of a local block, a change of the state
  that keeps its heap, the release of the local blocks at a return and, when every constructor
  payload is held, the allocation of a constructor object; `PayloadTie.keeps`: these are the laws
  of `TieKeeps`, so the tie goes beside the array tie (`TieKeeps.and`).
* `PayloadTie.replaceObject`, `PayloadTie.allocate`: the tie survives the replacement of an object
  by one whose payload is held at its block, in a memory that agrees outside that block, and the
  allocation of an object whose payload is held at its new block, in a memory that preserves the
  existing blocks.
* `PayloadTie.initialSourceOf`: the tie at a source state of static objects whose blocks hold
  their payloads.
* `PayloadTie.eraseObject`: the tie survives the erasure of an object in a memory that agrees
  outside its block; `PayloadTie.keepsRelease`, `PayloadTie.keepsReplaceStore` and
  `PayloadTie.keepsPreserveTarget`: so it is kept by a release with the free of its block, by the
  replacement of an object by a constructor object with a store into its block (when every
  constructor payload is held) and by target-only activity that keeps every existing block.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ByteArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The tie of the objects of a payload.** Every object of the source heap of `state` is, by its
payload, `held` in `memory` at the pointer to the start of the block of its address in the world
`allocation`. -/
def PayloadTie (held : CertiLean.Runtime.Payload → Memory.State → Value → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  ∀ address object, state.heap address = some object →
    held object.payload memory (.pointer (allocation.embedding address) Offset.zero)

/-- `held` reads a block only through its contents and permissions: a payload held at the start of
a block of `memory` is held there in every memory that agrees with `memory` at the block. -/
def HeldAgrees (held : CertiLean.Runtime.Payload → Memory.State → Value → Prop) : Prop :=
  ∀ ⦃payload : CertiLean.Runtime.Payload⦄ ⦃memory later : Memory.State⦄ ⦃block : Block⦄,
    held payload memory (.pointer block Offset.zero) → memory.AgreesAt later block →
      held payload later (.pointer block Offset.zero)

namespace PayloadTie

variable {held : CertiLean.Runtime.Payload → Memory.State → Value → Prop}

/-- The tie survives every memory `later` that preserves the existing blocks of `memory`, in every
world that extends `allocation`: every object keeps its block, which is valid in `memory`. -/
theorem preserveTarget (agrees : HeldAgrees held) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : PayloadTie held allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    PayloadTie held laterAllocation state later := by
  intro address object found
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact agrees (tie address object found) (preservation.agrees _ (relation.heapBlockValid found))

/-- The tie survives the write of a source local with the assignment of a local block of the
generated function: the write keeps the heap, and the block of an allocated source address is not
a local block, so the assignment keeps it (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem write (agrees : HeldAgrees held) {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}
    (tie : PayloadTie held allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    PayloadTie held allocation (state.write fvarId value) laterMemory := by
  intro address object finalLookup
  have found := finalLookup
  rw [CertiLean.Runtime.State.write_heap] at found
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved finalLookup
      (by rw [equal]; exact laterRelation.localBlock lookup)
  exact agrees (tie address object found)
    (Memory.assignLocation_agreesAt_of_ne different assignment)

/-- The tie reads the source state only through its heap. -/
theorem heap {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (tie : PayloadTie held allocation state memory)
    (same : later.heap = state.heap) : PayloadTie held allocation later memory :=
  fun address object found => tie address object (same ▸ found)

/-- The tie survives the release of blocks of `reserved` (`Memory.State.freeList`) at a source heap
related to the released memory, whose world avoids `reserved`: the release of the local blocks of
a generated function at its return. -/
theorem freeList (agrees : HeldAgrees held) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (tie : PayloadTie held allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    PayloadTie held allocation state freed := by
  intro address object found
  exact agrees (tie address object found) (memory.freeList_agreesAt_of_blocks_ne
    (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
      (by rw [equal]; exact freedReserved range member)) freedEquation)

/-- The tie survives the allocation of a constructor object and the write of a source local, at
every later world and every memory that keeps the block of each allocated source address
(`agreesAt`), when every constructor payload is held (`constructors`): the new object holds a
constructor payload, and every older object keeps its block and its memory. -/
theorem allocateConstructor (agrees : HeldAgrees held)
    (constructors : ∀ info fields memory value,
      held (CertiLean.Runtime.HeapObject.initialConstructor info fields).payload memory value)
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : List CertiLean.Runtime.Value} {fvarId : Lean.FVarId}
    {value : CertiLean.Runtime.Value}
    (tie : PayloadTie held allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agreesAt :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    PayloadTie held laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
      laterMemory := by
  intro address object found
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    exact constructors info fields _ _
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact agrees (tie address object old) (agreesAt old)

/-- The tie of a `held` that reads blocks through their contents and permissions, and holds at
every constructor payload, has the laws of `TieKeeps`: `PayloadTie.preserveTarget`,
`PayloadTie.write`, `PayloadTie.freeList`, `PayloadTie.heap` and
`PayloadTie.allocateConstructor`, so it goes beside the array tie (`TieKeeps.and`). -/
theorem keeps (agrees : HeldAgrees held)
    (constructors : ∀ info fields memory value,
      held (CertiLean.Runtime.HeapObject.initialConstructor info fields).payload memory value)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (PayloadTie held) where
  preserve := fun _ _ _ _ _ _ tie relation extension preserved =>
    preserveTarget agrees relation tie preserved extension
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie laterRelation lookup assignment =>
    write agrees tie laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ tie relation freedReserved freedEquation =>
    freeList agrees tie relation freedReserved freedEquation
  heap := fun _ _ _ _ tie same => heap tie same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ tie relation extension agreesAt =>
    allocateConstructor agrees constructors tie relation extension
      fun _ _ found => (agreesAt found).agrees _ rfl

/-- The tie survives the replacement of the object at a source address `a` by an object
`replacement` whose payload is held at the block of `a` in `later` (`replaced`), in every memory
that agrees with `memory` at every other block: every other object keeps its block, apart from
that of `a` by the injectivity of the world below `next`. -/
theorem replaceObject (agrees : HeldAgrees held) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (tie : PayloadTie held allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (replaced : held replacement.payload later (.pointer (allocation.embedding a) Offset.zero))
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    PayloadTie held allocation (state.replaceObject a replacement) later := by
  intro address object found'
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    exact replaced
  · have old : state.heap address = some object := by
      dsimp only [CertiLean.Runtime.State.replaceObject] at found'
      rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found'
    exact agrees (tie address object old) (agree _ fun same => here
      (allocation.embedding.injective_below (relation.heapAddressBelow old)
        (relation.heapAddressBelow found) same))

/-- The tie survives the allocation of an object whose payload is held in `later` at the block of
the new address (`created`), in every memory that preserves the existing blocks of `memory` and
every world that extends `allocation`: every older object keeps its block
(`PayloadTie.preserveTarget`). -/
theorem allocate (agrees : HeldAgrees held) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (tie : PayloadTie held allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (created :
      held object.payload later
        (.pointer (laterAllocation.embedding allocation.sourceNext) Offset.zero)) :
    PayloadTie held laterAllocation (state.allocate object).1 later := by
  intro address object' found
  by_cases fresh : address = state.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    rw [relation.sourceNext_eq]
    exact created
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at found
    exact preserveTarget agrees relation tie preservation extension address object' found

/-- **The tie at a source state of static objects.** The source state
`GroundStatics.initialSourceOf sourceNext objects` satisfies the tie in a world whose block at
every source address below `sourceNext` holds the payload of the object there (`statics`): it has
no other object. -/
theorem initialSourceOf {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (statics : ∀ address, address < sourceNext →
      held (objects address).payload memory (.pointer (allocation.embedding address) Offset.zero)) :
    PayloadTie held allocation (GroundStatics.initialSourceOf sourceNext objects) memory := by
  intro address object found
  by_cases below : address < sourceNext
  · rw [GroundStatics.initialSourceOf_heap below] at found
    cases found
    exact statics address below
  · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at found

/-- The tie survives the erasure of the object at a source address `a`, in every memory that
agrees with `memory` at every other block: every other object keeps its block, apart from that of
`a` by the injectivity of the world below `next`. -/
theorem eraseObject (agrees : HeldAgrees held) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject}
    (tie : PayloadTie held allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    PayloadTie held allocation (state.eraseObject a) later := by
  intro address object found'
  by_cases same : address = a
  · subst same
    simp [CertiLean.Runtime.State.eraseObject] at found'
  · have old : state.heap address = some object := by
      simpa [CertiLean.Runtime.State.eraseObject,
        CertiLean.Runtime.Heap.erase_other _ _ _ same] using found'
    exact agrees (tie address object old) (agree _ fun equal => same
      (allocation.embedding.injective_below (relation.heapAddressBelow old)
        (relation.heapAddressBelow found) equal))

/-- The tie is an entry premise kept by the erasure of a heap object with a free of its block
(`KeepsRelease`, `PayloadTie.eraseObject`): the free keeps every other block. -/
theorem keepsRelease (agrees : HeldAgrees held) : KeepsRelease (PayloadTie held) :=
  fun relation lookup freed tie =>
    eraseObject agrees tie relation lookup fun _ different =>
      Memory.State.free_agreesAt_of_ne different freed

/-- The tie is an entry premise kept by the replacement of a heap object by a constructor object
paired with a store into that object's block (`KeepsReplaceStore`, `PayloadTie.replaceObject`),
when every constructor payload is held (`constructors`): the store keeps every other block. -/
theorem keepsReplaceStore (agrees : HeldAgrees held)
    (constructors : ∀ objectFields usizeFields scalarBytes memory value,
      held (.constructor objectFields usizeFields scalarBytes) memory value) :
    KeepsReplaceStore (PayloadTie held) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ relation lookup _ constructor _ storedEquation tie
  obtain ⟨objectFields, usizeFields, scalarBytes, replacementPayload⟩ := constructor
  refine replaceObject agrees tie relation lookup ?_
    (fun _ different => Memory.State.store_agreesAt_of_ne different storedEquation)
  rw [replacementPayload]
  exact constructors objectFields usizeFields scalarBytes _ _

/-- The tie is an entry premise kept by target-only activity that keeps every existing block, for
a world that extends the earlier one (`KeepsPreserveTarget`, `PayloadTie.preserveTarget`). -/
theorem keepsPreserveTarget (agrees : HeldAgrees held) :
    KeepsPreserveTarget (PayloadTie held) :=
  fun relation extension preserved tie => preserveTarget agrees relation tie preserved extension

end PayloadTie

end CertiLean.Tactic.Certify.ByteArrayCall
