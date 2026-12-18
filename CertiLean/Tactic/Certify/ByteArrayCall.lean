/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ByteArray
import CertiLean.Runtime.Contract.Route
import CertiLean.Simulation.Concrete.Call.External
import CertiLean.Simulation.Concrete.Data.LetCall

/-!
# The tie of the objects of a payload, and the reads of a byte array as external call runs

The block-world relation `AllocationStateRelation` says nothing of the contents of the scalar
objects of the source heap. `PayloadTie held` is the tie of the objects of every payload that
`held` relates to the memory: every object of the heap is, by its payload, `held` at the pointer
to its block. At `held := ByteArrayHeld` every byte array object (a scalar array of one-byte
elements) of the heap with the bytes `bytes` is a byte array of `bytes` in memory
(`Source.Claim.byteArrayRep`).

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
* `ByteArrayHeld`, `byteArrayHeld_agrees`, `byteArrayTie_keeps`: the byte array objects, which read
  their blocks by loads only; `byteArrayTie_initialSourceOf`, `byteArrayTie_initialSource`: the tie
  at a source state of statics none of which is a byte array, as the ground strings;
  `byteArrayRep_holds_store_count`, `byteArrayTie_withReferences`, `byteArrayTie_increment`: a count
  store keeps every byte array, so the tie survives a change of a count, an increment, and the pairs
  of an increment or a non-final decrement with their count writes
  (`byteArrayTie_keepsIncrementZero`, `byteArrayTie_keepsDecrement`), and an increment written in a
  later memory (`byteArrayTie_keepsRetained`); `Global.GroundRepresents.byteArrayRep_holds`: a
  ground byte array static is a byte array.
* `byteArrayReadExternal_callRunAt`: **the external call step of a read of a byte array.** At
  every runtime that includes the contract `Contract.byteArrayReadEntry symbol resultType
  indexCount read`, every source call on a tied byte array object and on tagged indices below
  `2 ^ 63` at which `read` returns the C value `value`, which keeps the state and returns a result
  related to `value`, refines; `byteArraySizeExternal_callRunAt` (`ByteArray.size`,
  `lean_byte_array_size`) and `byteArrayFgetExternal_callRunAt` (`ByteArray.get`,
  `lean_byte_array_fget`) are its instances.
* `byteArrayPairExternal_callRunAt`: **the external call step of a read of two byte arrays**, at
  every runtime that includes `Contract.byteArrayPairEntry symbol resultType read`, on two tied byte
  array objects; `byteArrayTestExternal_callRunAt` is its instance at a Boolean test returned as a
  `uint8_t` (`ByteArray.decEq`, `lean_sarray_dec_eq`; `ByteArray.decidableLT`,
  `lean_byte_array_dec_lt`).

## Scope

For every program, every runtime that includes the contracts and every byte array of the heap
tied by `PayloadTie ByteArrayHeld`. A read out of bounds of `lean_byte_array_fget` is outside its
contract, so it is outside these theorems.
-/

namespace CertiLean.Tactic.Certify.ByteArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (byteArrayRep)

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

/-- **A byte array payload at a value.** A scalar array of one-byte elements with the bytes
`bytes` is a byte array of `bytes` at the value (`byteArrayRep`); every other payload is held at
every value. -/
def ByteArrayHeld (payload : CertiLean.Runtime.Payload) (memory : Memory.State) (value : Value) :
    Prop :=
  ∀ size capacity bytes, payload = .scalarArray 1 size capacity bytes →
    byteArrayRep.holds memory bytes value

/-- A payload that is no scalar array of one-byte elements is held at every value. -/
theorem ByteArrayHeld.of_ne {payload : CertiLean.Runtime.Payload} {memory : Memory.State}
    {value : Value} (other : ∀ size capacity bytes, payload ≠ .scalarArray 1 size capacity bytes) :
    ByteArrayHeld payload memory value :=
  fun size capacity bytes same => absurd same (other size capacity bytes)

/-- A byte array reads its block by loads only, so it is one of every memory that agrees at the
block. -/
theorem byteArrayHeld_agrees : HeldAgrees ByteArrayHeld := by
  intro payload memory later block held agreement size capacity bytes same
  obtain ⟨block', at_block, fits, sized, data⟩ := held size capacity bytes same
  simp only [Value.pointer.injEq, and_true] at at_block
  subst at_block
  refine ⟨_, rfl, fits, ?_, fun index byte got => ?_⟩
  · rw [← agreement.load]; exact sized
  · rw [← agreement.load]; exact data index byte got

/-- **The byte array tie has the laws of `TieKeeps`**: the new object of a constructor holds no
byte array. -/
theorem byteArrayTie_keeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (PayloadTie ByteArrayHeld) :=
  PayloadTie.keeps byteArrayHeld_agrees
    (fun _ _ _ _ => ByteArrayHeld.of_ne fun _ _ _ same => by
      simp [CertiLean.Runtime.HeapObject.initialConstructor] at same)
    projectionIds

/-- **The byte array tie at a source state of static objects without byte arrays.** The source
state `GroundStatics.initialSourceOf sourceNext objects` satisfies the byte array tie in every
world when no object below `sourceNext` is a byte array (`notBytes`). -/
theorem byteArrayTie_initialSourceOf {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (notBytes : ∀ address, address < sourceNext → ∀ size capacity bytes,
      (objects address).payload ≠ .scalarArray 1 size capacity bytes) :
    PayloadTie ByteArrayHeld allocation (GroundStatics.initialSourceOf sourceNext objects)
      memory :=
  PayloadTie.initialSourceOf fun address below => ByteArrayHeld.of_ne (notBytes address below)

/-- **The byte array tie at the initial source state.** The source state
`GroundStatics.initialSource sourceNext text` holds ground string objects only, so it satisfies
the byte array tie in every world. -/
theorem byteArrayTie_initialSource {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {text : SourceAddress → String} :
    PayloadTie ByteArrayHeld allocation (GroundStatics.initialSource sourceNext text) memory :=
  byteArrayTie_initialSourceOf fun _ _ _ _ _ payload => by cases payload

/-- **A byte array under a count store.** A 32-bit store at byte 0 of any block keeps every byte
array: its size word and its bytes lie from byte 8 on. -/
theorem byteArrayRep_holds_store_count {memory later : Memory.State} {storedBlock : Block}
    {value : Value} (store : memory.store .int32 storedBlock 0 value = some later)
    {bytes : List UInt8} {v : Value} (holds : byteArrayRep.holds memory bytes v) :
    byteArrayRep.holds later bytes v := by
  obtain ⟨block, rfl, fits, size, data⟩ := holds
  have load : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      later.load chunk block offset = memory.load chunk block offset := by
    intro chunk offset far
    by_cases same : block = storedBlock
    · subst same
      exact Memory.State.load_store_other_same_block store
        (Or.inl (by simp [Memory.chunkSize]; omega))
    · exact ((Memory.State.store_agreesAt_of_ne same store).load chunk offset).symm
  refine ⟨block, rfl, fits, ?_, fun index byte got => ?_⟩
  · rw [load _ _ (by decide)]
    exact size
  · rw [load _ _ (by
      rw [Int.ofNat_eq_natCast]; unfold CertiLean.Source.Claim.arrayDataOffset; omega)]
    exact data index byte got

/-- **The byte array tie survives a change of the count of a heap object.** At a source heap
related to `memory`, the replacement of the object `o` at `a` by `o` with the count `references`
keeps the tie in the memory `later` that is a store of an `int32` at byte 0 of the block of `a` or
`memory` itself (`effect`): the store keeps every byte array (`byteArrayRep_holds_store_count`)
and every other block, and the count keeps the payload of `o`. -/
theorem byteArrayTie_withReferences {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {references : CertiLean.Runtime.RefCount}
    (tie : PayloadTie ByteArrayHeld allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (effect :
      (∃ value, memory.store .int32 (allocation.embedding a) 0 value = some later) ∨
        later = memory) :
    PayloadTie ByteArrayHeld allocation (state.replaceObject a (o.withReferences references))
      later := by
  refine PayloadTie.replaceObject byteArrayHeld_agrees tie relation found
    (fun size capacity bytes payload => ?_) (fun block different => ?_)
  · have held := tie a o found size capacity bytes payload
    rcases effect with ⟨_, stored⟩ | rfl
    · exact byteArrayRep_holds_store_count stored held
    · exact held
  · rcases effect with ⟨_, stored⟩ | rfl
    · exact Memory.State.store_agreesAt_of_ne different stored
    · exact Memory.State.AgreesAt.refl _ _

/-- **The byte array tie survives an increment** (`lean_inc_ref_n`) of a heap object `o` at `a`:
the count write `IncrementMemory` at the block of `a` keeps every byte array
(`byteArrayRep_holds_store_count`) and every other block, and the increment keeps the payload of
`o`. -/
theorem byteArrayTie_increment {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {n : USize}
    (tie : PayloadTie ByteArrayHeld allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (allocation.embedding a) n later) :
    PayloadTie ByteArrayHeld allocation
      (state.replaceObject a (o.withReferences (o.header.references.increment n.toNat)))
      later := by
  obtain ⟨_, -, stored | ⟨_, unchanged⟩⟩ := effect
  · exact byteArrayTie_withReferences tie relation found (.inl ⟨_, stored⟩)
  · exact byteArrayTie_withReferences tie relation found (.inr unchanged)

/-- The byte array tie is an entry premise kept by the pair of a source increment by
`n ≤ LEAN_RC_INC_MAX` and its target count write (`KeepsIncrementZero`): a checked increment of a
tagged value changes nothing, and the increment of a heap object writes its count word or nothing
(`byteArrayTie_withReferences`). -/
theorem byteArrayTie_keepsIncrementZero : KeepsIncrementZero (PayloadTie ByteArrayHeld) := by
  intro _ _ _ _ _ _ _ _ _ _ relation _ step effect tie
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact tie
  | heap lookup =>
      obtain ⟨_, _, stored | ⟨_, unchanged⟩⟩ := effect
      · exact byteArrayTie_withReferences tie relation lookup (.inl ⟨_, stored⟩)
      · exact byteArrayTie_withReferences tie relation lookup (.inr unchanged)

/-- The byte array tie is an entry premise kept by the pair of a non-final source decrement of a
heap object and its target count write (`KeepsDecrement`, `byteArrayTie_withReferences`). -/
theorem byteArrayTie_keepsDecrement : KeepsDecrement (PayloadTie ByteArrayHeld) := by
  intro _ _ _ _ _ _ _ _ _ _ relation step effect tie
  cases step with
  | heap lookup _ =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      exact byteArrayTie_withReferences tie relation lookup (.inl ⟨_, stored⟩)

/-- **The byte array tie survives an increment written in a later memory.** At a source heap
related to `memory`, the source increment of the object at `address` (`step`) keeps the tie from
`memory` to every memory `laterMemory` reached by a memory `bodyMemory` that keeps the existing
blocks of `memory` (`preserved`), the count write of the increment at the block of `address` there
(`effect`, `RefCountRuntimeLayer.IncrementMemory`), and a memory that agrees with the result at
every block valid in `memory` (`agrees`), in every world that extends `allocation`: every heap
object keeps its block below the source frontier, the count write keeps every byte array
(`byteArrayRep_holds_store_count`), and every other block is kept by the injectivity of the world
below `next`. -/
theorem byteArrayTie_keepsRetained {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state finalState : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
    {count : Nat} {check : Bool} {n : USize}
    {memory bodyMemory callMemory laterMemory : Memory.State}
    (step : CertiLean.Runtime.Increment (.heap address) count check false state finalState)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : PayloadTie ByteArrayHeld allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks bodyMemory)
    (effect : RefCountRuntimeLayer.IncrementMemory bodyMemory (allocation.embedding address) n
      callMemory)
    (agrees : ∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block) :
    PayloadTie ByteArrayHeld laterAllocation finalState laterMemory := by
  cases step with
  | heap lookup =>
    obtain ⟨_, _, effect⟩ := effect
    intro a o found
    by_cases here : a = address
    · subst here
      dsimp only [CertiLean.Runtime.State.replaceObject] at found
      rw [CertiLean.Runtime.Heap.insert_self] at found
      cases found
      have valid := relation.heapBlockValid lookup
      rw [extension.toBlock_eq (relation.heapAddressBelow lookup)]
      refine byteArrayHeld_agrees (fun size capacity bytes payload => ?_) (agrees _ valid)
      have body := byteArrayHeld_agrees (tie a _ lookup) (preserved.agrees _ valid)
        size capacity bytes payload
      rcases effect with stored | ⟨-, rfl⟩
      · exact byteArrayRep_holds_store_count stored body
      · exact body
    · have before : state.heap a = some o := by
        dsimp only [CertiLean.Runtime.State.replaceObject] at found
        rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found
      have apart : allocation.embedding a ≠ allocation.embedding address := fun same =>
        here (allocation.embedding.injective_below (relation.heapAddressBelow before)
          (relation.heapAddressBelow lookup) same)
      have valid := relation.heapBlockValid before
      rw [extension.toBlock_eq (relation.heapAddressBelow before)]
      refine byteArrayHeld_agrees (tie a o before)
        (((preserved.agrees _ valid).trans ?_).trans (agrees _ valid))
      rcases effect with stored | ⟨-, rfl⟩
      · exact Memory.State.store_agreesAt_of_ne apart stored
      · exact Memory.State.AgreesAt.refl _ _

/-- **A ground byte array is a byte array.** A word that represents the ground byte array of the
bytes `bytes` (`GroundRepresents.byteArray`: `m_size` at 8 and byte `i` at `24 + i`), whose object
size fits in 64 bits, is a byte array of `bytes` (`byteArrayRep`). -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Global.GroundRepresents.byteArrayRep_holds
    {memory : Memory.State} {environment : Global.Environment} {word : Value} {bytes : List UInt8}
    (represents :
      Global.GroundRepresents memory environment word (.byteArray (bytes.map UInt8.toNat)))
    (fits : CertiLean.Source.Claim.arrayDataOffset + bytes.length < UInt64.size) :
    byteArrayRep.holds memory bytes word := by
  cases represents with
  | byteArray block _ _ _ _ _ size _ data =>
    refine ⟨block, rfl, fits, by rwa [List.length_map] at size, fun index byte got => ?_⟩
    obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp got
    have read := data index (by simpa using bound)
    rw [List.getElem_map] at read
    rw [show (Int.ofNat (CertiLean.Source.Claim.arrayDataOffset + index)) = 24 + (index : Int) by
      rw [Int.ofNat_eq_natCast]; unfold CertiLean.Source.Claim.arrayDataOffset; omega, read]
    have small : bytes[index].toNat < 2 ^ 32 :=
      Nat.lt_trans (UInt8.toNat_lt bytes[index]) (by decide)
    exact congrArg (some ∘ Value.int) (UInt32.toNat_inj.mp (by
      rw [UInt32.toNat_ofNat_of_lt' small, UInt8.toNat_toUInt32]))

/-- The C values of source arguments that are the scalar objects of `indices` are the boxed words
of `indices`. -/
theorem argumentsRelation_tagged {allocation : BlockAllocation} :
    ∀ {indices : List Nat} {targets : List Value},
      allocation.ArgumentsRelation (indices.map CertiLean.Runtime.Value.tagged) targets →
        targets = indices.map fun n => Value.long (taggedWord n)
  | [], _, related => by
    simp only [List.map_nil] at related
    cases related
    rfl
  | n :: indices, _, related => by
    simp only [List.map_cons] at related
    cases related with
    | cons head rest =>
      obtain ⟨representation, -⟩ := head
      cases representation with
      | tagged _ _ =>
        obtain rfl := argumentsRelation_tagged rest
        rfl

/-- **The external call step of a read of a byte array.** At every runtime that includes the
contract `Contract.byteArrayReadEntry symbol resultType indexCount read` of a read `read` of a
byte array (`ContractLayer.IncludesOf`; `Contract.byteArraySizeEntry` for `ByteArray.size`,
`Contract.byteArrayFgetEntry` for `ByteArray.get`), every source call on a byte array object of the
heap with the bytes `bytes` and on tagged indices `indices` below `2 ^ 63` at which `read bytes
indices` is the C value `value` when the bytes are as many as the size (`reads`), which keeps the
state and returns a result related to `value` at every allocation (with `resultTyped` of it), has
an `ExternalCallRunAt good` of the contract on the object and the indices, at every list of
parameter types and every invariant `good` of the world that gives the byte array tie (`tied`):
from every memory related to the state in a world of `good`, the runtime call returns `value`,
related to the result, in the same memory and the same world. -/
theorem byteArrayReadExternal_callRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {allocation state memory}, good allocation state memory →
      PayloadTie ByteArrayHeld allocation state memory)
    {symbol : String} {resultType : Clight.CType} {indexCount : Nat}
    {read : List UInt8 → List Nat → Option Value}
    (includes :
      ContractLayer.IncludesOf [Contract.byteArrayReadEntry symbol resultType indexCount read]
        runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity : Nat} {bytes : List UInt8}
    {indices : List Nat} {value : Value} {result : CertiLean.Runtime.Value}
    (found : state.heap a = some o) (payload : o.payload = .scalarArray 1 size capacity bytes)
    (small : ∀ n ∈ indices, n < Source.Model.bound)
    (reads : bytes.length = size → read bytes indices = some value)
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation result value)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.byteArrayReadEntry symbol resultType indexCount read).external parameterTypes
      resultTyped (.heap a :: indices.map CertiLean.Runtime.Value.tagged) state state result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid arguments _casted
  cases arguments with
  | cons pointer rest =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    obtain rfl := argumentsRelation_tagged rest
    have objectValid := relation.sourceWellFormed.validObjects a o found
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at objectValid
    exact ⟨_, value, memory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
      ⟨_, bytes, indices, rfl, tied tie a o found size capacity bytes payload, small,
        reads (objectValid.2.2.2.2.2.trans (Nat.one_mul size)), rfl⟩),
      BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
      relation, tie, related allocation, typed⟩

/-- **The external call step of `ByteArray.size`** (`lean_byte_array_size`): on a tied byte array
object of size below `2 ^ 63` the call returns the boxed size. `byteArrayReadExternal_callRunAt`
at no index. -/
theorem byteArraySizeExternal_callRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {allocation state memory}, good allocation state memory →
      PayloadTie ByteArrayHeld allocation state memory)
    (includes : ContractLayer.IncludesOf [Contract.byteArraySizeEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity : Nat} {bytes : List UInt8}
    (found : state.heap a = some o) (payload : o.payload = .scalarArray 1 size capacity bytes)
    (small : size < Source.Model.bound) (typed : resultTyped (.tagged size)) :
    ExternalCallRunAt good program runtime projectionIds Contract.byteArraySizeEntry.external
      parameterTypes resultTyped [.heap a] state state (.tagged size) :=
  byteArrayReadExternal_callRunAt (indices := []) (value := .long (taggedWord size)) tied includes
    found payload (fun _ member => absurd member List.not_mem_nil)
    (fun sized => by subst sized; exact Contract.byteArraySizeRead_of_lt small)
    (fun _ => ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small), trivial⟩)
    typed

/-- **The external call step of `ByteArray.get`** (`lean_byte_array_fget`): on a tied byte array
object and a tagged index below `2 ^ 63` at which the bytes hold `byte`, the call returns `byte`
as a `uint8_t`. `byteArrayReadExternal_callRunAt` at the one index. -/
theorem byteArrayFgetExternal_callRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {allocation state memory}, good allocation state memory →
      PayloadTie ByteArrayHeld allocation state memory)
    (includes : ContractLayer.IncludesOf [Contract.byteArrayFgetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity : Nat} {bytes : List UInt8} {n : Nat}
    {byte : UInt8}
    (found : state.heap a = some o) (payload : o.payload = .scalarArray 1 size capacity bytes)
    (small : n < Source.Model.bound) (got : bytes[n]? = some byte)
    (typed : resultTyped (.scalar (.uint8 byte))) :
    ExternalCallRunAt good program runtime projectionIds Contract.byteArrayFgetEntry.external
      parameterTypes resultTyped [.heap a, .tagged n] state state (.scalar (.uint8 byte)) :=
  byteArrayReadExternal_callRunAt (indices := [n]) (value := .int byte.toUInt32) tied includes
    found payload (fun _ member => (List.mem_singleton.mp member) ▸ small)
    (fun _ => by simp only [Contract.byteArrayByteRead, got, Option.map_some])
    (fun _ => ⟨.uint8 _, trivial⟩) typed

/-- **The external call step of `ByteArray.validateUTF8`** (`lean_string_validate_utf8`): on a
tied byte array object the call returns whether its bytes are valid UTF-8 as a `uint8_t`.
`byteArrayReadExternal_callRunAt` at no index. -/
theorem byteArrayValidateExternal_callRunAt {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {allocation state memory}, good allocation state memory →
      PayloadTie ByteArrayHeld allocation state memory)
    (includes : ContractLayer.IncludesOf [Contract.byteArrayValidateEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity : Nat} {bytes : List UInt8}
    (found : state.heap a = some o) (payload : o.payload = .scalarArray 1 size capacity bytes)
    (typed :
      resultTyped (.scalar (.uint8 (ByteArray.mk bytes.toArray).validateUTF8.toUInt8))) :
    ExternalCallRunAt good program runtime projectionIds Contract.byteArrayValidateEntry.external
      parameterTypes resultTyped [.heap a] state state
      (.scalar (.uint8 (ByteArray.mk bytes.toArray).validateUTF8.toUInt8)) :=
  byteArrayReadExternal_callRunAt (indices := [])
    (value := .int (ByteArray.mk bytes.toArray).validateUTF8.toUInt8.toUInt32) tied includes
    found payload (fun _ member => absurd member List.not_mem_nil) (fun _ => rfl)
    (fun _ => ⟨.uint8 _, trivial⟩) typed

/-- **The external call step of a read of two byte arrays.** At every runtime that includes the
contract `Contract.byteArrayPairEntry symbol resultType read` of a read `read` of two byte arrays
(`ContractLayer.IncludesOf`), every source call on two byte array objects of the heap with the bytes
`bytes` and `bytes'` at which `read bytes bytes'` is the C value `value` when the bytes are as many
as the sizes (`reads`), which keeps the state and returns a result related to `value` at every
allocation (with `resultTyped` of it), has an `ExternalCallRunAt good` of the contract on the two
objects, at every list of parameter types and every invariant `good` of the world that gives the
byte array tie (`tied`): the runtime call returns `value` in the same memory and the same world. -/
theorem byteArrayPairExternal_callRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {allocation state memory}, good allocation state memory →
      PayloadTie ByteArrayHeld allocation state memory)
    {symbol : String} {resultType : Clight.CType} {read : List UInt8 → List UInt8 → Option Value}
    (includes :
      ContractLayer.IncludesOf [Contract.byteArrayPairEntry symbol resultType read] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a b : CertiLean.Runtime.Address}
    {o o' : CertiLean.Runtime.HeapObject} {size capacity size' capacity' : Nat}
    {bytes bytes' : List UInt8} {value : Value} {result : CertiLean.Runtime.Value}
    (found : state.heap a = some o) (payload : o.payload = .scalarArray 1 size capacity bytes)
    (found' : state.heap b = some o')
    (payload' : o'.payload = .scalarArray 1 size' capacity' bytes')
    (reads : bytes.length = size → bytes'.length = size' → read bytes bytes' = some value)
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation result value)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.byteArrayPairEntry symbol resultType read).external parameterTypes resultTyped
      [.heap a, .heap b] state state result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid arguments _casted
  cases arguments with
  | cons pointer rest =>
    cases rest with
    | cons pointer' rest =>
      cases rest
      obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
      obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer'
      have objectValid := relation.sourceWellFormed.validObjects a o found
      have objectValid' := relation.sourceWellFormed.validObjects b o' found'
      rw [CertiLean.Runtime.HeapObject.Valid, payload] at objectValid
      rw [CertiLean.Runtime.HeapObject.Valid, payload'] at objectValid'
      exact ⟨_, value, memory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
        ⟨_, _, bytes, bytes', rfl, tied tie a o found size capacity bytes payload,
          tied tie b o' found' size' capacity' bytes' payload',
          reads (objectValid.2.2.2.2.2.trans (Nat.one_mul size))
            (objectValid'.2.2.2.2.2.trans (Nat.one_mul size')), rfl⟩),
        BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
        relation, tie, related allocation, typed⟩

/-- **The external call step of a Boolean test of two byte arrays** (`ByteArray.decEq`,
`lean_sarray_dec_eq`, at the equality; `ByteArray.decidableLT`, `lean_byte_array_dec_lt`, at `<`):
on two tied byte array objects the call returns the test of their bytes as a `uint8_t`.
`byteArrayPairExternal_callRunAt` at `Contract.byteArrayTestRead test`. -/
theorem byteArrayTestExternal_callRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {allocation state memory}, good allocation state memory →
      PayloadTie ByteArrayHeld allocation state memory)
    {symbol : String} {test : ByteArray → ByteArray → Bool}
    (includes :
      ContractLayer.IncludesOf
        [Contract.byteArrayPairEntry symbol ScalarClight.uint8Type
          (Contract.byteArrayTestRead test)]
        runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a b : CertiLean.Runtime.Address}
    {o o' : CertiLean.Runtime.HeapObject} {size capacity size' capacity' : Nat}
    {bytes bytes' : List UInt8}
    (found : state.heap a = some o) (payload : o.payload = .scalarArray 1 size capacity bytes)
    (found' : state.heap b = some o')
    (payload' : o'.payload = .scalarArray 1 size' capacity' bytes')
    (typed : resultTyped (.scalar (.uint8
      (test (ByteArray.mk bytes.toArray) (ByteArray.mk bytes'.toArray)).toUInt8))) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.byteArrayPairEntry symbol ScalarClight.uint8Type
        (Contract.byteArrayTestRead test)).external
      parameterTypes resultTyped [.heap a, .heap b] state state
      (.scalar (.uint8
        (test (ByteArray.mk bytes.toArray) (ByteArray.mk bytes'.toArray)).toUInt8)) :=
  byteArrayPairExternal_callRunAt tied includes found payload found' payload' (fun _ _ => rfl)
    (fun _ => ⟨.uint8 _, trivial⟩) typed

end CertiLean.Tactic.Certify.ByteArrayCall
