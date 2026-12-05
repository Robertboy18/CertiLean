/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ScalarArea

/-!
# `sset` and `uset` across the source heap

The source `sset` and `uset` steps replace one constructor object of the heap
(`State.replaceObject`, that is `Heap.insert`) by `HeapObject.withScalarBytes`
or `HeapObject.withUSizeField`; the generated setter call performs one
`Memory.assign` in the block the object's address maps to. This module shows
that both heap-wide relations survive the pair:

* `EmbeddedConstructorHeapRelation` (tag, object fields, reference count and
  header word of every constructor object; both updates keep the header,
  `withScalarBytes_header` and `withUSizeField_header`), by
  `EmbeddedConstructorHeapRelation.scalarSet` and `.usizeSet`;
* `EmbeddedConstructorScalarHeapRelation`, the `size_t` and scalar readback
  `ConstructorScalarRelation` of every constructor object, by
  `EmbeddedConstructorScalarHeapRelation.scalarSet` and `.usizeSet`.

The other objects keep their relations because their blocks differ from the
stored block: every allocated address lies below the embedding's frontier
(`heapBelow`), where the embedding is injective.

`ValueRelation.encode_storedBytes` supplies the `encoded` premise of the
scalar case: the target value of a source scalar of the setter's type encodes,
in the setter's chunk, to the scalar's little-endian stored bytes.
`EmbeddedConstructorScalarHeapRelation.ofScalarSet` and `.ofUSizeSet` state
the scalar-heap results from the source `ScalarSet` (little-endian) and
`USizeSet` steps themselves.

At the level of the generated-function state, a source `ScalarSet` or
`USizeSet` step with the setter's assignment keeps
`AllocationStateRelation` and `GeneratedFunctionStateRelation` at the same
world (`AllocationStateRelation.scalarSet`, `.usizeSet` and
`GeneratedFunctionStateRelation.scalarSet`, `.usizeSet`). These
relations carry `EmbeddedConstructorHeapRelation` only; the scalar readback
relation is not part of them, and `ScalarLocatedRecursive`
(Data/ScalarRecursive.lean) carries it beside them. It holds for the empty
heap of an entry state (`EmbeddedConstructorScalarHeapRelation.empty`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Correspondence

/-- `writeBytes` keeps the length of the byte list. -/
@[simp]
theorem length_writeBytes (bytes valueBytes : List UInt8) (start : Nat) :
    (writeBytes bytes start valueBytes).length = bytes.length := by
  simp [writeBytes]

/--
The source `uset` on a constructor object: its `size_t` fields become
`usizeFields.set index word`.
-/
theorem withUSizeField_payload
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (object : SourceHeapObject)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (index : Nat) (word : UInt64) :
    (object.withUSizeField index word).payload =
      .constructor objectFields (usizeFields.set index word) scalarBytes := by
  simp [LeanCodegen.Runtime.HeapObject.withUSizeField, payload]

/-- `HeapObject.withScalarBytes` keeps the header. -/
theorem withScalarBytes_header (object : SourceHeapObject) (offset : Nat)
    (bytes : List UInt8) :
    (object.withScalarBytes offset bytes).header = object.header := by
  unfold LeanCodegen.Runtime.HeapObject.withScalarBytes
  split <;> rfl

/-- `HeapObject.withUSizeField` keeps the header. -/
theorem withUSizeField_header (object : SourceHeapObject) (index : Nat)
    (word : UInt64) :
    (object.withUSizeField index word).header = object.header := by
  unfold LeanCodegen.Runtime.HeapObject.withUSizeField
  split <;> rfl

/--
`EmbeddedConstructorBlockRelation` reads only the lengths of the `size_t` and
scalar fields.
-/
theorem EmbeddedConstructorBlockRelation.ofLengths
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : LeanCodegen.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields usizeFields' : List UInt64}
    {scalarBytes scalarBytes' : List UInt8}
    {memory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (usizeLength : usizeFields'.length = usizeFields.length)
    (scalarLength : scalarBytes'.length = scalarBytes.length) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields' scalarBytes' memory block where
  toEmbeddedConstructorRelation := relation.toEmbeddedConstructorRelation
  headerRead := by
    rw [usizeLength, scalarLength]
    exact relation.headerRead

/-- Transport `ConstructorScalarRelation` between memories that agree at the block. -/
theorem ConstructorScalarRelation.ofAgreesAt
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      ConstructorScalarRelation objectFields usizeFields scalarBytes
        earlierMemory block)
    (agreement : earlierMemory.AgreesAt laterMemory block) :
    ConstructorScalarRelation objectFields usizeFields scalarBytes laterMemory
      block where
  usizeRead index word field := by
    rw [← agreement.load]
    exact relation.usizeRead index word field
  scalarRead index byte field := by
    rw [← agreement.load]
    exact relation.scalarRead index byte field

/--
Every source constructor object has its `size_t` and scalar area related
(`ConstructorScalarRelation`) in the block its address maps to.
-/
def EmbeddedConstructorScalarHeapRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext)
    (sourceHeap : LeanCodegen.Runtime.Heap)
    (memory : Memory.State) : Prop :=
  ∀ address object objectFields usizeFields scalarBytes,
    sourceHeap address = some object →
      object.payload =
        .constructor objectFields usizeFields scalarBytes →
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory
        (embedding address)

namespace EmbeddedConstructorScalarHeapRelation

/--
`EmbeddedConstructorScalarHeapRelation` survives a world extension and a
memory transition that preserves the existing blocks, for a heap allocated
below the earlier world's source frontier whose blocks are valid before the
transition.
-/
theorem transport
    {allocation laterAllocation : BlockAllocation}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {memory laterMemory : Memory.State}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceHeap memory)
    (heapBelow :
      ∀ address object, sourceHeap address = some object →
        address < allocation.sourceNext)
    (valid :
      ∀ address object, sourceHeap address = some object →
        memory.validBlock (allocation.embedding address))
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory) :
    EmbeddedConstructorScalarHeapRelation laterAllocation.embedding sourceHeap
      laterMemory := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  rw [extension.toBlock_eq (heapBelow address object lookup)]
  exact
    (scalarHeap address object objectFields usizeFields scalarBytes lookup
        payload).ofAgreesAt
      (preservation.agrees _ (valid address object lookup))

/--
An assignment into a block that no source heap object maps to keeps
`EmbeddedConstructorScalarHeapRelation`.
-/
theorem assignOther
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {memory assigned : Memory.State}
    {block : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation embedding sourceHeap memory)
    (different :
      ∀ address object, sourceHeap address = some object →
        embedding address ≠ block)
    (assignment :
      Memory.assign composites type memory block offset bitfield value
        assigned) :
    EmbeddedConstructorScalarHeapRelation embedding sourceHeap assigned := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  exact
    (scalarHeap address object objectFields usizeFields scalarBytes lookup
        payload).ofAgreesAt
      (Memory.assignLocation_agreesAt_of_ne
        (different address object lookup) assignment)

/--
A source state related by `AllocationStateRelation` with the local blocks
reserved: a call that preserves the existing blocks, followed by an
assignment into a local block, keeps `EmbeddedConstructorScalarHeapRelation`
of the source heap in every extension of the world.
-/
theorem callAssignLocal
    {ids : ProjectionHeaderClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation laterAllocation : BlockAllocation}
    {source : LeanCodegen.Runtime.State}
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {memory callMemory assigned : Memory.State}
    {block : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory)
    (relation : AllocationStateRelation ids (LocalBlock locals) allocation source memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks callMemory)
    (destinationLocal : LocalBlock locals block)
    (assignment :
      Memory.assign composites type callMemory block offset bitfield value
        assigned) :
    EmbeddedConstructorScalarHeapRelation laterAllocation.embedding source.heap
      assigned :=
  (EmbeddedConstructorScalarHeapRelation.transport scalarHeap
      (fun _ _ lookup => relation.heapAddressBelow lookup)
      (fun _ _ lookup => relation.heapBlockValid lookup) extension
      preservation).assignOther
    (by
      intro address object lookup same
      apply relation.heapBlock_not_reserved lookup
      rw [← extension.toBlock_eq (relation.heapAddressBelow lookup), same]
      exact destinationLocal)
    assignment

/--
Freeing the local blocks of a generated function keeps
`EmbeddedConstructorScalarHeapRelation` of a source state related by
`AllocationStateRelation` with the local blocks reserved.
-/
theorem freeLocals
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source : LeanCodegen.Runtime.State}
    {memory freed : Memory.State}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory)
    (relation : AllocationStateRelation ids (LocalBlock locals) allocation source memory)
    (freeLocals :
      memory.freeList (Concrete.blocksOfLocals composites locals) =
        some freed) :
    EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap freed := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  apply
    (scalarHeap address object objectFields usizeFields scalarBytes lookup
        payload).ofAgreesAt
  apply Memory.State.freeList_agreesAt_of_blocks_ne _ freeLocals
  intro range member same
  apply relation.heapBlock_not_reserved lookup
  rw [same]
  exact localBlock_of_mem_blocksOfLocals member

/--
The empty source heap holds no constructor object, so every memory satisfies
`EmbeddedConstructorScalarHeapRelation` for it.
-/
theorem empty
    {sourceNext : SourceAddress}
    {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext)
    (memory : Memory.State) :
    EmbeddedConstructorScalarHeapRelation embedding
      LeanCodegen.Runtime.Heap.empty memory := by
  intro address object objectFields usizeFields scalarBytes lookup
  cases lookup

end EmbeddedConstructorScalarHeapRelation

/--
Two allocated source addresses below the embedding's frontier map to the same
block only if they are equal.
-/
theorem BlockEmbedding.ne_of_heapBelow
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    (heapBelow :
      ∀ address object, sourceHeap address = some object →
        address < sourceNext)
    {address other : SourceAddress}
    {object otherObject : SourceHeapObject}
    (lookup : sourceHeap address = some object)
    (otherLookup : sourceHeap other = some otherObject)
    (different : other ≠ address) :
    embedding other ≠ embedding address := fun same =>
  different
    (embedding.injective_below (heapBelow _ _ otherLookup)
      (heapBelow _ _ lookup) same)

namespace EmbeddedConstructorHeapRelation

/--
`sset`: replacing the object at `address` by `object.withScalarBytes start
valueBytes` in the source heap and assigning the scalar at byte
`8 * (n + u) + start` of its block keep `EmbeddedConstructorHeapRelation`.
-/
theorem scalarSet
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {address : SourceAddress}
    {object : SourceHeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes valueBytes : List UInt8}
    {composites : CompositeEnvironment}
    {type : ScalarFieldType}
    {memory assigned : Memory.State}
    {start : Nat}
    {value : Value}
    (heapRelation :
      EmbeddedConstructorHeapRelation ids embedding sourceHeap memory)
    (heapBelow :
      ∀ other otherObject, sourceHeap other = some otherObject →
        other < sourceNext)
    (lookup : sourceHeap address = some object)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (bound : start + valueBytes.length ≤ scalarBytes.length)
    (offsetFit :
      8 * (objectFields.length + usizeFields.length) + start < UInt32.size)
    (assignment :
      Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory
        (embedding address)
        (ScalarSetRuntimeLayer.scalarOffset
          (8 * (objectFields.length + usizeFields.length) + start))
        .full value assigned) :
    EmbeddedConstructorHeapRelation ids embedding
      (sourceHeap.insert address (object.withScalarBytes start valueBytes))
      assigned := by
  have stored :=
    ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment
  intro other otherObject otherFields otherUsize otherBytes otherLookup
    otherPayload
  by_cases same : other = address
  · subst same
    rw [LeanCodegen.Runtime.Heap.insert_self] at otherLookup
    cases otherLookup
    rw [withScalarBytes_payload object payload bound] at otherPayload
    cases otherPayload
    rw [withScalarBytes_header]
    exact
      ((heapRelation other object objectFields usizeFields scalarBytes lookup
          payload).scalarAssignment offsetFit (by omega) assignment).ofLengths
        rfl (length_writeBytes _ _ _)
  · rw [LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
    exact
      (heapRelation other otherObject otherFields otherUsize otherBytes
          otherLookup otherPayload).ofAgreesAt
        (Memory.State.nextBlock_store stored)
        (Memory.State.store_agreesAt_of_ne
          (BlockEmbedding.ne_of_heapBelow heapBelow lookup otherLookup same)
          stored)

/--
`uset`: replacing the object at `address` by `object.withUSizeField index
word` in the source heap and assigning `word` to the `size_t` slot
`n + index` of its block keep `EmbeddedConstructorHeapRelation`.
-/
theorem usizeSet
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {address : SourceAddress}
    {object : SourceHeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {memory assigned : Memory.State}
    {index : Nat}
    {word : UInt64}
    (heapRelation :
      EmbeddedConstructorHeapRelation ids embedding sourceHeap memory)
    (heapBelow :
      ∀ other otherObject, sourceHeap other = some otherObject →
        other < sourceNext)
    (lookup : sourceHeap address = some object)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (indexFit : objectFields.length + index < UInt32.size)
    (assignment :
      Memory.assign composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory (embedding address)
        (Layout.constructorObjectFieldOffset (objectFields.length + index))
        .full (.long word) assigned) :
    EmbeddedConstructorHeapRelation ids embedding
      (sourceHeap.insert address (object.withUSizeField index word))
      assigned := by
  have stored :=
    ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment
  intro other otherObject otherFields otherUsize otherBytes otherLookup
    otherPayload
  by_cases same : other = address
  · subst same
    rw [LeanCodegen.Runtime.Heap.insert_self] at otherLookup
    cases otherLookup
    rw [withUSizeField_payload object payload] at otherPayload
    cases otherPayload
    rw [withUSizeField_header]
    exact
      ((heapRelation other object objectFields usizeFields scalarBytes lookup
          payload).usizeAssignment indexFit (by omega) assignment).ofLengths
        (List.length_set ..) rfl
  · rw [LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
    exact
      (heapRelation other otherObject otherFields otherUsize otherBytes
          otherLookup otherPayload).ofAgreesAt
        (Memory.State.nextBlock_store stored)
        (Memory.State.store_agreesAt_of_ne
          (BlockEmbedding.ne_of_heapBelow heapBelow lookup otherLookup same)
          stored)

end EmbeddedConstructorHeapRelation

namespace EmbeddedConstructorScalarHeapRelation

/--
`sset`: replacing the object at `address` by `object.withScalarBytes start
valueBytes` in the source heap and assigning a value whose encoding is
`valueBytes` at byte `8 * (n + u) + start` of its block keep
`EmbeddedConstructorScalarHeapRelation`.
-/
theorem scalarSet
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {address : SourceAddress}
    {object : SourceHeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes valueBytes : List UInt8}
    {composites : CompositeEnvironment}
    {type : ScalarFieldType}
    {memory assigned : Memory.State}
    {start : Nat}
    {value : Value}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation embedding sourceHeap memory)
    (heapBelow :
      ∀ other otherObject, sourceHeap other = some otherObject →
        other < sourceNext)
    (lookup : sourceHeap address = some object)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (bound : start + valueBytes.length ≤ scalarBytes.length)
    (offsetFit :
      8 * (objectFields.length + usizeFields.length) + start < UInt32.size)
    (encoded :
      Memory.encode (ScalarSetRuntimeLayer.valueChunk type) value =
        Memory.injectBytes valueBytes)
    (assignment :
      Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory
        (embedding address)
        (ScalarSetRuntimeLayer.scalarOffset
          (8 * (objectFields.length + usizeFields.length) + start))
        .full value assigned) :
    EmbeddedConstructorScalarHeapRelation embedding
      (sourceHeap.insert address (object.withScalarBytes start valueBytes))
      assigned := by
  have stored :=
    ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment
  intro other otherObject otherFields otherUsize otherBytes otherLookup
    otherPayload
  by_cases same : other = address
  · subst same
    rw [LeanCodegen.Runtime.Heap.insert_self] at otherLookup
    cases otherLookup
    rw [withScalarBytes_payload object payload bound] at otherPayload
    cases otherPayload
    exact
      (scalarHeap other object objectFields usizeFields scalarBytes lookup
          payload).scalarAssignment offsetFit encoded assignment
  · rw [LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
    exact
      (scalarHeap other otherObject otherFields otherUsize otherBytes
          otherLookup otherPayload).ofAgreesAt
        (Memory.State.store_agreesAt_of_ne
          (BlockEmbedding.ne_of_heapBelow heapBelow lookup otherLookup same)
          stored)

/--
`uset`: replacing the object at `address` by `object.withUSizeField index
word` in the source heap and assigning `word` to the `size_t` slot
`n + index` of its block keep `EmbeddedConstructorScalarHeapRelation`.
-/
theorem usizeSet
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {address : SourceAddress}
    {object : SourceHeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {memory assigned : Memory.State}
    {index : Nat}
    {word : UInt64}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation embedding sourceHeap memory)
    (heapBelow :
      ∀ other otherObject, sourceHeap other = some otherObject →
        other < sourceNext)
    (lookup : sourceHeap address = some object)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (inside : index < usizeFields.length)
    (indexFit : objectFields.length + index < UInt32.size)
    (assignment :
      Memory.assign composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory (embedding address)
        (Layout.constructorObjectFieldOffset (objectFields.length + index))
        .full (.long word) assigned) :
    EmbeddedConstructorScalarHeapRelation embedding
      (sourceHeap.insert address (object.withUSizeField index word))
      assigned := by
  have stored :=
    ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment
  intro other otherObject otherFields otherUsize otherBytes otherLookup
    otherPayload
  by_cases same : other = address
  · subst same
    rw [LeanCodegen.Runtime.Heap.insert_self] at otherLookup
    cases otherLookup
    rw [withUSizeField_payload object payload] at otherPayload
    cases otherPayload
    exact
      (scalarHeap other object objectFields usizeFields scalarBytes lookup
          payload).usizeAssignment inside indexFit assignment
  · rw [LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
    exact
      (scalarHeap other otherObject otherFields otherUsize otherBytes
          otherLookup otherPayload).ofAgreesAt
        (Memory.State.store_agreesAt_of_ne
          (BlockEmbedding.ne_of_heapBelow heapBelow lookup otherLookup same)
          stored)

end EmbeddedConstructorScalarHeapRelation

open Lean.Compiler.LCNF in
/--
The target value of a source scalar of the setter's type encodes, in the
setter's chunk, to the scalar's little-endian stored bytes.
-/
theorem ValueRelation.encode_storedBytes
    {blocks : SourceAddress → Block}
    {scalar : SourceScalar}
    {target : Value}
    {type : ScalarFieldType}
    {bytes : List UInt8}
    (relation : ValueRelation blocks (.scalar scalar) target)
    (typed : scalar.impureType = type.supported.expr)
    (stored : scalar.storedBytes? .little = some bytes) :
    Memory.encode (ScalarSetRuntimeLayer.valueChunk type) target =
      Memory.injectBytes bytes := by
  have bytes8 (value : UInt8) : Memory.bytesOfNat 1 value.toNat = [value] := by
    simpa using Memory.bytesOfNat_uint8 value
  have bytes16 (value : UInt16) :
      Memory.bytesOfNat 2 value.toNat = [value.toUInt8, (value >>> 8).toUInt8] := by
    simpa using Memory.bytesOfNat_uint16 value
  cases relation <;> cases type <;>
    simp [LeanCodegen.Runtime.Scalar.impureType, ScalarFieldType.supported,
      SupportedType.expr, ImpureType.float, ImpureType.float32, ImpureType.uint8,
      ImpureType.uint16, ImpureType.uint32, ImpureType.uint64, ImpureType.usize] at typed <;>
    simp [LeanCodegen.Runtime.Scalar.storedBytes?,
      LeanCodegen.Runtime.Scalar.storedBytesLE?] at stored <;>
    subst bytes <;>
    simp [ScalarSetRuntimeLayer.valueChunk, Memory.encode, bytes8, bytes16,
      Memory.bytesOfNat_uint32, Memory.bytesOfNat_uint64]

namespace EmbeddedConstructorScalarHeapRelation

/--
A little-endian source `sset` of `.scalar scalar` on the object at `address`,
whose emitted setter type is `fieldType` and whose value the target value
`target` represents, together with the setter's assignment of `target` at
byte `8 * wordIndex + start` past the header of the object's block, keeps
`EmbeddedConstructorScalarHeapRelation`.
-/
theorem ofScalarSet
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {blocks : SourceAddress → Block}
    {source source' : LeanCodegen.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {wordIndex start : Nat}
    {scalar : SourceScalar}
    {type : Lean.Expr}
    {composites : CompositeEnvironment}
    {fieldType : ScalarFieldType}
    {target : Value}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (heapBelow :
      ∀ other otherObject, source.heap other = some otherObject →
        other < sourceNext)
    (sourceSet :
      LeanCodegen.Runtime.ScalarSet .little (.heap address) wordIndex start
        (.scalar scalar) type source source')
    (typed : fieldType.supported.expr = type)
    (relation : ValueRelation blocks (.scalar scalar) target)
    (offsetFit : 8 * wordIndex + start < UInt32.size)
    (assignment :
      Memory.assign composites (ScalarSetHeaderClight.clightValueType fieldType)
        memory (embedding address)
        (ScalarSetRuntimeLayer.scalarOffset (8 * wordIndex + start)) .full
        target assigned) :
    EmbeddedConstructorScalarHeapRelation embedding source'.heap assigned := by
  cases sourceSet with
  | constructor lookup payload index typeMatch stored bound =>
    subst index
    exact
      scalarHeap.scalarSet heapBelow lookup payload bound offsetFit
        (relation.encode_storedBytes (by rw [typed]; exact typeMatch) stored)
        assignment

/--
A source `uset` of `word` at word `index` of the object at `address`,
together with the setter's assignment of `.long word` at that word of the
object's block, keeps `EmbeddedConstructorScalarHeapRelation`.
-/
theorem ofUSizeSet
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {source source' : LeanCodegen.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {word : UInt64}
    {composites : CompositeEnvironment}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (heapBelow :
      ∀ other otherObject, source.heap other = some otherObject →
        other < sourceNext)
    (sourceSet :
      LeanCodegen.Runtime.USizeSet (.heap address) index (.scalar (.usize word))
        source source')
    (indexFit : index < UInt32.size)
    (assignment :
      Memory.assign composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory (embedding address)
        (Layout.constructorObjectFieldOffset index) .full (.long word)
        assigned) :
    EmbeddedConstructorScalarHeapRelation embedding source'.heap assigned := by
  cases sourceSet with
  | constructor lookup payload base inside =>
    obtain ⟨relative, rfl⟩ := Nat.exists_eq_add_of_le base
    rw [Nat.add_sub_cancel_left] at inside ⊢
    exact
      scalarHeap.usizeSet heapBelow lookup payload inside indexFit assignment

end EmbeddedConstructorScalarHeapRelation

namespace AllocationStateRelation

/--
A source `sset` on the object at `address`, together with the setter's
assignment at byte `8 * wordIndex + start` past the header of the object's
block, keeps the world state relation at the same world.
-/
theorem scalarSet
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory assigned : Memory.State}
    {byteOrder : LeanCodegen.Runtime.ByteOrder}
    {address : SourceAddress}
    {wordIndex start : Nat}
    {value : SourceValue}
    {type : Lean.Expr}
    {composites : CompositeEnvironment}
    {fieldType : ScalarFieldType}
    {target : Value}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (sourceSet :
      LeanCodegen.Runtime.ScalarSet byteOrder (.heap address) wordIndex start
        value type source source')
    (offsetFit : 8 * wordIndex + start < UInt32.size)
    (assignment :
      Memory.assign composites (ScalarSetHeaderClight.clightValueType fieldType)
        memory (allocation.embedding address)
        (ScalarSetRuntimeLayer.scalarOffset (8 * wordIndex + start)) .full
        target assigned) :
    AllocationStateRelation ids reserved allocation source' assigned := by
  have wellFormed := sourceSet.preserves_wellFormed relation.sourceWellFormed
  cases sourceSet with
  | constructor lookup payload index _ _ bound =>
    subst index
    exact {
      sourceNext_eq := relation.sourceNext_eq
      targetNext_eq := by
        rw [Memory.State.nextBlock_store
          (ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment)]
        exact relation.targetNext_eq
      sourceWellFormed := wellFormed
      avoidsReserved := relation.avoidsReserved
      constructors :=
        relation.constructors.scalarSet
          (fun _ _ otherLookup => relation.heapAddressBelow otherLookup)
          lookup payload bound offsetFit assignment }

/--
A source `uset` of `word` at word `index` of the object at `address`,
together with the setter's assignment of `.long word` at that word of the
object's block, keeps the world state relation at the same world.
-/
theorem usizeSet
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {word : UInt64}
    {composites : CompositeEnvironment}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (sourceSet :
      LeanCodegen.Runtime.USizeSet (.heap address) index (.scalar (.usize word))
        source source')
    (indexFit : index < UInt32.size)
    (assignment :
      Memory.assign composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory (allocation.embedding address)
        (Layout.constructorObjectFieldOffset index) .full (.long word)
        assigned) :
    AllocationStateRelation ids reserved allocation source' assigned := by
  have wellFormed := sourceSet.preserves_wellFormed relation.sourceWellFormed
  cases sourceSet with
  | constructor lookup payload base _ =>
    obtain ⟨relative, rfl⟩ := Nat.exists_eq_add_of_le base
    rw [Nat.add_sub_cancel_left] at wellFormed ⊢
    exact {
      sourceNext_eq := relation.sourceNext_eq
      targetNext_eq := by
        rw [Memory.State.nextBlock_store
          (ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment)]
        exact relation.targetNext_eq
      sourceWellFormed := wellFormed
      avoidsReserved := relation.avoidsReserved
      constructors :=
        relation.constructors.usizeSet
          (fun _ _ otherLookup => relation.heapAddressBelow otherLookup)
          lookup payload indexFit assignment }

end AllocationStateRelation

namespace GeneratedFunctionStateRelation

/--
A source `sset` on the object at `address`, together with the setter's
assignment at byte `8 * wordIndex + start` past the header of the object's
block, keeps the generated-function state relation at the same world.
-/
theorem scalarSet
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory assigned : Memory.State}
    {byteOrder : LeanCodegen.Runtime.ByteOrder}
    {address : SourceAddress}
    {wordIndex start : Nat}
    {value : SourceValue}
    {type : Lean.Expr}
    {fieldType : ScalarFieldType}
    {target : Value}
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation
        source memory)
    (sourceSet :
      LeanCodegen.Runtime.ScalarSet byteOrder (.heap address) wordIndex start
        value type source source')
    (offsetFit : 8 * wordIndex + start < UInt32.size)
    (assignment :
      Memory.assign program.composites
        (ScalarSetHeaderClight.clightValueType fieldType) memory
        (allocation.embedding address)
        (ScalarSetRuntimeLayer.scalarOffset (8 * wordIndex + start)) .full
        target assigned) :
    GeneratedFunctionStateRelation ids program.composites locals allocation
      source' assigned where
  runtime := relation.runtime.scalarSet sourceSet offsetFit assignment
  callerLocals := relation.callerLocals.assign assignment

/--
A source `uset` of `word` at word `index` of the object at `address`,
together with the setter's assignment of `.long word` at that word of the
object's block, keeps the generated-function state relation at the same
world.
-/
theorem usizeSet
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {word : UInt64}
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation
        source memory)
    (sourceSet :
      LeanCodegen.Runtime.USizeSet (.heap address) index (.scalar (.usize word))
        source source')
    (indexFit : index < UInt32.size)
    (assignment :
      Memory.assign program.composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory (allocation.embedding address)
        (Layout.constructorObjectFieldOffset index) .full (.long word)
        assigned) :
    GeneratedFunctionStateRelation ids program.composites locals allocation
      source' assigned where
  runtime := relation.runtime.usizeSet sourceSet indexFit assignment
  callerLocals := relation.callerLocals.assign assignment

end GeneratedFunctionStateRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
