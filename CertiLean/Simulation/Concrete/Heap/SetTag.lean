/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Call.Field
import CertiLean.Simulation.Concrete.Data.ScalarHeap
import CertiLean.Simulation.Concrete.Heap.Delete
import CertiLean.Simulation.Concrete.IsScalar
import CertiLean.Simulation.Concrete.Let.Edge
import CertiLean.Simulation.Concrete.Main.DecRef

/-!
# `lean_ctor_set_tag` calls of the scalar-setter layer

The step of a tag update `setTag x i; next`, as `LCNF.EmitC` emits it: the void call
`lean_ctor_set_tag(x, i)` of the runtime header followed by the statements of `next`, under any
runtime that includes the scalar-setter layer (`ScalarSetRuntimeLayer.Includes`), whose rule
`Call.setTag` assigns `i` to the 8-bit `m_tag` bitfield (bits 24 to 31) of the header word at
byte 4 of the object's block:

* `Memory.insertBitfield_insertBitfield` and `packedConstructorHeader_insertTag`: a second write
  of a bitfield replaces the first, so the assignment turns the packed header word of any tag into
  the one of tag `i`;
* `emittedTagCast` and `natLiteralUInt8CastAvailable`: the emitted natural literal converts to the
  `uint8_t` formal type, to `.int (UInt32.ofNat i)` for `i < 256`;
* `tagAssignment_iff`: the bitfield assignment is a load of the header word and one 32-bit store
  at byte 4; `dereferenceLocation_store_int32_before`: such a store keeps every location at or
  past its end;
* `EmbeddedConstructorHeapRelation.replace_store` and
  `AllocationStateRelation.replaceObject_store`: the relations hold after the replacement of one
  source object and one store into its block, when the stored block represents the replacement;
* `EmbeddedConstructorBlockRelation.setTag`, `AllocationStateRelation.setTag` and
  `GeneratedFunctionStateRelation.setTag`: the relations hold after a source `SetTag` and the
  assignment;
* `EmbeddedConstructorScalarHeapRelation.setTag`: the scalar heap relation holds after a source
  `SetTag` and the assignment of the tag bits;
* `GeneratedFunctionStateRelation.exists_setTagCall`: the call against every source `SetTag` of a
  tag at most `RuntimeLimits.lean64.maxCtorTag`, from a memory with `CountsReady`;
* `BasicBlockEmissionReady.setTag`: the emitted block is the call of the prototyped designator of
  `lean_ctor_set_tag` on the local of `x` and the literal of `i`, before the statements of `next`;
* `LocatedEntryRelation.countedSetTagRecursive`: the step under the entry premises `CountsReady`, a
  fact and one further premise `extra` that every source `SetTag` with the external call carries
  over, at every result relation, headroom, frame and pair of facts; at `extra := True`,
  `countedOfTrueStep` makes it a step of `CountedLocatedRecursiveWith`.

All results are operational refinement statements for every program (claim level (1)).
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- Writing a bitfield twice at the same position and width keeps the second value. -/
theorem insertBitfield_insertBitfield (position width : Int) (carrier first second : UInt32) :
    insertBitfield position width (insertBitfield position width carrier first) second =
      insertBitfield position width carrier second := by
  apply UInt32.toBitVec_inj.mp
  simp only [insertBitfield, UInt32.toBitVec_ofBitVec, FixedWidth.bitOr, FixedWidth.bitAnd,
    FixedWidth.bitNot, FixedWidth.shiftLeft, FixedWidth.zeroExtend]
  ext index indexFits
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft]
  by_cases below : index < position.toNat
  · simp [below]
  · have offsetFits : index - position.toNat < 32 := by omega
    by_cases inside : index - position.toNat < width.toNat
    · have maskBit :
          (BitVec.ofNat 32 (2 ^ width.toNat - 1))[index - position.toNat] = true := by
        rw [← BitVec.getLsbD_eq_getElem offsetFits, BitVec.getLsbD_ofNat,
          Nat.testBit_two_pow_sub_one]
        simp [inside, offsetFits]
      simp [below, maskBit]
    · have maskBit :
          (BitVec.ofNat 32 (2 ^ width.toNat - 1))[index - position.toNat] = false := by
        rw [← BitVec.getLsbD_eq_getElem offsetFits, BitVec.getLsbD_ofNat,
          Nat.testBit_two_pow_sub_one]
        simp [inside]
      simp [below, maskBit, inside]

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- Writing `tag'` to the `m_tag` bitfield (bits 24 to 31) of the packed header word of tag `tag`
gives the packed header word of tag `tag'`, with the same `m_other` and size fields. -/
theorem packedConstructorHeader_insertTag (tag tag' objectFields : Nat) (blockBytes : Int) :
    Memory.insertBitfield 24 8 (packedConstructorHeader tag objectFields blockBytes)
        (UInt32.ofNat tag') =
      packedConstructorHeader tag' objectFields blockBytes := by
  simp only [packedConstructorHeader, setHeaderTagOther, Memory.insertBitfield_insertBitfield]

/-- The emitted literal of a tag below 256 converts to `uint8_t` as `.int (UInt32.ofNat tag)`. -/
theorem emittedTagCast (program : CheckedProgram) (runtime : Runtime.Interface) {tag : Nat}
    (fit : tag < 256) (memory : Memory.State) :
    (clightModel program runtime).cast
        (emittedNatLiteralValue (clightModel program runtime) LP64ClightContext.context tag)
        (emittedNatLiteralClightExpr LP64ClightContext.context tag).typeOf
        RuntimeHeaderClight.uint8Type memory =
      some (.int (UInt32.ofNat tag)) := by
  have fit63 : tag < 2 ^ 63 := by omega
  have intFit : tag < 2 ^ 31 := by omega
  rw [emittedNatLiteralValue_lp64 _ _ tag rfl fit63,
    emittedNatLiteralClightExpr_lp64 _ tag rfl fit63]
  simp only [intFit, ↓reduceIte, Clight.Expr.typeOf]
  exact IsScalarRuntimeLayer.cast_tag_uint8 program runtime memory
    (by rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_trans fit (by decide))]; exact fit)

/-- Every emitted natural literal converts to `uint8_t` (`NatLiteralUInt8CastAvailable`) in the
LP64 Clight model of every program and runtime. -/
theorem natLiteralUInt8CastAvailable (program : CheckedProgram) (runtime : Runtime.Interface) :
    SetTagExecution.NatLiteralUInt8CastAvailable (clightModel program runtime)
      LP64ClightContext.context := by
  intro tag memory
  by_cases fit : tag < 2 ^ 63
  · rw [emittedNatLiteralValue_lp64 _ _ tag rfl fit,
      emittedNatLiteralClightExpr_lp64 _ tag rfl fit]
    by_cases intFit : tag < 2 ^ 31 <;>
      simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.cast, classifyCast,
        RuntimeHeaderClight.uint8Type, ToClight.intType]
  · rw [emittedNatLiteralValue_lp64_overflow _ _ tag rfl fit,
      emittedNatLiteralClightExpr_lp64_overflow _ tag rfl fit]
    simp [Clight.Expr.typeOf, clightModel, Scalar.cast, classifyCast,
      RuntimeHeaderClight.uint8Type, ToClight.intType]

/--
A 32-bit store at byte `start` of `block` leaves every dereference of `block` at a byte offset of
at least `start + 4` unchanged.
-/
theorem dereferenceLocation_store_int32_before
    {memory stored : Memory.State}
    {block : Block}
    {start : Int}
    {value : Value}
    (storedEquation : memory.store .int32 block start value = some stored)
    {offset : Offset}
    (beyond : start + 4 ≤ Int.ofNat offset.toNat)
    (type : Clight.CType)
    (bitfield : Bitfield) :
    Memory.dereferenceLocation type stored block offset bitfield =
      Memory.dereferenceLocation type memory block offset bitfield := by
  have loads :
      ∀ chunk,
        stored.load chunk block (Int.ofNat offset.toNat) =
          memory.load chunk block (Int.ofNat offset.toNat) := by
    intro chunk
    apply Memory.State.load_store_other_same_block storedEquation
    left
    have size : Memory.chunkSize .int32 = 4 := rfl
    rw [size]
    exact beyond
  cases bitfield with
  | full =>
      cases accessEquation : accessMode type with
      | byValue chunk =>
          simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq, accessEquation, loads]
      | byReference => simp only [Memory.dereferenceLocation, accessEquation]
      | byCopy => simp only [Memory.dereferenceLocation, accessEquation]
      | byNothing => simp only [Memory.dereferenceLocation, accessEquation]
  | bits size signedness position width =>
      cases type with
      | int valueSize valueSignedness attributes =>
          simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq]
          rw [loads]
      | _ => rfl

/-- The assignment of `tag` to the `m_tag` bitfield of the header word of `block` is a load of the
header word `carrier` at byte 4 followed by the store of `insertBitfield 24 8 carrier tag` there. -/
theorem tagAssignment_iff
    {composites : CompositeEnvironment}
    {memory assigned : Memory.State}
    {block : Block}
    {tag : UInt32} :
    Memory.assign composites ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag) assigned ↔
      ∃ carrier,
        memory.load .int32 block 4 = some (.int carrier) ∧
          memory.store .int32 block 4 (.int (Memory.insertBitfield 24 8 carrier tag)) =
            some assigned := by
  have packedOffset : Int.ofNat (Offset.ofInt 4).toNat = 4 := by
    apply Offset.intOfNat_toNat_ofInt <;> decide
  have rangeValid : Memory.bitfieldRangeValid .i32 24 8 = true := by decide
  have valueSignedness : Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by decide
  unfold Memory.assign
  simp only [Memory.assignLocation, Memory.State.loadPointer_eq, Memory.State.storePointer_eq,
    ProjectionHeaderClight.signedIntType, rangeValid, valueSignedness, Memory.bitfieldCarrierChunk,
    Layout.packedHeaderOffset, packedOffset, decide_true, Bool.and_self, ↓reduceIte]
  constructor
  · intro assignment
    cases loaded : memory.load .int32 block 4 with
    | none => simp [loaded] at assignment
    | some loadedValue =>
        cases loadedValue with
        | int carrier =>
            simp only [loaded] at assignment
            exact ⟨carrier, rfl, assignment⟩
        | _ => simp [loaded] at assignment
  · rintro ⟨carrier, loaded, stored⟩
    simp only [loaded]
    exact stored

namespace EmbeddedConstructorBlockRelation

/-- The block relation of a constructor with fewer than 256 object fields holds of the header with
tag `tag < 256` after the assignment of `tag` to the block's `m_tag` bitfield: the header word
becomes the packed word of `tag`, and the count word and the fields past the header word are
unchanged. -/
theorem setTag
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {memory assigned : Memory.State}
    {block : Block}
    {tag : Nat}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields usizeFields scalarBytes
        memory block)
    (fieldsBound : objectFields.length < 256)
    (tagFits : tag < 256)
    (assignment :
      Memory.assign composites ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag))
        assigned) :
    EmbeddedConstructorBlockRelation ids embedding { header with tag } objectFields usizeFields
      scalarBytes assigned block := by
  obtain ⟨carrier, loaded, stored⟩ := tagAssignment_iff.mp assignment
  rw [relation.headerRead.headerWordRead] at loaded
  cases loaded
  rw [packedConstructorHeader_insertTag] at stored
  have headerWordRead :
      assigned.load .int32 block 4 =
        some
          (.int
            (packedConstructorHeader tag header.other
              (constructorBlockBytes objectFields.length usizeFields.length
                scalarBytes.length))) := by
    rw [Memory.State.load_store_same stored,
      Memory.decode_encode_of_canonical (type := .int .i32 .unsigned Clight.noAttr)
        (value := .int _) rfl (by simp [Scalar.CanonicalFor, Word32.cast])]
  obtain ⟨rc, rcRead, encodes⟩ := relation.headerRead.rcRead
  exact {
    layout := {
      validBlock := by
        rw [Memory.State.validBlock, Memory.State.nextBlock_store stored]
        exact relation.layout.validBlock
      tagFits := Nat.lt_trans tagFits (by decide)
      tagRead := DecRefRuntimeLayer.tagRead_of_headerLoad headerWordRead tagFits
      objectFieldRead := by
        intro index sourceValue field
        rcases relation.layout.objectFieldRead index sourceValue field with
          ⟨targetValue, represented, read⟩
        have indexFit : index < 256 := by
          have inside := (List.getElem?_eq_some_iff.mp field).1
          omega
        refine ⟨targetValue, represented, ?_⟩
        unfold Memory.dereference at read ⊢
        rw [dereferenceLocation_store_int32_before stored (by
          rw [constructorObjectFieldOffset_intOfNat index indexFit, Int.ofNat_eq_natCast]; omega)]
        exact read }
    objectFieldsAllocated := relation.objectFieldsAllocated
    headerRead := {
      rcRead :=
        ⟨rc, (Memory.State.load_store_other_same_block stored (.inr (by decide))).trans rcRead,
          encodes⟩
      headerWordRead
      storage := relation.headerRead.storage.store stored (.inr (by decide)) } }

end EmbeddedConstructorBlockRelation

/-- `replace_store`: replacing the object at `address` of the source heap by `replacement` and
storing one value into the block of `address` keep `EmbeddedConstructorHeapRelation` whenever the
stored block represents every constructor payload of `replacement`. -/
theorem EmbeddedConstructorHeapRelation.replace_store
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : CertiLean.Runtime.Heap}
    {address : SourceAddress}
    {object replacement : SourceHeapObject}
    {memory stored : Memory.State}
    {chunk : Clight.MemoryChunk}
    {offset : Int}
    {value : Value}
    (heapRelation : EmbeddedConstructorHeapRelation ids embedding sourceHeap memory)
    (heapBelow :
      ∀ other otherObject, sourceHeap other = some otherObject → other < sourceNext)
    (lookup : sourceHeap address = some object)
    (storedEquation : memory.store chunk (embedding address) offset value = some stored)
    (updated :
      ∀ objectFields usizeFields scalarBytes,
        replacement.payload = .constructor objectFields usizeFields scalarBytes →
          EmbeddedConstructorBlockRelation ids embedding replacement.header objectFields
            usizeFields scalarBytes stored (embedding address)) :
    EmbeddedConstructorHeapRelation ids embedding (sourceHeap.insert address replacement)
      stored := by
  intro other otherObject otherFields otherUsize otherBytes otherLookup otherPayload
  by_cases same : other = address
  · subst same
    rw [CertiLean.Runtime.Heap.insert_self] at otherLookup
    cases otherLookup
    exact updated otherFields otherUsize otherBytes otherPayload
  · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
    exact
      (heapRelation other otherObject otherFields otherUsize otherBytes
          otherLookup otherPayload).ofAgreesAt
        (Memory.State.nextBlock_store storedEquation)
        (Memory.State.store_agreesAt_of_ne
          (BlockEmbedding.ne_of_heapBelow heapBelow lookup otherLookup same)
          storedEquation)

/-- `replaceObject_store`: replacing the object at `address` of the source state by `replacement`
and storing one value into the block of `address` keep the world state relation at the same world,
for a well-formed final state and a stored block that represents every constructor payload of
`replacement`. -/
theorem AllocationStateRelation.replaceObject_store
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory stored : Memory.State}
    {address : SourceAddress}
    {object replacement : SourceHeapObject}
    {chunk : Clight.MemoryChunk}
    {offset : Int}
    {value : Value}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (wellFormed :
      (source.replaceObject address replacement).WellFormed CertiLean.RuntimeLimits.lean64)
    (lookup : source.heap address = some object)
    (storedEquation :
      memory.store chunk (allocation.embedding address) offset value = some stored)
    (updated :
      ∀ objectFields usizeFields scalarBytes,
        replacement.payload = .constructor objectFields usizeFields scalarBytes →
          EmbeddedConstructorBlockRelation ids allocation.embedding replacement.header
            objectFields usizeFields scalarBytes stored (allocation.embedding address)) :
    AllocationStateRelation ids reserved allocation (source.replaceObject address replacement)
      stored where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := by
    rw [Memory.State.nextBlock_store storedEquation]
    exact relation.targetNext_eq
  sourceWellFormed := wellFormed
  avoidsReserved := relation.avoidsReserved
  constructors :=
    relation.constructors.replace_store
      (fun _ _ otherLookup => relation.heapAddressBelow otherLookup)
      lookup storedEquation updated


/-- A source `SetTag` of a tag at most `RuntimeLimits.lean64.maxCtorTag` on the object at
`address`, together with the assignment of the tag to the `m_tag` bitfield of the object's block,
keeps the world state relation at the same world. -/
theorem AllocationStateRelation.setTag
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source source' : CertiLean.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {tag : Nat}
    {composites : CompositeEnvironment}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (sourceSet : CertiLean.Runtime.SetTag (.heap address) tag source source')
    (tagFits : tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag)
    (assignment :
      Memory.assign composites ProjectionHeaderClight.signedIntType memory
        (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int (UInt32.ofNat tag)) assigned) :
    AllocationStateRelation ids reserved allocation source' assigned := by
  have wellFormed := sourceSet.preserves_wellFormed relation.sourceWellFormed tagFits
  cases sourceSet with
  | constructor lookup payload =>
    have validObject := relation.sourceWellFormed.validObjects _ _ lookup
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
    obtain ⟨_, _, stored⟩ := tagAssignment_iff.mp assignment
    have tagBound : tag < 256 := by
      have limit : CertiLean.RuntimeLimits.lean64.maxCtorTag = 243 := rfl
      omega
    refine relation.replaceObject_store wellFormed lookup stored ?_
    intro objectFields' usizeFields' scalarBytes' payload'
    change (CertiLean.Runtime.HeapObject.withTag _ _).payload = _ at payload'
    simp only [CertiLean.Runtime.HeapObject.withTag, payload] at payload'
    cases payload'
    exact
      (relation.constructors _ _ _ _ _ lookup payload).setTag fieldsBound tagBound assignment

/-- A source `SetTag` on the object at `address`, together with the assignment of the tag to the
`m_tag` bitfield of the object's block, keeps the scalar heap relation
(`EmbeddedConstructorScalarHeapRelation`) of the world state relation's world: the store of the
header word at byte 4 ends before the `size_t` and scalar areas, from byte 8, and the blocks of the
other objects differ from the object's. -/
theorem EmbeddedConstructorScalarHeapRelation.setTag
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source source' : CertiLean.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {tag : Nat}
    {composites : CompositeEnvironment}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory)
    (sourceSet : CertiLean.Runtime.SetTag (.heap address) tag source source')
    (assignment :
      Memory.assign composites ProjectionHeaderClight.signedIntType memory
        (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int (UInt32.ofNat tag)) assigned) :
    EmbeddedConstructorScalarHeapRelation allocation.embedding source'.heap assigned := by
  obtain ⟨_, _, stored⟩ := tagAssignment_iff.mp assignment
  have size : Memory.chunkSize .int32 = 4 := rfl
  cases sourceSet with
  | constructor lookup payload =>
    rename_i object objectFields usizeFields scalarBytes
    intro other otherObject otherFields otherUsize otherBytes otherLookup otherPayload
    change (source.heap.insert address (object.withTag tag)) other = some otherObject at otherLookup
    by_cases same : other = address
    · subst same
      rw [CertiLean.Runtime.Heap.insert_self] at otherLookup
      cases otherLookup
      change (CertiLean.Runtime.HeapObject.withTag _ _).payload = _ at otherPayload
      simp only [CertiLean.Runtime.HeapObject.withTag, payload] at otherPayload
      cases otherPayload
      have scalar := scalarHeap other object objectFields usizeFields scalarBytes lookup payload
      exact
        { usizeRead := fun position word field => by
            rw [Memory.State.load_store_other_same_block stored
              (Or.inl (by rw [size]; simp only [Int.ofNat_eq_natCast]; omega))]
            exact scalar.usizeRead position word field
          scalarRead := fun position byte field => by
            rw [Memory.State.load_store_other_same_block stored
              (Or.inl (by rw [size]; simp only [Int.ofNat_eq_natCast]; omega))]
            exact scalar.scalarRead position byte field }
    · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
      exact
        (scalarHeap other otherObject otherFields otherUsize otherBytes otherLookup
            otherPayload).ofAgreesAt
          (Memory.State.store_agreesAt_of_ne
            (BlockEmbedding.ne_of_heapBelow (fun _ _ found => relation.heapAddressBelow found)
              lookup otherLookup same)
            stored)

namespace GeneratedFunctionStateRelation

/-- A source `SetTag` of a tag at most `RuntimeLimits.lean64.maxCtorTag` on the object at
`address`, together with the assignment of the tag to the `m_tag` bitfield of the object's block,
keeps the generated-function state relation at the same world. -/
theorem setTag
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : CertiLean.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {tag : Nat}
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation source memory)
    (sourceSet : CertiLean.Runtime.SetTag (.heap address) tag source source')
    (tagFits : tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag)
    (assignment :
      Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
        (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int (UInt32.ofNat tag)) assigned) :
    GeneratedFunctionStateRelation ids program.composites locals allocation source'
      assigned where
  runtime := relation.runtime.setTag sourceSet tagFits assignment
  callerLocals := relation.callerLocals.assign assignment

/--
Under a runtime that includes the scalar-setter layer, every source `SetTag` of a tag at most
`RuntimeLimits.lean64.maxCtorTag` on the heap object at `address`, from a memory related to
`source` with `CountsReady headroom`, has a call of `lean_ctor_set_tag` on the object's pointer and
`.int (UInt32.ofNat tag)`, when the object is counted (`counted`). The call is one store of the
header word of the object's block, which `CountsReady` makes writable at a counted object; the final
memory is related to the final source state with `CountsReady headroom`, agrees with `memory` on
every local block, keeps every block but the object's own, preserves every reserved family that
holds the block of no live object of `source`, and is the assignment of the tag to the tag bits of
the header word (`Memory.assign`).
-/
theorem exists_setTagCall
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source source' : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {tag : Nat}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (counted :
      ∀ object, source.heap address = some object → object.header.references ≠ .uncounted)
    (sourceSet : CertiLean.Runtime.SetTag (.heap address) tag source source')
    (tagFits : tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag) :
    ∃ finalMemory,
      runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
          [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
          memory runtime.emptyTrace .undefined finalMemory ∧
        GeneratedFunctionStateRelation ids program.composites locals allocation source'
          finalMemory ∧
        CountsReady headroom allocation source' finalMemory ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
          finalMemory ∧
        (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory) ∧
        Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
          (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat tag)) finalMemory := by
  have setStep := sourceSet
  cases setStep with
  | constructor lookup payload =>
    rename_i object objectFields usizeFields scalarBytes
    have header := (relation.runtime.constructors _ _ _ _ _ lookup payload).headerRead
    have lower := constructorAllocationBytes_le_blockBytes objectFields.length
      usizeFields.length scalarBytes.length
    have writable :
        memory.validAccess .int32 (allocation.embedding address) 4 .writable = true := by
      refine header.validAccess ((counts _ _ lookup).2.2 (counted _ lookup)) .int32 (by decide) ?_
        rfl .writable
      simp [constructorAllocationBytes, Memory.chunkSize] at lower ⊢
      omega
    obtain ⟨carrier, loaded⟩ :
        ∃ carrier, memory.load .int32 (allocation.embedding address) 4 = some (.int carrier) :=
      ⟨_, header.headerWordRead⟩
    obtain ⟨finalMemory, stored⟩ :=
      Memory.State.store_exists_of_validAccess memory .int32 _ 4
        (.int (Memory.insertBitfield 24 8 carrier (UInt32.ofNat tag))) writable
    have assignment :
        Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
          (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int (UInt32.ofNat tag)) finalMemory :=
      tagAssignment_iff.mpr ⟨carrier, loaded, stored⟩
    have notLocal : ¬ LocalBlock locals (allocation.embedding address) :=
      relation.runtime.heapBlock_not_reserved lookup
    have tagBound : tag < 256 := by
      have limit : CertiLean.RuntimeLimits.lean64.maxCtorTag = 243 := rfl
      omega
    refine
      ⟨finalMemory, includes.call (.setTag ?_ rfl rfl rfl rfl assignment),
        relation.setTag sourceSet tagFits assignment,
        counts.replaceObject_store relation.runtime lookup rfl (Int.le_refl 4) stored,
        fun block isLocal =>
          Memory.State.store_agreesAt_of_ne
            (fun same => notLocal (by rw [← same]; exact isLocal)) stored,
        Memory.State.PreservesReservedBlocks.store (fun different => different rfl) stored,
        fun reserved avoids => Memory.State.PreservesReservedBlocks.store (avoids lookup) stored,
        assignment⟩
    rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_trans tagBound (by decide))]
    exact tagBound

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EmitC.Simulation.BasicBlockEmissionReady

open Lean.Compiler.LCNF

/--
Invert successful emission of `setTag objectId tag next` into the emitted local of `objectId`, the
emitted literal of `tag`, the emitted statements of `next`, and the block: the void call of the
prototyped designator of `lean_ctor_set_tag` on that local and literal, before the statements of
`next`.
-/
theorem setTag
    {context : Direct.Context}
    {objectId : Lean.FVarId}
    {tag : Nat}
    {next : Code .impure}
    (ready : BasicBlockEmissionReady context (.setTag objectId tag next)) :
    ∃ object tagExpression childStatements,
      context.local objectId = .ok object ∧
        Direct.natLiteral context tag = .ok tagExpression ∧
        Direct.emitBasicBlock context next = .ok childStatements ∧
        Direct.emitBasicBlock context (.setTag objectId tag next) =
          .ok
            (.expression
                (Direct.runtimeCallWithPrototype "lean_ctor_set_tag" .void
                  Direct.setTagParameterTypes [object, tagExpression]) ::
              childStatements) := by
  rcases ready with ⟨statements, emission⟩
  cases objectEmission : context.local objectId with
  | error error =>
      simp only [Direct.emitBasicBlock, objectEmission, Bind.bind, Except.bind] at emission
      cases emission
  | ok object =>
      cases tagEmission : Direct.natLiteral context tag with
      | error error =>
          simp only [Direct.emitBasicBlock, objectEmission, tagEmission, Bind.bind,
            Except.bind] at emission
          cases emission
      | ok tagExpression =>
          cases childEmission : Direct.emitBasicBlock context next with
          | error error =>
              simp only [Direct.emitBasicBlock, objectEmission, tagEmission, childEmission,
                Bind.bind, Except.bind] at emission
              cases emission
          | ok childStatements =>
              exact
                ⟨object, tagExpression, childStatements, rfl, rfl, rfl, by
                  simp only [Direct.emitBasicBlock, objectEmission, tagEmission, childEmission,
                    Bind.bind, Except.bind, Pure.pure, Except.pure]⟩

end CertiLean.EmitC.Simulation.BasicBlockEmissionReady

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

/--
A tag update `setTag x i; next`, emitted as `lean_ctor_set_tag(x, i)` and lowered to the external
declaration of the runtime header `header`, extends a counted simulation of its continuation `next`
at `headroom` and the fact `nextFact` to one of `setTag x i; next` at `headroom` and the fact
`fact`, at every result relation `resultRelation`, frame and lexical root `root`, under any runtime
that includes the scalar-setter layer (`includes`). Every source `SetTag` of the value of `x` from a
state with `fact` reaches a state with `nextFact` (`transport`), and `fact` makes the object of `x`
counted (`counted`). The readiness of the node bounds
`i` by `RuntimeLimits.lean64.maxCtorTag`, and the target call is
`GeneratedFunctionStateRelation.exists_setTagCall`; the final memory keeps every reserved block of
the frame, since the caller reserves no block of a live object. `extra` carries over every source
`SetTag` of a heap object with the call of the external `lean_ctor_set_tag` on its block from a
state relation of the locals, with a final memory that keeps every other block and assigns the tag
to the header's tag bits (`extraTransport`). `environment` identifies the checked program, the
function's compiler context and its emitted names.
At `extra := True`, `countedOfTrueStep` makes it a step of `CountedLocatedRecursiveWith`.
-/
theorem countedSetTagRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {objectId : FVarId}
    {tag : Nat}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {root : Option LexicalRoot}
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.SetTag value tag source later → nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (extraTransport :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.setTag objectId tag next) [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨object, laterState, objectRead, setStep, nextExecution⟩ :=
    (Exec.setTag_iff _ _ _ _ _ _ _).mp sourceExecution
  have runtimeStep : CertiLean.Runtime.SetTag object tag sourceState laterState := setStep
  obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
    cases runtimeStep
    exact ⟨_, rfl⟩
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId := by
    intro fvarId
    cases runtimeStep
    rfl
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  obtain ⟨inScope, tagBound⟩ :
      lexicalEntry.scope.variables objectId ∧ tag ≤ lexicalEntry.limits.maxCtorTag := by
    cases lexicalEntry.ready with
    | setTag hobject htag _ => exact ⟨hobject, htag⟩
  rw [lexicalEntry.limits_eq_lean64] at tagBound
  obtain ⟨sourceType, sourceTypeLookup, sourceObjectType⟩ :
      ObjectRepresentationReadiness.ObjectLocalReady directContext objectId := by
    cases lexicalEntry.objectRepresentationsReady
    assumption
  let read := lexicalEntry.capturedReads.capture inScope objectRead
  obtain ⟨objectExpression, tagExpression, childStatements, objectEmission, tagEmission,
      childEmission, parentEmission⟩ :=
    located.entry.emissionReady.setTag
  have objectExpression_eq :
      objectExpression = .local read.sourceName read.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans read.argumentEmission)
  subst objectExpression_eq
  let localRead := read.toCapturedLocalRead (primitives := primitives)
  have objectType : localRead.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType read.argumentEmission sourceTypeLookup
      sourceObjectType
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let lowering :=
    SetTag.loweringCertificate_of_emission compatibility header localRead tag tagExpression
      tagEmission
  obtain ⟨⟨values, evaluates, callArguments⟩⟩ :=
    SetTagExecution.argumentsExecute localRead tag lowering objectType
      (natLiteralUInt8CastAvailable program runtime)
  cases callArguments with
  | converted convertedTag tagCast =>
  have convertedTag_eq : convertedTag = .int (UInt32.ofNat tag) :=
    Option.some.inj
      (tagCast.symm.trans
        (emittedTagCast program runtime
          (Nat.lt_of_le_of_lt tagBound (by decide)) targetMemory))
  subst convertedTag_eq
  have relation := located.entry.invariant.state
  obtain ⟨finalMemory, call, finalRelation, finalCounts, agree, others, frame, assigned⟩ :=
    relation.exists_setTagCall includes counts (counted holds address objectRead) runtimeStep
      tagBound
  have transition : CodeReadinessTransition directContext (.setTag objectId tag next) next :=
    single_continuation_transition
  have parentCall :
      Direct.emitBasicBlock directContext (.setTag objectId tag next) =
        .ok
          (.expression
              (.call
                (Direct.runtimeFunctionWithPrototype SetTagHeaderClight.name .void
                  SetTag.surfaceParameters)
                [.local read.sourceName read.sourceSurfaceType, tagExpression] .void) ::
            childStatements) := by
    simpa [Direct.runtimeCallWithPrototype, SetTagHeaderClight.name,
      SetTag.surfaceParameters] using parentEmission
  have childLocated :=
    located.afterSetter finalRelation
      (fun lexicalEntry =>
        lexicalEntry.advance transition
          (fun ready => by cases ready; assumption) (fun spine => .setTagNext spine)
          (lexicalEntry.capturedReads.frameAgrees reads agree) rfl)
      (fun ⟨sourceType, resultReady, codeReady⟩ =>
        ⟨sourceType, resultReady, by cases codeReady; assumption⟩)
      (fun ready => ready.mapCurrent transition.partialApplicationLocals)
      (fun locals =>
        ⟨by
          intro target spine
          exact locals.joinParameters (.setTagNext _ _ _ spine),
        by
          intro target spine
          exact locals.lets (.setTagNext _ _ _ spine)⟩)
      (by simp only [Direct.emitJoinPoints])
      parentCall childEmission lowering.lowerFunction lowering.lowerArguments
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated finalCounts
      (transport holds objectRead runtimeStep)
      (extraTransport extraHolds relation runtimeStep call others assigned)
      (sourceTyped.ofReads reads)
      rootExtension
      (rootFrame.trans (frame reserved (relation.runtime.avoidsLive allocationAvoids)))
      nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let target :=
    SetTagExecution.resolvedTarget (temps := targetTemps) certified header
      globalLaws (functionClassification program runtime)
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (environment.functionNames.runtimeIdentifierAbsent SetTagHeaderClight.name
          header.identifier
          (RuntimeFunctionNames.generatedNameSeparation SetTagHeaderClight.name (by decide))
          header.identifier_eq)))
  have classify :
      (clightModel program runtime).classifyFunction
          (SetTag.functionExpression header).typeOf =
        some
          (SetTag.clightParameters LP64ClightContext.context, .void,
            Clight.defaultCallingConvention) := by
    simpa [SetTag.functionExpression, CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType, Clight.Expr.typeOf] using
      target.target.classify
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps
        targetMemory (SetTag.functionExpression header) target.target.functionValue := by
    simpa [SetTag.functionExpression, CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType] using
      target.target.evaluateFunction
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some
          (.external (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
            (SetTag.clightParameters LP64ClightContext.context) .void
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq]
    rfl
  have externalCall :
      runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
          [read.targetValue, .int (UInt32.ofNat tag)] targetMemory runtime.emptyTrace
          .undefined finalMemory := by
    rw [(EmbeddedValueRelation.heap_iff.mp read.valueRelated).2]
    exact call
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.externalCall child.simulation
      (.setTag objectRead setStep child.simulation.sourceExecution)
      parentCall lowering.lowerFunction lowering.lowerArguments classify evaluateFunction
      evaluates findFunction externalCall
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .setTag resources
    }⟩

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
