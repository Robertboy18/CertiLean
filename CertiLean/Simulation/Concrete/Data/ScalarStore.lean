/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.ScalarSet

/-!
# Scalar and `size_t` stores into a represented constructor block

`lean_ctor_set_<type>(o, offset, v)` assigns at byte `8 + offset` and
`lean_ctor_set_usize(o, i, v)` at byte `8 + 8 * i` of the object block
(`ScalarSetRuntimeLayer.Call`). `ScalarSetRuntimeLayer.scalarAssignment_store`
and `ScalarSetRuntimeLayer.usizeAssignment_store` expose both assignments as
CompCert stores, and `scalarAssignment_of_store` and `usizeAssignment_of_store`
read such stores back as the assignments. A store that starts past the object fields keeps the
represented constructor (`EmbeddedConstructorBlockRelation.storeBeyondObjectFields`:
the reference count, the header word, the tag and every object field).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence

namespace ScalarSetRuntimeLayer

/-- The CompCert chunk of the store performed by `lean_ctor_set_<type>`. -/
def valueChunk : ScalarFieldType → Clight.MemoryChunk
  | .float => .float64
  | .float32 => .float32
  | .uint8 => .int8Unsigned
  | .uint16 => .int16Unsigned
  | .uint32 => .int32
  | .uint64 => .int64

/-- The byte offset of a scalar setter with a 32-bit `offset` argument. -/
theorem scalarOffset_intOfNat
    (offset : Nat)
    (offsetFit : offset < UInt32.size) :
    Int.ofNat (scalarOffset offset).toNat = Int.ofNat (8 + offset) := by
  apply Offset.intOfNat_toNat_ofInt
  · exact Int.natCast_nonneg _
  · have bound : 8 + offset < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq
          (Nat.add_lt_add_of_le_of_lt
            (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide)))
            (Nat.lt_of_lt_of_le (UInt32.toNat_ofNat_of_lt' offsetFit ▸ (UInt32.ofNat offset).toBitVec.isLt : offset < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by decide))))
          (Nat.two_pow_succ 63).symm
    exact Int.ofNat_lt.mpr bound

/-- The byte offset of a `size_t` setter with a 32-bit index argument. -/
theorem usizeOffset_intOfNat
    (index : Nat)
    (indexFit : index < UInt32.size) :
    Int.ofNat (Layout.constructorObjectFieldOffset index).toNat =
      Int.ofNat (8 + 8 * index) := by
  apply Offset.intOfNat_toNat_ofInt
  · exact Int.natCast_nonneg _
  · have bound : 8 + 8 * index < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq
          (Nat.add_lt_add_of_le_of_lt
            (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide)))
            (Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_eq
                (Nat.mul_lt_mul_of_pos_left (UInt32.toNat_ofNat_of_lt' indexFit ▸ (UInt32.ofNat index).toBitVec.isLt : index < 2 ^ 32) (by decide : 8 > 0))
                (Nat.pow_add 2 3 32).symm)
              (Nat.pow_le_pow_right (by decide) (by decide))))
          (Nat.two_pow_succ 63).symm
    exact Int.ofNat_lt.mpr bound

/--
The assignment of `lean_ctor_set_<type>(o, offset, v)` is the store of `v`
with chunk `valueChunk type` at byte `8 + offset`.
-/
theorem scalarAssignment_store
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {type : ScalarFieldType}
    {offset : Nat}
    {value : Value}
    (offsetFit : offset < UInt32.size)
    (assignment :
      Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory block
        (scalarOffset offset) .full value assignedMemory) :
    memory.store (valueChunk type) block (Int.ofNat (8 + offset)) value =
      some assignedMemory := by
  rw [← scalarOffset_intOfNat offset offsetFit, ← Memory.State.storePointer_eq]
  have storeAssign :
      (memory.storePointer (valueChunk type) block (scalarOffset offset) value =
          some assignedMemory) =
        Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory
          block (scalarOffset offset) .full value assignedMemory := by
    cases type <;> rfl
  exact Eq.mp storeAssign.symm assignment

/--
The assignment of `lean_ctor_set_usize(o, index, v)` is the 64-bit store of
`v` at byte `8 + 8 * index`.
-/
theorem usizeAssignment_store
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (indexFit : index < UInt32.size)
    (assignment :
      Memory.assign composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory block (Layout.constructorObjectFieldOffset index) .full value
        assignedMemory) :
    memory.store .int64 block (Int.ofNat (8 + 8 * index)) value =
      some assignedMemory := by
  rw [← usizeOffset_intOfNat index indexFit, ← Memory.State.storePointer_eq]
  have storeAssign :
      (memory.storePointer .int64 block (Layout.constructorObjectFieldOffset index)
          value = some assignedMemory) =
        Memory.assign composites
          (InitializationHeaderClight.sizeType LP64ClightContext.context)
          memory block (Layout.constructorObjectFieldOffset index) .full value
          assignedMemory :=
    rfl
  exact Eq.mp storeAssign.symm assignment

/--
Conversely, the store of `v` with chunk `valueChunk type` at byte `8 + offset`
is the assignment of `lean_ctor_set_<type>(o, offset, v)`.
-/
theorem scalarAssignment_of_store
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {type : ScalarFieldType}
    {offset : Nat}
    {value : Value}
    (offsetFit : offset < UInt32.size)
    (stored :
      memory.store (valueChunk type) block (Int.ofNat (8 + offset)) value =
        some assignedMemory) :
    Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory block
      (scalarOffset offset) .full value assignedMemory := by
  rw [← scalarOffset_intOfNat offset offsetFit, ← Memory.State.storePointer_eq] at stored
  cases type <;> exact stored

/--
Conversely, the 64-bit store of `v` at byte `8 + 8 * index` is the assignment
of `lean_ctor_set_usize(o, index, v)`.
-/
theorem usizeAssignment_of_store
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (indexFit : index < UInt32.size)
    (stored :
      memory.store .int64 block (Int.ofNat (8 + 8 * index)) value =
        some assignedMemory) :
    Memory.assign composites
      (InitializationHeaderClight.sizeType LP64ClightContext.context)
      memory block (Layout.constructorObjectFieldOffset index) .full value
      assignedMemory := by
  rw [← usizeOffset_intOfNat index indexFit, ← Memory.State.storePointer_eq] at stored
  exact stored

/--
The CompCert alignment `Memory.chunkAlignment (valueChunk type)` of the store
performed by `lean_ctor_set_<type>`, as a function of the impure LCNF type of
an `sset`; `1` for types that have no scalar setter. The supported type is found
by the UTF-8 bytes of the name (`SupportedType.ofExpr?`), so an evaluation
compares no strings.
-/
def storeAlignment (type : Lean.Expr) : Int :=
  match SupportedType.ofExpr? type with
  | some .float => Memory.chunkAlignment (valueChunk .float)
  | some .float32 => Memory.chunkAlignment (valueChunk .float32)
  | some .uint8 => Memory.chunkAlignment (valueChunk .uint8)
  | some .uint16 => Memory.chunkAlignment (valueChunk .uint16)
  | some .uint32 => Memory.chunkAlignment (valueChunk .uint32)
  | some .uint64 => Memory.chunkAlignment (valueChunk .uint64)
  | _ => 1

/-- `storeAlignment` of a setter type is the alignment of its store chunk. -/
@[simp]
theorem storeAlignment_supported (type : ScalarFieldType) :
    storeAlignment type.supported.expr =
      Memory.chunkAlignment (valueChunk type) := by
  cases type <;> rfl

end ScalarSetRuntimeLayer

namespace ConstructorRelation

/--
A store that starts at or after byte `8 + 8 * objectFields.length` (and below
`2 ^ 64`) keeps the constructor layout: the block, the tag and every object
field.
-/
theorem storeBeyondObjectFields
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : SourceAddress → Block}
    {tag : Nat}
    {objectFields : List SourceValue}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {chunk : Clight.MemoryChunk}
    {start : Nat}
    {value : Value}
    (relation :
      ConstructorRelation ids blocks tag objectFields memory block)
    (beyond : 8 + 8 * objectFields.length ≤ start)
    (startFit : start < 2 ^ 64)
    (stored :
      memory.store chunk block (Int.ofNat start) value =
        some assignedMemory) :
    ConstructorRelation ids blocks tag objectFields assignedMemory block where
  validBlock := by
    rw [Memory.State.validBlock, Memory.State.nextBlock_store stored]
    exact relation.validBlock
  tagFits := relation.tagFits
  tagRead := by
    have read := relation.tagRead
    unfold Memory.dereference at read ⊢
    simp only [
      Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ProjectionHeaderClight.signedIntType,
      Memory.bitfieldRangeValid,
      Memory.bitfieldValueSignedness,
      Memory.bitfieldCarrierChunk,
      Layout.packedHeaderOffset
    ] at read ⊢
    rw [Memory.State.load_store_other_same_block stored] at *
    · exact read
    · right
      have packedOffset :
          Int.ofNat (Offset.ofInt 4).toNat = 4 := by
        apply Offset.intOfNat_toNat_ofInt
        · decide
        · have bound : 4 < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
              (Nat.pow_le_pow_right (by decide) (by decide))
          exact Int.ofNat_lt.mpr bound
      rw [packedOffset]
      simp [Memory.chunkSize]
      exact Int.ofNat_le.mpr (Nat.le_trans (Nat.le_add_right 8 _) beyond)
  objectFieldRead := by
    intro index sourceValue field
    have inside : index < objectFields.length :=
      (List.getElem?_eq_some_iff.mp field).1
    have fieldOffset :
        Int.ofNat (Layout.constructorObjectFieldOffset index).toNat =
          Int.ofNat (8 + 8 * index) := by
      apply Offset.intOfNat_toNat_ofInt
      · exact Int.natCast_nonneg _
      · have bound : 8 + 8 * index < 2 ^ 64 :=
          Nat.lt_trans
            (Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left inside (by decide : 8 > 0)) 8)
              beyond)
            startFit
        exact Int.ofNat_lt.mpr bound
    rcases relation.objectFieldRead index sourceValue field with
      ⟨targetValue, represented, read⟩
    refine ⟨targetValue, represented, ?_⟩
    unfold Memory.dereference at read ⊢
    simp only [
      Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ObjectHeaderIdentifiers.objectPointerType,
      accessMode
    ] at read ⊢
    rw [fieldOffset] at read ⊢
    rw [Memory.State.load_store_other_same_block stored]
    · exact read
    · right
      simp [Memory.chunkSize]
      omega

end ConstructorRelation

namespace ConstructorHeaderRelation

/-- A store that starts at or after byte 8 keeps the header word. -/
theorem storeBeyondHeader
    {header : CertiLean.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {chunk : Clight.MemoryChunk}
    {start : Nat}
    {value : Value}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes
        memory block)
    (beyond : 8 ≤ start)
    (stored :
      memory.store chunk block (Int.ofNat start) value =
        some assignedMemory) :
    ConstructorHeaderRelation header objectFields usizeFields scalarBytes
      assignedMemory block := by
  have preserved :
      ∀ offset : Int, offset + 4 ≤ 8 →
        assignedMemory.load .int32 block offset =
          memory.load .int32 block offset := by
    intro offset before
    apply Memory.State.load_store_other_same_block stored
    right
    simp [Memory.chunkSize]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rcases relation.rcRead with ⟨rc, read, encodes⟩
    exact ⟨rc, (preserved 0 (by decide)).trans read, encodes⟩
  · exact (preserved 4 (by decide)).trans relation.headerWordRead
  · exact relation.storage.store stored (.inr (by simp only [Int.ofNat_eq_natCast]; omega))

end ConstructorHeaderRelation

namespace EmbeddedConstructorBlockRelation

/--
A store that starts at or after byte `8 + 8 * objectFields.length` (and below
`2 ^ 64`) keeps the represented constructor block.
-/
theorem storeBeyondObjectFields
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {chunk : Clight.MemoryChunk}
    {start : Nat}
    {value : Value}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (beyond : 8 + 8 * objectFields.length ≤ start)
    (startFit : start < 2 ^ 64)
    (stored :
      memory.store chunk block (Int.ofNat start) value =
        some assignedMemory) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields scalarBytes assignedMemory block where
  layout := relation.layout.storeBeyondObjectFields beyond startFit stored
  objectFieldsAllocated := relation.objectFieldsAllocated
  headerRead :=
    relation.headerRead.storeBeyondHeader (Nat.le_trans (Nat.le_add_right 8 _) beyond) stored

/--
`lean_ctor_set_<type>(o, offset, v)` with `offset` past the object fields keeps
the represented constructor block.
-/
theorem scalarAssignment
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {type : ScalarFieldType}
    {offset : Nat}
    {value : Value}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (offsetFit : offset < UInt32.size)
    (beyond : 8 * objectFields.length ≤ offset)
    (assignment :
      Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory
        block (ScalarSetRuntimeLayer.scalarOffset offset) .full value
        assignedMemory) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields scalarBytes assignedMemory block :=
  relation.storeBeyondObjectFields (by omega)
    (Nat.lt_of_lt_of_eq
           (Nat.add_lt_add_of_le_of_lt
             (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide)))
             (Nat.lt_of_lt_of_le (UInt32.toNat_ofNat_of_lt' offsetFit ▸ (UInt32.ofNat offset).toBitVec.isLt : offset < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by decide))))
           (Nat.two_pow_succ 63).symm)
    (ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment)

/--
`lean_ctor_set_usize(o, index, v)` with `index` past the object fields keeps
the represented constructor block.
-/
theorem usizeAssignment
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (indexFit : index < UInt32.size)
    (beyond : objectFields.length ≤ index)
    (assignment :
      Memory.assign composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory block (Layout.constructorObjectFieldOffset index) .full value
        assignedMemory) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields scalarBytes assignedMemory block :=
  relation.storeBeyondObjectFields (by omega)
    (Nat.lt_of_lt_of_eq
           (Nat.add_lt_add_of_le_of_lt
             (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide)))
             (Nat.lt_of_lt_of_le
               (Nat.lt_of_lt_of_eq
                 (Nat.mul_lt_mul_of_pos_left (UInt32.toNat_ofNat_of_lt' indexFit ▸ (UInt32.ofNat index).toBitVec.isLt : index < 2 ^ 32) (by decide : 8 > 0))
                 (Nat.pow_add 2 3 32).symm)
               (Nat.pow_le_pow_right (by decide) (by decide))))
           (Nat.two_pow_succ 63).symm)
    (ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment)

end EmbeddedConstructorBlockRelation

end CertiLean.CompCert.V318.Concrete.Runtime
