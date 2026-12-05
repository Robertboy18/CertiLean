/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Concrete.Alloc
import LeanCodegen.Runtime.Concrete.Value
import LeanCodegen.Runtime.RefCount.Encoding

/-!
# Concrete constructor images

Constructor objects in CompCert memory: the stores of `lean_ctor_set`, the relation
between abstract payloads and the bytes generated code reads (the tag, the object
fields, the reference count and the header word), and the partially initialized
and completed constructors of an evolving block world.
-/

/-!
## Concrete representation of constructor objects

This module connects abstract constructor payloads to the exact reads
performed by generated Clight. It covers the packed constructor tag and every
object field at its pointer-sized LP64 offset. Scalar constructor storage is
factored into its own relation because it is addressed by distinct generated
accessors and does not affect object-field projection.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

abbrev SourceHeapObject := LeanCodegen.Runtime.HeapObject

/-- Readable layout of a constructor's tag and object fields. -/
structure ConstructorRelation
    (ids : ProjectionHeaderClight.Identifiers)
    (blocks : SourceAddress → Block)
    (tag : Nat)
    (objectFields : List SourceValue)
    (memory : Memory.State)
    (block : Block) : Prop where
  validBlock : memory.validBlock block
  tagFits : tag < UInt32.size
  tagRead :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat tag))
  objectFieldRead :
    ∀ index sourceValue,
      objectFields[index]? = some sourceValue →
        ∃ targetValue,
          ValueRelation blocks sourceValue targetValue ∧
            Memory.dereference
              (ProjectionHeaderClight.objectPointerType ids)
              memory block
              (Layout.constructorObjectFieldOffset index)
              .full targetValue

/--
Assigning in a different block preserves the exact constructor
representation.
-/
theorem ConstructorRelation.assignOther
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : SourceAddress → Block}
    {tag : Nat}
    {objectFields : List SourceValue}
    {memory assignedMemory : Memory.State}
    {constructorBlock assignedBlock : Block}
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      ConstructorRelation ids blocks tag objectFields memory
        constructorBlock)
    (different : assignedBlock ≠ constructorBlock)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield
        assignedValue assignedMemory) :
    ConstructorRelation ids blocks tag objectFields assignedMemory
      constructorBlock where
  validBlock := by
    rw [Memory.State.validBlock,
      Memory.nextBlock_assignLocation assignment]
    exact relation.validBlock
  tagFits := relation.tagFits
  tagRead :=
    Memory.assign_preserves_other_dereference
      different assignment relation.tagRead
  objectFieldRead := by
    intro index sourceValue field
    rcases relation.objectFieldRead index sourceValue field with
      ⟨targetValue, represented, read⟩
    exact
      ⟨targetValue, represented,
        Memory.assign_preserves_other_dereference
          different assignment read⟩

/-- Constructor-only fragment of the source heap correspondence. -/
def ConstructorHeapRelation
    (ids : ProjectionHeaderClight.Identifiers)
    (blocks : SourceAddress → Block)
    (sourceHeap : LeanCodegen.Runtime.Heap)
    (memory : Memory.State) :
    Prop :=
  ∀ address object objectFields usizeFields scalarBytes,
    sourceHeap address = some object →
      object.payload =
        .constructor objectFields usizeFields scalarBytes →
      ConstructorRelation ids blocks object.header.tag objectFields
        memory (blocks address)

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete constructor object-field stores

The pinned LP64 `lean_ctor_set` body stores one `lean_object *` at byte offset
`8 + 8 * index`. This module proves the three concrete memory facts needed by
sequential constructor initialization:

* the newly stored field reads back exactly;
* the packed constructor header remains readable; and
* every earlier object field remains readable.

Keeping these byte-level facts separate lets the constructor-progress
relation work only with semantic field indices.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- The mathematical byte offset of an in-range constructor object field. -/
theorem constructorObjectFieldOffset_intOfNat
    (index : Nat)
    (indexFit : index < 256) :
    Int.ofNat (Layout.constructorObjectFieldOffset index).toNat =
      Int.ofNat (8 + 8 * index) := by
  apply Offset.intOfNat_toNat_ofInt
  · exact Int.natCast_nonneg _
  · have bound : 8 + 8 * index ≤ 2048 := by
      omega
    have big : 2048 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (by decide : 2048 < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by decide))
    have pow64 : (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) := (Int.natCast_pow 2 64).symm
    rw [pow64]
    exact Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt bound big)

/--
Expose a concrete object-field assignment as the exact pointer-sized store
performed by the pinned `lean_ctor_set` body.
-/
theorem objectFieldAssignment_store
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (indexFit : index < 256)
    (assignment :
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset index)
        .full value assignedMemory) :
    memory.store .int64 block (Int.ofNat (8 + 8 * index)) value =
      some assignedMemory := by
  unfold Memory.assign at assignment
  simp only [Memory.assignLocation, Memory.State.storePointer_eq, accessMode] at assignment
  rw [constructorObjectFieldOffset_intOfNat index indexFit] at assignment
  exact assignment

/-- One concrete setter assignment makes its object field readable. -/
theorem objectFieldAssignment_readback
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (canonical :
      Scalar.CanonicalFor
        (ProjectionHeaderClight.objectPointerType ids) value)
    (assignment :
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset index)
        .full value assignedMemory) :
    Memory.dereference
      (ProjectionHeaderClight.objectPointerType ids)
      assignedMemory block
      (Layout.constructorObjectFieldOffset index) .full value := by
  exact
    Memory.assign_readback_of_canonical
      (by rfl) canonical assignment

/-- A concrete object-field assignment leaves the packed tag read unchanged. -/
theorem objectFieldAssignment_preserves_tagRead
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {value assignedValue : Value}
    (indexFit : index < 256)
    (assignment :
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset index)
        .full assignedValue assignedMemory)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset
        (.bits .i32 .unsigned 24 8) value) :
    Memory.dereference ProjectionHeaderClight.signedIntType assignedMemory block
      Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8) value := by
  have stored :=
    objectFieldAssignment_store
      (ids := ids) indexFit assignment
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
    omega

/--
A setter for field `index` leaves every strictly earlier object-field read
unchanged.
-/
theorem objectFieldAssignment_preserves_earlierFieldRead
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index earlierIndex : Nat}
    {assignedValue readValue : Value}
    (indexFit : index < 256)
    (earlier : earlierIndex < index)
    (assignment :
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset index)
        .full assignedValue assignedMemory)
    (read :
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType ids)
        memory block
        (Layout.constructorObjectFieldOffset earlierIndex)
        .full readValue) :
    Memory.dereference
      (ProjectionHeaderClight.objectPointerType ids)
      assignedMemory block
      (Layout.constructorObjectFieldOffset earlierIndex)
      .full readValue := by
  have earlierFit : earlierIndex < 256 := by
    omega
  have stored :=
    objectFieldAssignment_store
      (ids := ids) indexFit assignment
  unfold Memory.dereference at read ⊢
  simp only [
    Memory.dereferenceLocation, Memory.State.loadPointer_eq,
    ProjectionHeaderClight.objectPointerType,
    accessMode
  ] at read ⊢
  rw [constructorObjectFieldOffset_intOfNat earlierIndex earlierFit] at read ⊢
  rw [Memory.State.load_store_other_same_block stored] at *
  · exact read
  · right
    simp [Memory.chunkSize]
    omega

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Constructor objects in an evolving block world

The direct generated-C proof cannot assign concrete blocks to future Lean
heap addresses. This module strengthens the constructor layout relation with
the allocation-bound evidence needed to transport every stored object pointer
through an extending finite block embedding.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Constructor layout whose object fields are represented in one finite
block-embedding world.
-/
structure EmbeddedConstructorRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    (ids : ProjectionHeaderClight.Identifiers)
    (embedding : BlockEmbedding sourceNext targetNext)
    (tag : Nat)
    (objectFields : List SourceValue)
    (memory : Memory.State)
    (block : Block) : Prop where
  layout :
    ConstructorRelation ids embedding.toBlock tag objectFields memory block
  objectFieldsAllocated :
    ∀ (index : Nat) (sourceValue : SourceValue),
      objectFields[index]? = some sourceValue →
        ValueAllocatedBelow sourceNext sourceValue

namespace EmbeddedConstructorRelation

/-- Retrieve one field together with its world-indexed representation. -/
theorem objectField
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {memory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorRelation ids embedding tag objectFields memory block)
    {index : Nat}
    {sourceValue : SourceValue}
    (field : objectFields[index]? = some sourceValue) :
    ∃ targetValue,
      EmbeddedValueRelation embedding sourceValue targetValue ∧
        Memory.dereference
          (ProjectionHeaderClight.objectPointerType ids)
          memory block
          (Layout.constructorObjectFieldOffset index)
          .full targetValue := by
  rcases relation.layout.objectFieldRead index sourceValue field with
    ⟨targetValue, represented, read⟩
  exact
    ⟨targetValue,
      ⟨represented, relation.objectFieldsAllocated index sourceValue field⟩,
      read⟩

/--
Assigning in a different target block preserves an embedded constructor and
all allocation evidence carried by its fields.
-/
theorem assignOther
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {memory assignedMemory : Memory.State}
    {constructorBlock assignedBlock : Block}
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      EmbeddedConstructorRelation ids embedding tag objectFields memory
        constructorBlock)
    (different : assignedBlock ≠ constructorBlock)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    EmbeddedConstructorRelation ids embedding tag objectFields assignedMemory
      constructorBlock where
  layout := relation.layout.assignOther different assignment
  objectFieldsAllocated := relation.objectFieldsAllocated

/--
Transport an embedded constructor between memories that agree at its block
and have the same allocation frontier.
-/
theorem ofAgreesAt
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorRelation ids embedding tag objectFields
        earlierMemory block)
    (frontier :
      laterMemory.nextBlock = earlierMemory.nextBlock)
    (agreement :
      earlierMemory.AgreesAt laterMemory block) :
    EmbeddedConstructorRelation ids embedding tag objectFields
      laterMemory block where
  layout := {
    validBlock := by
      change block.toNat < laterMemory.nextBlock.toNat
      rw [frontier]
      exact relation.layout.validBlock
    tagFits := relation.layout.tagFits
    tagRead := by
      have tagRead := relation.layout.tagRead
      unfold Memory.dereference at tagRead ⊢
      rw [← agreement.dereferenceLocation]
      exact tagRead
    objectFieldRead := by
      intro index sourceValue field
      rcases relation.objectField field with
        ⟨targetValue, represented, read⟩
      refine ⟨targetValue, represented.representation, ?_⟩
      unfold Memory.dereference at read ⊢
      rw [← agreement.dereferenceLocation]
      exact read
  }
  objectFieldsAllocated := relation.objectFieldsAllocated

/--
Transport a represented constructor through a later world and a concrete
memory that preserves every pre-existing block.
-/
theorem transport
    {ids : ProjectionHeaderClight.Identifiers}
    {earlier :
      BlockEmbedding sourceNext earlierTargetNext}
    {later :
      BlockEmbedding laterSourceNext laterTargetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorRelation ids earlier tag objectFields
        earlierMemory block)
    (extension : earlier.Extends later)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    EmbeddedConstructorRelation ids later tag objectFields
      laterMemory block where
  layout := {
    validBlock :=
      preservation.validBlock relation.layout.validBlock
    tagFits := relation.layout.tagFits
    tagRead := by
      have tagRead := relation.layout.tagRead
      unfold Memory.dereference at tagRead ⊢
      rw [← preservation.dereferenceLocation
        relation.layout.validBlock
        ProjectionHeaderClight.signedIntType
        Layout.packedHeaderOffset
        (.bits .i32 .unsigned 24 8)]
      exact tagRead
    objectFieldRead := by
      intro index sourceValue field
      rcases relation.objectField field with
        ⟨targetValue, represented, read⟩
      refine
        ⟨targetValue,
          (represented.transport extension).representation,
          ?_⟩
      unfold Memory.dereference at read ⊢
      rw [← preservation.dereferenceLocation
        relation.layout.validBlock
        (ProjectionHeaderClight.objectPointerType ids)
        (Layout.constructorObjectFieldOffset index)
        .full]
      exact read
  }
  objectFieldsAllocated := by
    intro index sourceValue field
    exact
      ValueAllocatedBelow.mono
        extension.sourceBound
        (relation.objectFieldsAllocated index sourceValue field)

end EmbeddedConstructorRelation

/--
Where the block of a constructor object whose source count is `references` lives, for a payload
with `objectFields` object fields, `usizeFields` `size_t` fields and `scalarBytes` scalar bytes:

* `heap`: the block is a `malloc` block (`Memory.State.malloc`, CompCert's `extcall_malloc_sem`)
  of `constructorBlockBytes …` bytes, the size `lean_alloc_ctor` allocates: freeable current
  permission from byte `-8` to the end of the object, and the size word at byte `-8`, from which
  `free` (`Memory.State.mallocFree`, CompCert's `extcall_free_sem`) frees the block;
* `persistent`: the object is persistent (`references = .uncounted`, stored as `m_rc = 0`, which
  `lean_inc_ref` and `lean_dec_ref` of `lean.h` neither write nor free), the block has readable
  current permission on its `constructorBlockBytes …` bytes and its `m_rc` word is not writable:
  the permissions `Genv.init_mem` gives the `static const lean_ctor_object` that Lean 4.35 emits
  for a ground constant (readable, never freeable).

Only the `heap` case gives the permission a deallocation or a store needs; a counted block is a
heap block (`freeable_of_ne_uncounted`), and so is a block whose `m_rc` word is writable
(`freeable_of_countWritable`).
-/
inductive ConstructorStorage
    (references : LeanCodegen.Runtime.RefCount)
    (objectFields usizeFields scalarBytes : Nat)
    (memory : Memory.State)
    (block : Block) : Prop where
  /-- A heap block: freeable current permission from byte `-8` to the end of the object, and the
  size word at byte `-8`. -/
  | heap
      (freeable :
        memory.rangePermission .current block (-8)
            (constructorBlockBytes objectFields usizeFields scalarBytes) .freeable =
          true)
      (sizeWord :
        memory.load .int64 block (-8) =
          some (.long (Offset.ofInt (constructorBlockBytes objectFields usizeFields scalarBytes))))
  /-- A persistent block: an uncounted object, readable bytes and a read-only `m_rc` word. -/
  | persistent
      (uncounted : references = .uncounted)
      (readable :
        memory.rangePermission .current block 0
            (constructorBlockBytes objectFields usizeFields scalarBytes) .readable =
          true)
      (readOnly : memory.validAccess .int32 block 0 .writable = false)

namespace ConstructorStorage

/--
Memories with the same current permissions on the block and the same size word at byte `-8` give it
the same storage.
-/
theorem of_rangePermission_eq
    {references : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (storage :
      ConstructorStorage references objectFields usizeFields scalarBytes earlierMemory block)
    (same :
      ∀ low high requested,
        laterMemory.rangePermission .current block low high requested =
          earlierMemory.rangePermission .current block low high requested)
    (sameWord :
      laterMemory.load .int64 block (-8) = earlierMemory.load .int64 block (-8)) :
    ConstructorStorage references objectFields usizeFields scalarBytes laterMemory block := by
  cases storage with
  | heap freeable sizeWord => exact .heap ((same _ _ _).trans freeable) (sameWord.trans sizeWord)
  | persistent uncounted readable readOnly =>
      refine .persistent uncounted ((same _ _ _).trans readable) ?_
      unfold Memory.State.validAccess at readOnly ⊢
      rw [same]
      exact readOnly

/-- Memories that agree at the block give it the same storage. -/
theorem ofAgreesAt
    {references : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (storage :
      ConstructorStorage references objectFields usizeFields scalarBytes earlierMemory block)
    (agreement : earlierMemory.AgreesAt laterMemory block) :
    ConstructorStorage references objectFields usizeFields scalarBytes laterMemory block :=
  storage.of_rangePermission_eq
    (fun low high requested => (agreement.rangePermission .current low high requested).symm)
    (agreement.load .int64 (-8)).symm

/-- A successful store keeps the storage of every block outside bytes `-8` to `-1` of `block`. -/
theorem store
    {references : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {memory stored : Memory.State}
    {block storedBlock : Block}
    {chunk : Clight.MemoryChunk}
    {offset : Int}
    {value : Value}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (storedEquation : memory.store chunk storedBlock offset value = some stored)
    (outside : storedBlock ≠ block ∨ 0 ≤ offset) :
    ConstructorStorage references objectFields usizeFields scalarBytes stored block := by
  refine storage.of_rangePermission_eq
    (fun low high requested =>
      Memory.State.rangePermission_store storedEquation .current block low high requested) ?_
  by_cases same : storedBlock = block
  · subst same
    refine Memory.State.load_store_other_same_block storedEquation (.inr ?_)
    rcases outside with different | nonnegative
    · exact absurd rfl different
    · have eight : Int.ofNat (Memory.chunkSize .int64) = 8 := rfl
      omega
  · exact ((Memory.State.store_agreesAt_of_ne (Ne.symm same) storedEquation).load .int64 (-8)).symm

/--
The storage of a block whose `m_rc` word `rc` encodes `references` is the storage for every
count `other` that `rc` encodes: a persistent block holds `rc = 0`, which encodes only
`.uncounted`.
-/
theorem withReferences
    {references other : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State}
    {block : Block}
    {rc : Int32}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (encodes : references.Encodes rc)
    (otherEncodes : other.Encodes rc) :
    ConstructorStorage other objectFields usizeFields scalarBytes memory block := by
  cases storage with
  | heap freeable sizeWord => exact .heap freeable sizeWord
  | persistent uncounted readable readOnly =>
      refine .persistent ?_ readable readOnly
      subst uncounted
      have zero : rc = 0 := encodes
      subst zero
      cases other with
      | uncounted => rfl
      | singleThreaded count =>
          obtain ⟨positive, value⟩ := otherEncodes
          have : (0 : Int32).toInt = 0 := by decide
          omega
      | multiThreaded count =>
          obtain ⟨positive, -, value⟩ := otherEncodes
          have : (0 : Int32).toInt = 0 := by decide
          omega
      | stuck =>
          have stopped : LeanCodegen.Runtime.RcModel.isDropStopped 0 = true := otherEncodes
          exact absurd stopped (by decide)

/--
A successful store of an `m_rc` word into a block makes it a heap block for every count `other`:
the store needs a writable `m_rc` word, which a persistent block does not have.
-/
theorem storeCount
    {references other : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {memory stored : Memory.State}
    {block : Block}
    {value : Value}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (storedEquation : memory.store .int32 block 0 value = some stored) :
    ConstructorStorage other objectFields usizeFields scalarBytes stored block := by
  have writable := Memory.State.validAccess_of_store storedEquation
  cases storage with
  | heap freeable sizeWord =>
      exact .heap ((Memory.State.rangePermission_store storedEquation .current block (-8) _
        .freeable).trans freeable)
        ((Memory.State.load_store_other_same_block storedEquation
          (.inr (by have eight : Int.ofNat (Memory.chunkSize .int64) = 8 := rfl; omega))).trans
            sizeWord)
  | persistent _ _ readOnly => exact absurd (readOnly.symm.trans writable) Bool.false_ne_true

/-- The block of a counted object is a heap block: freeable from byte `-8` to the end of the object. -/
theorem freeable_of_ne_uncounted
    {references : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State}
    {block : Block}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (counted : references ≠ .uncounted) :
    memory.rangePermission .current block (-8)
        (constructorBlockBytes objectFields usizeFields scalarBytes) .freeable =
      true := by
  cases storage with
  | heap freeable _ => exact freeable
  | persistent uncounted _ _ => exact absurd uncounted counted

/--
A block whose `m_rc` word is writable is a heap block: freeable from byte `-8` to the end of the
object.
-/
theorem freeable_of_countWritable
    {references : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State}
    {block : Block}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (writable : memory.validAccess .int32 block 0 .writable = true) :
    memory.rangePermission .current block (-8)
        (constructorBlockBytes objectFields usizeFields scalarBytes) .freeable =
      true := by
  cases storage with
  | heap freeable _ => exact freeable
  | persistent _ _ readOnly => exact absurd (readOnly.symm.trans writable) Bool.false_ne_true

/--
A block whose `m_rc` word is writable is a heap block: the word at byte `-8` is the size word that
`malloc` stored, the number of bytes of the object.
-/
theorem sizeWord_of_countWritable
    {references : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State}
    {block : Block}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (writable : memory.validAccess .int32 block 0 .writable = true) :
    memory.load .int64 block (-8) =
      some (.long (Offset.ofInt (constructorBlockBytes objectFields usizeFields scalarBytes))) := by
  cases storage with
  | heap _ sizeWord => exact sizeWord
  | persistent _ _ readOnly => exact absurd (readOnly.symm.trans writable) Bool.false_ne_true

/--
`free` (`Memory.State.mallocFree`, CompCert's `extcall_free_sem`) of the block of a counted object of
fewer than `2 ^ 64` bytes succeeds and frees it from byte `-8` to the end of the object.
-/
theorem mallocFree_exists
    {references : LeanCodegen.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State}
    {block : Block}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (counted : references ≠ .uncounted)
    (fits : constructorBlockBytes objectFields usizeFields scalarBytes < 2 ^ 64) :
    ∃ freed,
      memory.mallocFree block = some freed ∧
        memory.free block (-8) (constructorBlockBytes objectFields usizeFields scalarBytes) =
          some freed := by
  cases storage with
  | heap freeable sizeWord =>
      have := eight_le_constructorAllocationBytes objectFields usizeFields scalarBytes
      have := constructorAllocationBytes_le_blockBytes objectFields usizeFields scalarBytes
      refine ⟨_, Memory.State.mallocFree_eq_clearRange sizeWord (by omega) fits freeable, ?_⟩
      unfold Memory.State.free
      rw [ite_eq_left freeable]
  | persistent uncounted _ _ => exact absurd uncounted counted

end ConstructorStorage

/--
The first eight bytes and the extent of a constructor block whose source header
is `header` and whose payload has `objectFields` object fields, `usizeFields`
`size_t` fields and `scalarBytes` scalar bytes:

* `rcRead`: the `int` `m_rc` at byte 0 is a count that encodes
  `header.references`;
* `headerWordRead`: the 32-bit word at byte 4 is
  `packedConstructorHeader header.tag header.other (constructorBlockBytes …)`:
  `m_cs_sz` (bits 0 to 15) is the block size `lean_alloc_ctor` gives the
  object, `m_other` (bits 16 to 23) is `header.other` and `m_tag` (bits 24 to
  31) is `header.tag`;
* `storage`: where the block lives (`ConstructorStorage`): a heap block with freeable current
  permission on its `constructorBlockBytes …` bytes, or the block of a persistent object
  (`header.references = .uncounted`) with readable bytes and a read-only `m_rc` word.
-/
structure ConstructorHeaderRelation
    (header : LeanCodegen.Runtime.Header)
    (objectFields usizeFields scalarBytes : Nat)
    (memory : Memory.State)
    (block : Block) : Prop where
  rcRead :
    ∃ rc : Int32,
      memory.load .int32 block 0 = some (.int rc.toUInt32) ∧
        header.references.Encodes rc
  headerWordRead :
    memory.load .int32 block 4 =
      some
        (.int
          (packedConstructorHeader header.tag header.other
            (constructorBlockBytes objectFields usizeFields scalarBytes)))
  storage :
    ConstructorStorage header.references objectFields usizeFields scalarBytes memory block

namespace ConstructorHeaderRelation

/-- Memories that agree at the block have the same header word. -/
theorem ofAgreesAt
    {header : LeanCodegen.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes
        earlierMemory block)
    (agreement : earlierMemory.AgreesAt laterMemory block) :
    ConstructorHeaderRelation header objectFields usizeFields scalarBytes
      laterMemory block where
  rcRead := by
    rcases relation.rcRead with ⟨rc, read, encodes⟩
    exact ⟨rc, (agreement.load .int32 0).symm.trans read, encodes⟩
  headerWordRead :=
    (agreement.load .int32 4).symm.trans relation.headerWordRead
  storage := relation.storage.ofAgreesAt agreement

/-- A memory that preserves the valid block keeps its header word. -/
theorem transport
    {header : LeanCodegen.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes
        earlierMemory block)
    (valid : earlierMemory.validBlock block)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    ConstructorHeaderRelation header objectFields usizeFields scalarBytes
      laterMemory block :=
  relation.ofAgreesAt (preservation.agrees block valid)

/-- An assignment in a different block keeps the header word. -/
theorem assignOther
    {header : LeanCodegen.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat}
    {memory assignedMemory : Memory.State}
    {constructorBlock assignedBlock : Block}
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes
        memory constructorBlock)
    (different : assignedBlock ≠ constructorBlock)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    ConstructorHeaderRelation header objectFields usizeFields scalarBytes
      assignedMemory constructorBlock :=
  relation.ofAgreesAt
    (Memory.assignLocation_agreesAt_of_ne (Ne.symm different) assignment)

/--
A `lean_ctor_set` store into object field `index` of the same block keeps the
header word: the store starts at byte `8 + 8 * index`.
-/
theorem objectFieldAssignment
    {header : LeanCodegen.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat}
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes
        memory block)
    (indexFit : index < 256)
    (assignment :
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset index)
        .full value assignedMemory) :
    ConstructorHeaderRelation header objectFields usizeFields scalarBytes
      assignedMemory block := by
  have stored :=
    objectFieldAssignment_store (ids := ids) indexFit assignment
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

/--
A target block represents a source constructor object with header `header`
and payload `.constructor objectFields usizeFields scalarBytes` in one finite
block-embedding world: its tag and object fields are related
(`EmbeddedConstructorRelation` at `header.tag`), its first eight bytes hold
the reference count and header word and its `constructorBlockBytes …` bytes are
those of a heap block (freeable) or of a persistent object (readable, read-only `m_rc`)
(`ConstructorHeaderRelation`, `ConstructorStorage`). The `size_t` and scalar area is not
related.
-/
structure EmbeddedConstructorBlockRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    (ids : ProjectionHeaderClight.Identifiers)
    (embedding : BlockEmbedding sourceNext targetNext)
    (header : LeanCodegen.Runtime.Header)
    (objectFields : List SourceValue)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (memory : Memory.State)
    (block : Block) : Prop
    extends
      EmbeddedConstructorRelation ids embedding header.tag objectFields memory
        block where
  headerRead :
    ConstructorHeaderRelation header objectFields.length usizeFields.length
      scalarBytes.length memory block

namespace EmbeddedConstructorBlockRelation

/-- Retrieve one field together with its world-indexed representation. -/
theorem objectField
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : LeanCodegen.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    {index : Nat}
    {sourceValue : SourceValue}
    (field : objectFields[index]? = some sourceValue) :
    ∃ targetValue,
      EmbeddedValueRelation embedding sourceValue targetValue ∧
        Memory.dereference
          (ProjectionHeaderClight.objectPointerType ids)
          memory block
          (Layout.constructorObjectFieldOffset index)
          .full targetValue :=
  relation.toEmbeddedConstructorRelation.objectField field

/-- Assigning in a different target block preserves a constructor block. -/
theorem assignOther
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : LeanCodegen.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory assignedMemory : Memory.State}
    {constructorBlock assignedBlock : Block}
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory constructorBlock)
    (different : assignedBlock ≠ constructorBlock)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields scalarBytes assignedMemory constructorBlock where
  toEmbeddedConstructorRelation :=
    relation.toEmbeddedConstructorRelation.assignOther different assignment
  headerRead := relation.headerRead.assignOther different assignment

/--
Transport a constructor block between memories that agree at it and have the
same allocation frontier.
-/
theorem ofAgreesAt
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : LeanCodegen.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes earlierMemory block)
    (frontier :
      laterMemory.nextBlock = earlierMemory.nextBlock)
    (agreement :
      earlierMemory.AgreesAt laterMemory block) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields scalarBytes laterMemory block where
  toEmbeddedConstructorRelation :=
    relation.toEmbeddedConstructorRelation.ofAgreesAt frontier agreement
  headerRead := relation.headerRead.ofAgreesAt agreement

/--
Transport a constructor block through a later world and a concrete memory that
preserves every pre-existing block.
-/
theorem transport
    {ids : ProjectionHeaderClight.Identifiers}
    {earlier :
      BlockEmbedding sourceNext earlierTargetNext}
    {later :
      BlockEmbedding laterSourceNext laterTargetNext}
    {header : LeanCodegen.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorBlockRelation ids earlier header objectFields
        usizeFields scalarBytes earlierMemory block)
    (extension : earlier.Extends later)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    EmbeddedConstructorBlockRelation ids later header objectFields
      usizeFields scalarBytes laterMemory block where
  toEmbeddedConstructorRelation :=
    relation.toEmbeddedConstructorRelation.transport extension preservation
  headerRead :=
    relation.headerRead.transport relation.layout.validBlock preservation

end EmbeddedConstructorBlockRelation

/--
The reference count of a fresh allocating scalar box is 1: the payload store
at byte 8 leaves the `m_rc` word that `lean_alloc_ctor` stored.
-/
theorem BoxedScalarAllocationMemory.referenceCountRead
    {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) := by
  rcases transition with ⟨headerMemory, header, payloadStore⟩
  rw [Memory.State.load_store_other_same_block payloadStore
      (by right; simp [AllocatingBoxedScalar.payloadOffset, Memory.chunkSize])]
  exact header.referenceCountRead

/--
Constructor-heap correspondence indexed by one finite block embedding: every
source constructor object is related to the block its address maps to by
`EmbeddedConstructorBlockRelation` (tag, object fields, reference count and
header word).
-/
def EmbeddedConstructorHeapRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    (ids : ProjectionHeaderClight.Identifiers)
    (embedding : BlockEmbedding sourceNext targetNext)
    (sourceHeap : LeanCodegen.Runtime.Heap)
    (memory : Memory.State) :
    Prop :=
  ∀ address object objectFields usizeFields scalarBytes,
    sourceHeap address = some object →
      object.payload =
        .constructor objectFields usizeFields scalarBytes →
      EmbeddedConstructorBlockRelation ids embedding object.header objectFields
        usizeFields scalarBytes memory (embedding address)

namespace EmbeddedConstructorHeapRelation

/--
An assignment to reserved generated storage preserves every embedded
constructor heap block.
-/
theorem assignReserved
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {reserved : Block → Prop}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {memory assignedMemory : Memory.State}
    {assignedBlock : Block}
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      EmbeddedConstructorHeapRelation ids embedding sourceHeap memory)
    (heapBelow :
      ∀ address object,
        sourceHeap address = some object →
          address < sourceNext)
    (separated : embedding.Avoids reserved)
    (assignedReserved : reserved assignedBlock)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    EmbeddedConstructorHeapRelation ids embedding sourceHeap assignedMemory := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  apply
    (relation address object objectFields usizeFields scalarBytes
      lookup payload).assignOther
  · intro equal
    apply separated address (heapBelow address object lookup)
    exact equal ▸ assignedReserved
  · exact assignment

/--
Freeing ranges confined to reserved generated storage preserves every
embedded constructor in the source heap.
-/
theorem freeListReserved
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {reserved : Block → Prop}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {memory freed : Memory.State}
    {ranges : List (Block × Int × Int)}
    (relation :
      EmbeddedConstructorHeapRelation ids embedding sourceHeap memory)
    (heapBelow :
      ∀ address object,
        sourceHeap address = some object →
          address < sourceNext)
    (separated : embedding.Avoids reserved)
    (rangesReserved :
      ∀ range ∈ ranges, reserved range.1)
    (freedEquation :
      memory.freeList ranges = some freed) :
    EmbeddedConstructorHeapRelation ids embedding sourceHeap freed := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  apply
    (relation address object objectFields usizeFields scalarBytes
      lookup payload).ofAgreesAt
  · exact memory.nextBlock_freeList freedEquation
  · apply memory.freeList_agreesAt_of_blocks_ne
    · intro range member equal
      apply separated address (heapBelow address object lookup)
      rw [equal]
      exact rangesReserved range member
    · exact freedEquation

/--
Transport a complete represented constructor heap through an extending world.
The heap-bound premise identifies every represented object block as an old
image of the earlier embedding.
-/
theorem transport
    {ids : ProjectionHeaderClight.Identifiers}
    {earlier :
      BlockEmbedding sourceNext earlierTargetNext}
    {later :
      BlockEmbedding laterSourceNext laterTargetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {earlierMemory laterMemory : Memory.State}
    (relation :
      EmbeddedConstructorHeapRelation ids earlier sourceHeap earlierMemory)
    (heapBelow :
      ∀ address object,
        sourceHeap address = some object →
          address < sourceNext)
    (extension : earlier.Extends later)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    EmbeddedConstructorHeapRelation ids later sourceHeap laterMemory := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  have below : address < sourceNext :=
    heapBelow address object lookup
  have represented :=
    (relation address object objectFields usizeFields scalarBytes
      lookup payload).transport extension preservation
  rw [extension.toBlock_eq below]
  exact represented

end EmbeddedConstructorHeapRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Partially initialized constructors in an evolving block world

The generated C allocator creates a constructor header before the sequence of
`lean_ctor_set` calls has initialized every object field. This module enriches
the byte-exact prefix relation with evidence that each source object field is
already allocated in the current finite block-embedding world.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
An exact initialized constructor prefix whose source fields belong to one
finite allocation world.
-/
structure EmbeddedConstructorPrefixRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    (ids : ProjectionHeaderClight.Identifiers)
    (embedding : BlockEmbedding sourceNext targetNext)
    (tag : Nat)
    (objectFields : List SourceValue)
    (initialized : Nat)
    (memory : Memory.State)
    (block : Block) : Prop where
  validBlock : memory.validBlock block
  tagFits : tag < UInt32.size
  tagRead :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat tag))
  initialized_le : initialized ≤ objectFields.length
  objectFieldWritable :
    ∀ index,
      index < objectFields.length →
        memory.validAccess .int64 block
            (Int.ofNat (8 + 8 * index)) .writable =
          true
  objectFieldRead :
    ∀ index sourceValue,
      index < initialized →
      objectFields[index]? = some sourceValue →
        ∃ targetValue,
          EmbeddedValueRelation embedding sourceValue targetValue ∧
            Memory.dereference
              (ProjectionHeaderClight.objectPointerType ids)
              memory block
              (Layout.constructorObjectFieldOffset index)
              .full targetValue
  objectFieldsAllocated :
    ∀ (index : Nat) (sourceValue : SourceValue),
      objectFields[index]? = some sourceValue →
        ValueAllocatedBelow sourceNext sourceValue

namespace EmbeddedConstructorPrefixRelation

/--
Transport an initialized constructor prefix through a later world and a
concrete memory that preserves every pre-existing block.
-/
theorem transport
    {ids : ProjectionHeaderClight.Identifiers}
    {earlier :
      BlockEmbedding sourceNext earlierTargetNext}
    {later :
      BlockEmbedding laterSourceNext laterTargetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {initialized : Nat}
    {earlierMemory laterMemory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorPrefixRelation ids earlier tag objectFields
        initialized earlierMemory block)
    (extension : earlier.Extends later)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    EmbeddedConstructorPrefixRelation ids later tag objectFields
      initialized laterMemory block where
  validBlock :=
    preservation.validBlock relation.validBlock
  tagFits := relation.tagFits
  tagRead := by
    have tagRead := relation.tagRead
    unfold Memory.dereference at tagRead ⊢
    rw [← preservation.dereferenceLocation
      relation.validBlock
      ProjectionHeaderClight.signedIntType
      Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8)]
    exact tagRead
  initialized_le := relation.initialized_le
  objectFieldWritable := by
    intro index inside
    rw [← (preservation.agrees block relation.validBlock).validAccess
      .int64 (Int.ofNat (8 + 8 * index)) .writable]
    exact relation.objectFieldWritable index inside
  objectFieldRead := by
    intro index sourceValue before field
    rcases relation.objectFieldRead index sourceValue before field with
      ⟨targetValue, represented, read⟩
    refine
      ⟨targetValue, represented.transport extension, ?_⟩
    unfold Memory.dereference at read ⊢
    rw [← preservation.dereferenceLocation
      relation.validBlock
      (ProjectionHeaderClight.objectPointerType ids)
      (Layout.constructorObjectFieldOffset index)
      .full]
    exact read
  objectFieldsAllocated := by
    intro index sourceValue field
    exact
      ValueAllocatedBelow.mono
        extension.sourceBound
        (relation.objectFieldsAllocated index sourceValue field)

/-- Assignment in another target block preserves an embedded prefix. -/
theorem assignOther
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {initialized : Nat}
    {memory assignedMemory : Memory.State}
    {constructorBlock assignedBlock : Block}
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      EmbeddedConstructorPrefixRelation ids embedding tag objectFields
        initialized memory constructorBlock)
    (different : assignedBlock ≠ constructorBlock)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    EmbeddedConstructorPrefixRelation ids embedding tag objectFields
      initialized assignedMemory constructorBlock where
  validBlock := by
    rw [Memory.State.validBlock,
      Memory.nextBlock_assignLocation assignment]
    exact relation.validBlock
  tagFits := relation.tagFits
  tagRead :=
    Memory.assign_preserves_other_dereference
      different assignment relation.tagRead
  initialized_le := relation.initialized_le
  objectFieldWritable := by
    intro index inside
    rw [Memory.validAccess_assignLocation assignment]
    exact relation.objectFieldWritable index inside
  objectFieldRead := by
    intro index sourceValue before field
    rcases relation.objectFieldRead index sourceValue before field with
      ⟨targetValue, represented, read⟩
    exact
      ⟨targetValue, represented,
        Memory.assign_preserves_other_dereference
          different assignment read⟩
  objectFieldsAllocated := relation.objectFieldsAllocated

/--
One exact object-field assignment advances an embedded constructor prefix.
-/
theorem advance
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {initialized : Nat}
    {sourceValue : SourceValue}
    {targetValue : Value}
    {memory assignedMemory : Memory.State}
    {block : Block}
    {composites : CompositeEnvironment}
    (relation :
      EmbeddedConstructorPrefixRelation ids embedding tag objectFields
        initialized memory block)
    (initializedFit : initialized < 256)
    (field : objectFields[initialized]? = some sourceValue)
    (represented :
      EmbeddedValueRelation embedding sourceValue targetValue)
    (isObject : LeanCodegen.Runtime.Value.IsObject sourceValue)
    (assignment :
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset initialized)
        .full targetValue assignedMemory) :
    EmbeddedConstructorPrefixRelation ids embedding tag objectFields
      (initialized + 1) assignedMemory block where
  validBlock := by
    rw [Memory.State.validBlock,
      Memory.nextBlock_assignLocation assignment]
    exact relation.validBlock
  tagFits := relation.tagFits
  tagRead :=
    objectFieldAssignment_preserves_tagRead
      initializedFit assignment relation.tagRead
  initialized_le := by
    have inBounds := (List.getElem?_eq_some_iff.mp field).1
    omega
  objectFieldWritable := by
    intro index inside
    rw [Memory.validAccess_assignLocation assignment]
    exact relation.objectFieldWritable index inside
  objectFieldRead := by
    intro index readSource before readField
    by_cases earlier : index < initialized
    · rcases relation.objectFieldRead index readSource earlier readField with
        ⟨readTarget, readRepresented, read⟩
      exact
        ⟨readTarget, readRepresented,
          objectFieldAssignment_preserves_earlierFieldRead
            initializedFit earlier assignment read⟩
    · have same : index = initialized := by
        omega
      subst index
      have source_eq : readSource = sourceValue :=
        Option.some.inj (readField.symm.trans field)
      subst readSource
      refine ⟨targetValue, represented, ?_⟩
      apply objectFieldAssignment_readback
      · exact represented.canonicalFor_objectPointer isObject _ _
      · exact assignment
  objectFieldsAllocated := relation.objectFieldsAllocated

/-- A fully initialized embedded prefix is an embedded constructor. -/
theorem embeddedConstructorRelation
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {tag : Nat}
    {objectFields : List SourceValue}
    {initialized : Nat}
    {memory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorPrefixRelation ids embedding tag objectFields
        initialized memory block)
    (allInitialized : initialized = objectFields.length) :
    EmbeddedConstructorRelation ids embedding tag objectFields memory block
    where
  layout := {
    validBlock := relation.validBlock
    tagFits := relation.tagFits
    tagRead := relation.tagRead
    objectFieldRead := by
      intro index sourceValue field
      rcases
          relation.objectFieldRead index sourceValue
            (by
              have inBounds := (List.getElem?_eq_some_iff.mp field).1
              omega)
            field with
        ⟨targetValue, represented, read⟩
      exact ⟨targetValue, represented.representation, read⟩
  }
  objectFieldsAllocated := relation.objectFieldsAllocated

end EmbeddedConstructorPrefixRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
