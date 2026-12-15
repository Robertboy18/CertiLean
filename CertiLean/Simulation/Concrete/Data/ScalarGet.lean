/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Getter
import CertiLean.Simulation.Concrete.Data.Setter
import CertiLean.Simulation.Concrete.Data.ScalarLoad

/-!
# The reads of the scalar getters on CompCert 3.18

* `ConstructorSetter.scalarGetFunction_body_identifiers` and
  `ConstructorSetter.usizeGetFunction_body_identifiers`: the bodies of the Clight1
  `lean_ctor_get_<T>`, at every result type, and of `lean_ctor_get_usize` at the
  accessor identifiers of the assembled header, whose parameters and call temporary are
  distinct.
* `scalarGetRead`: at the data pointer `(block, 8)` and an `offset` below `2 ^ 32`,
  the read `*((T *) ((unsigned char *) $t + offset))` of `lean_ctor_get_<T>` executes
  for every result type `T` with the value of the dereference at byte `8 + offset`.
* `usizeGetRead`: at the data pointer `(block, 8)` and an index `i` below `2 ^ 32`,
  the read `*((size_t *) ($t + i))` of `lean_ctor_get_usize` executes with the value
  of the dereference at byte `8 + 8 * i`.
* `EmbeddedConstructorScalarHeapRelation.scalarGetRead`: for a source scalar
  projection at word index `wordIndex` and byte `offset` of an object at
  `address`, the read of `lean_ctor_get_<T>` at the data pointer of the object's
  block and the offset `8 * wordIndex + offset` executes at the field's Clight type,
  for every field type by one statement, and yields the related target value.
* `EmbeddedConstructorScalarHeapRelation.usizeGetRead`: for a source `size_t`
  projection at index `index`, the read of `lean_ctor_get_usize` at the data
  pointer and the index `index` yields the word.
* `uint32LocalBlock_exists`, `EmbeddedConstructorScalarHeapRelation.scalarGetRead_satisfiable`
  and `EmbeddedConstructorScalarHeapRelation.usizeGetRead_satisfiable`: the premises of the
  two reads above are met together, in one memory, from every memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.Clight1.InternalExecution
open CertiLean.EmitC.GeneratedMain

/--
The read of `lean_ctor_get_<T>` at every result type `type`: when `$t` holds the data
pointer `(block, 8)` and the block of `offset` holds an `offset` below `2 ^ 32`, the byte
pointer, the sum and the typed pointer are `(block, 8 + offset)`, and the read yields the
value of the dereference at `type` there.
-/
def scalarGetRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {offset : Nat}
    {loadedValue : Value}
    (type : Clight.CType)
    (fit : offset < UInt32.size)
    (offsetRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.offsetParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat offset)))
    (load :
      Memory.dereference type memory block (ScalarSetRuntimeLayer.scalarOffset offset)
        .full loadedValue) :
    Clight1Execution.Getter.ScalarReadExecution (clightModel program runtime) ids type
      locals memory (.pointer block (Offset.ofInt 8)) (.int (UInt32.ofNat offset))
      loadedValue where
  bytePointerValue := .pointer block (Offset.ofInt 8)
  fieldPointerValue := .pointer block (ScalarSetRuntimeLayer.scalarOffset offset)
  resultBlock := block
  resultOffset := ScalarSetRuntimeLayer.scalarOffset offset
  offsetParameter := offsetRead
  bytePointerCast := rfl
  byteAddition := by
    have arithmetic :
        FixedWord.add (Offset.ofInt 8)
            (Scalar.scaledOffset 1
              (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat offset))) =
          ScalarSetRuntimeLayer.scalarOffset offset := by
      have computed := dataOffset_add_scaledOffset 1 offset fit (by decide)
      rw [Nat.one_mul] at computed
      exact computed
    have step :
        (clightModel program runtime).binary .add (.pointer block (Offset.ofInt 8))
            ProjectionHeaderClight.bytePointerType (.int (UInt32.ofNat offset))
            ProjectionHeaderClight.uint32Type memory =
          some (.pointer block
            (FixedWord.add (Offset.ofInt 8)
              (Scalar.scaledOffset 1
                (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat offset))))) :=
      rfl
    rw [step, arithmetic]
  typedPointerCast := rfl
  load := load

/--
The read of `lean_ctor_get_usize`: when `$t` holds the data pointer `(block, 8)` and the
block of `i` holds an index below `2 ^ 32`, the sum and the typed pointer are
`(block, 8 + 8 * i)`, and the read yields the value of the dereference at `size_t` there.
-/
def usizeGetRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {block : Block}
    {index : Nat}
    {loadedValue : Value}
    (fit : index < UInt32.size)
    (indexRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.indexParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat index)))
    (load :
      Memory.dereference ProjectionHeaderClight.uint64Type memory block
        (Layout.constructorObjectFieldOffset index) .full loadedValue) :
    Clight1Execution.Getter.USizeReadExecution (clightModel program runtime) ids
      locals memory (.pointer block (Offset.ofInt 8)) (.int (UInt32.ofNat index))
      loadedValue where
  wordPointerValue := .pointer block (Layout.constructorObjectFieldOffset index)
  resultBlock := block
  resultOffset := Layout.constructorObjectFieldOffset index
  indexParameter := indexRead
  pointerAddition := by
    have arithmetic :
        FixedWord.add (Offset.ofInt 8)
            (Scalar.scaledOffset 8
              (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat index))) =
          Layout.constructorObjectFieldOffset index :=
      dataOffset_add_scaledOffset 8 index fit (by decide)
    have step :
        (clightModel program runtime).binary .add (.pointer block (Offset.ofInt 8))
            (ProjectionHeaderClight.objectPointerPointerType ids.projection)
            (.int (UInt32.ofNat index)) ProjectionHeaderClight.uint32Type memory =
          some (.pointer block
            (FixedWord.add (Offset.ofInt 8)
              (Scalar.scaledOffset 8
                (Scalar.offsetOfWord32 .unsigned (UInt32.ofNat index))))) :=
      rfl
    rw [step, arithmetic]
  typedPointerCast := rfl
  load := load

/--
The read of `lean_ctor_get_<T>` for a source scalar projection, for every field type by
one statement: at the data pointer of the object's block and the offset
`8 * wordIndex + offset` past the object fields, below `2 ^ 32` and a multiple of the
field's width, the read at the field's Clight type yields the target value related to the
projected scalar.
-/
def EmbeddedConstructorScalarHeapRelation.scalarGetRead
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {blocks : SourceAddress → Block}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {wordIndex offset : Nat} {type : Lean.Expr} {scalar : SourceScalar}
    {fieldType : ScalarFieldType} {target : Value}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (projection : CertiLean.Runtime.ScalarProjection .little wordIndex offset type
      (.heap address) source source (.scalar scalar))
    (typed : fieldType.supported.expr = type)
    (relation : ValueRelation blocks (.scalar scalar) target)
    (alignedOffset :
      offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
    (fit : 8 * wordIndex + offset < UInt32.size)
    (offsetRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.offsetParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat (8 * wordIndex + offset)))) :
    Clight1Execution.Getter.ScalarReadExecution (clightModel program runtime) ids
      (ScalarSetHeaderClight.clightValueType fieldType) locals memory
      (.pointer (embedding address) (Offset.ofInt 8))
      (.int (UInt32.ofNat (8 * wordIndex + offset))) target :=
  _root_.CertiLean.CompCert.V318.Concrete.Runtime.scalarGetRead _ fit offsetRead
    (scalarHeap.scalarProjectionDereference projection typed relation alignedOffset
      (by
        have value := ScalarSetRuntimeLayer.scalarOffset_intOfNat _ fit
        have equal := Int.ofNat.inj value
        omega)
      (by
        have chunk :
            Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) ≤ 8 := by
          cases fieldType <;> decide
        have size : UInt32.size = 4294967296 := rfl
        have power : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        omega))

/--
The read of `lean_ctor_get_usize` for a source `size_t` projection at index `index`
below `2 ^ 32`: at the data pointer of the object's block, the read yields the word.
-/
def EmbeddedConstructorScalarHeapRelation.usizeGetRead
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {index : Nat} {word : UInt64}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ConstructorSetterClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (projection : CertiLean.Runtime.USizeProjection index (.heap address) source source
      (.scalar (.usize word)))
    (fit : index < UInt32.size)
    (indexRead :
      LocalRead (clightModel program runtime) locals memory
        ids.projection.indexParameter ProjectionHeaderClight.uint32Type
        (.int (UInt32.ofNat index))) :
    Clight1Execution.Getter.USizeReadExecution (clightModel program runtime) ids
      locals memory (.pointer (embedding address) (Offset.ofInt 8))
      (.int (UInt32.ofNat index)) (.long word) :=
  _root_.CertiLean.CompCert.V318.Concrete.Runtime.usizeGetRead fit indexRead
    (scalarHeap.usizeProjectionDereference projection
      (by
        have value := ScalarSetRuntimeLayer.usizeOffset_intOfNat _ fit
        have equal := Int.ofNat.inj value
        omega)
      (by
        have size : UInt32.size = 4294967296 := rfl
        have power : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        omega))

/--
From every memory, allocating a block of four bytes and storing a word there gives a
memory in which that block is valid and holds the word at offset `0` as an `unsigned int`:
the memory of a `uint32_t` parameter bound at function entry.
-/
theorem uint32LocalBlock_exists
    (program : CheckedProgram) (memory : Memory.State) (word : UInt32) :
    ∃ (block : Block) (stored : Memory.State),
      stored.validBlock block ∧
      Memory.dereference ProjectionHeaderClight.uint32Type stored block Offset.zero .full
        (.int word) := by
  have valid := Memory.State.allocate_validAccess memory 0 4 .int32 0 .writable
    (by decide) (by decide) (by decide)
  obtain ⟨stored, storedEquation⟩ :=
    (memory.allocate 0 4).1.store_exists_of_validAccess .int32 (memory.allocate 0 4).2 0
      (.int word) valid
  refine ⟨(memory.allocate 0 4).2, stored, ?_, ?_⟩
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store storedEquation]
    exact Memory.State.allocate_validBlock_new memory 0 4
  · have assignment :
        Memory.assign program.composites ProjectionHeaderClight.uint32Type
          (memory.allocate 0 4).1 (memory.allocate 0 4).2 Offset.zero .full (.int word)
          stored := by
      show Memory.State.storePointer _ .int32 _ Offset.zero (.int word) = some stored
      unfold Memory.State.storePointer
      have small : Offset.zero.toNat + Memory.chunkSize .int32 ≤ 2 ^ 64 := by decide
      simp only [small, ↓reduceIte]
      exact storedEquation
    exact Memory.assign_readback_of_canonical rfl (by rfl) assignment

open Lean.Compiler.LCNF in
/--
The premises of `EmbeddedConstructorScalarHeapRelation.scalarGetRead` are met together
from every memory and at every accessor identifiers: a `uint32_t` block holding `0`, bound
to the `offset` parameter, followed by the allocation of a constructor with one scalar byte,
gives the scalar heap relation, the `UInt8` projection at word `0` and offset `0` of the zero
byte, the related target `0`, the alignment, the bound `8 * 0 + 0 < 2 ^ 32`, and the read of
the `offset` parameter as `8 * 0 + 0`, all in the final memory.
-/
theorem EmbeddedConstructorScalarHeapRelation.scalarGetRead_satisfiable
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ConstructorSetterClight.Identifiers) (memory : Memory.State) :
    ∃ (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
        (finalMemory : Memory.State) (address : SourceAddress)
        (locals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap finalMemory ∧
        CertiLean.Runtime.ScalarProjection .little 0 0 ScalarFieldType.uint8.supported.expr
          (.heap address) source source (.scalar (.uint8 0)) ∧
        ValueRelation allocation.embedding.toBlock (.scalar (.uint8 0)) (.int 0) ∧
        0 % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk .uint8) = 0 ∧
        8 * 0 + 0 < UInt32.size ∧
        Nonempty (LocalRead (clightModel program runtime) locals finalMemory
          ids.projection.offsetParameter ProjectionHeaderClight.uint32Type
          (.int (UInt32.ofNat (8 * 0 + 0)))) := by
  obtain ⟨block, stored, valid, dereference⟩ :=
    uint32LocalBlock_exists program memory (UInt32.ofNat (8 * 0 + 0))
  let info : CtorInfo := { name := .anonymous, cidx := 0, size := 0, usize := 0, ssize := 1 }
  let entry : BlockAllocation := {
    sourceNext := 0
    targetNext := stored.nextBlock
    embedding := {
      toBlock := fun _ => .one
      maps_below := fun below => absurd below (Nat.not_lt_zero _)
      injective_below := fun below => absurd below (Nat.not_lt_zero _) } }
  obtain ⟨finalMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition stored info.cidx info.size info.usize
      info.ssize
  have preservation := ConstructorAllocationMemory.preservesExistingBlocks transition
  refine ⟨entry.extend, (CertiLean.Runtime.State.empty.allocateConstructor info []).1,
    finalMemory, CertiLean.Runtime.State.empty.next,
    (ClightSemantics.emptyLocalEnvironment _).set ids.projection.offsetParameter
      (block, ProjectionHeaderClight.uint32Type), ?_, ?_, .uint8 0, rfl, by decide,
    ⟨{ block := block
       lookup := ClightSemantics.LocalEnvironment.set_self _ _ _
       dereference := ?_ }⟩⟩
  · refine EmbeddedConstructorScalarHeapRelation.ofConstructorAllocation (allocation := entry)
      (fun _ _ _ _ _ lookup _ => ?_) (fun _ _ lookup => ?_) rfl rfl transition rfl rfl
      (by decide)
    · simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup
    · simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup
  · exact .constructor (CertiLean.Runtime.State.allocateConstructor_lookup _ _ _) rfl rfl rfl
      rfl (by decide) rfl
  · have moved := preservation.dereferenceLocation valid ProjectionHeaderClight.uint32Type
      Offset.zero .full
    unfold Memory.dereference at dereference
    show Memory.dereferenceLocation ProjectionHeaderClight.uint32Type finalMemory block
      Offset.zero .full = some (.int (UInt32.ofNat (8 * 0 + 0)))
    rw [← moved]
    exact dereference

open Lean.Compiler.LCNF in
/--
The premises of `EmbeddedConstructorScalarHeapRelation.usizeGetRead` are met together from
every memory and at every accessor identifiers: a `uint32_t` block holding `0`, bound to the
`i` parameter, followed by the allocation of a constructor with one `size_t` field and the
store of the zero word at byte `8`, gives the scalar heap relation, the projection of that
field at index `0`, the bound `0 < 2 ^ 32`, and the read of the `i` parameter as `0`, all in
the final memory.
-/
theorem EmbeddedConstructorScalarHeapRelation.usizeGetRead_satisfiable
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ConstructorSetterClight.Identifiers) (memory : Memory.State) :
    ∃ (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
        (finalMemory : Memory.State) (address : SourceAddress)
        (locals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap finalMemory ∧
        CertiLean.Runtime.USizeProjection 0 (.heap address) source source
          (.scalar (.usize 0)) ∧
        0 < UInt32.size ∧
        Nonempty (LocalRead (clightModel program runtime) locals finalMemory
          ids.projection.indexParameter ProjectionHeaderClight.uint32Type
          (.int (UInt32.ofNat 0))) := by
  obtain ⟨block, stored, valid, dereference⟩ :=
    uint32LocalBlock_exists program memory (UInt32.ofNat 0)
  let info : CtorInfo := { name := .anonymous, cidx := 0, size := 0, usize := 1, ssize := 0 }
  let entry : BlockAllocation := {
    sourceNext := 0
    targetNext := stored.nextBlock
    embedding := {
      toBlock := fun _ => .one
      maps_below := fun below => absurd below (Nat.not_lt_zero _)
      injective_below := fun below => absurd below (Nat.not_lt_zero _) } }
  obtain ⟨headerMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition stored info.cidx info.size info.usize
      info.ssize
  have writable := ConstructorAllocationMemory.scalarSuffixWritable transition .int64 0
    (by decide) (by decide)
  obtain ⟨finalMemory, stored'⟩ :=
    headerMemory.store_exists_of_validAccess .int64 stored.nextBlock (Int.ofNat (8 + 8 * 0 + 0))
      (.long 0) writable
  have relation : ConstructorScalarRelation [] [0] [] finalMemory stored.nextBlock := {
    usizeRead := fun index word field => by
      obtain ⟨rfl, rfl⟩ : index = 0 ∧ word = 0 := by
        cases index with
        | zero => exact ⟨rfl, (Option.some.inj field).symm⟩
        | succ index => simp at field
      change finalMemory.load .int64 stored.nextBlock (Int.ofNat (8 + 8 * 0 + 0)) = _
      rw [Memory.State.load_store_same stored']
      rfl
    scalarRead := fun _ _ field => by simp at field }
  have preservation :=
    (ConstructorAllocationMemory.preservesExistingBlocks transition).store
      (Nat.lt_irrefl _) stored'
  refine ⟨entry.extend, (CertiLean.Runtime.State.empty.allocateConstructor info []).1,
    finalMemory, CertiLean.Runtime.State.empty.next,
    (ClightSemantics.emptyLocalEnvironment _).set ids.projection.indexParameter
      (block, ProjectionHeaderClight.uint32Type), ?_,
    .constructor (CertiLean.Runtime.State.allocateConstructor_lookup _ _ _) rfl
      (Nat.le_refl _) rfl, by decide,
    ⟨{ block := block
       lookup := ClightSemantics.LocalEnvironment.set_self _ _ _
       dereference := ?_ }⟩⟩
  rotate_left
  · have moved := preservation.dereferenceLocation valid ProjectionHeaderClight.uint32Type
      Offset.zero .full
    unfold Memory.dereference at dereference
    show Memory.dereferenceLocation ProjectionHeaderClight.uint32Type finalMemory block
      Offset.zero .full = some (.int (UInt32.ofNat 0))
    rw [← moved]
    exact dereference
  intro address object objectFields usizeFields scalarBytes lookup payload
  by_cases same : address = 0
  · subst same
    simp only [Option.some.injEq, CertiLean.Runtime.State.allocateConstructor,
      CertiLean.Runtime.State.allocate,
      CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.insert_self] at lookup
    subst lookup
    simp only [CertiLean.Runtime.HeapObject.initialConstructor] at payload
    cases payload
    exact relation
  · simp [CertiLean.Runtime.State.allocateConstructor, CertiLean.Runtime.State.allocate,
      CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.insert_other _ _ _ _ same,
      CertiLean.Runtime.Heap.empty] at lookup

namespace ConstructorSetter

open CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter
open CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter

/-- The body of the Clight1 `lean_ctor_get_<T>` at the identifiers of the assembled header. -/
theorem scalarGetFunction_body_identifiers (type : Clight.CType) :
    (Clight1Header.scalarGetFunction identifiers type).body =
      .sequence (Clight1Execution.Projection.objectPointerDataCall identifiers.projection)
        (.return (some (scalarLocation identifiers type))) :=
  scalarGetFunction_body _ type
    (by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide)
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _)
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _)

/-- The body of the Clight1 `lean_ctor_get_usize` at the identifiers of the assembled header. -/
theorem usizeGetFunction_body_identifiers :
    (Clight1Header.usizeGetFunction identifiers).body =
      .sequence (Clight1Execution.Projection.objectPointerDataCall identifiers.projection)
        (.return (some (usizeLocation identifiers))) :=
  usizeGetFunction_body _
    (by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide)
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _)
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _)

end ConstructorSetter

end CertiLean.CompCert.V318.Concrete.Runtime
