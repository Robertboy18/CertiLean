/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Main
public import CertiLean.Simulation.Concrete.Main.Ops

/-!
# Concrete generated-main header

The LP64 instance of the generated-main inline header with its layout and scalar
laws.
-/

@[expose] public section

/-!
## Concrete LP64 generated-main inline header

This module resolves the shared generated-main header identifiers through the
LP64 context and constructs the exact three-composite CompCert
layout environment:

1. the Lean object header;
2. the constructor wrapper and payload array;
3. the once-cell structure.
-/

namespace CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- Shared identifiers selected by the LP64 context. -/
def identifiers : InlineHeaderClight.Identifiers where
  projection := {
    objectComposite := LP64ClightContext.sourceIdentifier "lean_object"
    ctorComposite := LP64ClightContext.sourceIdentifier "lean_ctor_object"
    referenceCountField := LP64ClightContext.sourceIdentifier "m_rc"
    scalarSizeField := LP64ClightContext.sourceIdentifier "m_cs_sz"
    otherField := LP64ClightContext.sourceIdentifier "m_other"
    tagField := LP64ClightContext.sourceIdentifier "m_tag"
    headerField := LP64ClightContext.sourceIdentifier "m_header"
    objectsField := LP64ClightContext.sourceIdentifier "m_objs"
    objectParameter := LP64ClightContext.sourceIdentifier "o"
    indexParameter := LP64ClightContext.sourceIdentifier "i"
    offsetParameter := LP64ClightContext.sourceIdentifier "offset"
    callTemporary := LP64ClightContext.freshIdentifier 0
    toCtor := LP64ClightContext.sourceIdentifier "lean_to_ctor"
    objectPointerData :=
      LP64ClightContext.sourceIdentifier "lean_ctor_obj_cptr"
    objectGet := LP64ClightContext.sourceIdentifier "lean_ctor_get"
    usizeGet := LP64ClightContext.sourceIdentifier "lean_ctor_get_usize"
    uint8Get := LP64ClightContext.sourceIdentifier "lean_ctor_get_uint8"
    uint16Get := LP64ClightContext.sourceIdentifier "lean_ctor_get_uint16"
    uint32Get := LP64ClightContext.sourceIdentifier "lean_ctor_get_uint32"
    uint64Get := LP64ClightContext.sourceIdentifier "lean_ctor_get_uint64"
    floatGet := LP64ClightContext.sourceIdentifier "lean_ctor_get_float"
    float32Get :=
      LP64ClightContext.sourceIdentifier "lean_ctor_get_float32"
  }
  isScalar := LP64ClightContext.sourceIdentifier "lean_is_scalar"
  unbox := LP64ClightContext.sourceIdentifier "lean_unbox"
  pointerTag := LP64ClightContext.sourceIdentifier "lean_ptr_tag"
  objectTag := LP64ClightContext.sourceIdentifier "lean_obj_tag"
  unboxTemporary := LP64ClightContext.freshIdentifier 0
  pointerTagTemporary := LP64ClightContext.freshIdentifier 1
  isScalarTemporary := LP64ClightContext.freshIdentifier 2
  resultParameter := LP64ClightContext.sourceIdentifier "r"
  inlineCallTemporary := LP64ClightContext.freshIdentifier 0
  secondCallTemporary := LP64ClightContext.freshIdentifier 1
  unboxUInt32 := LP64ClightContext.sourceIdentifier "lean_unbox_uint32"
  resultIsOk :=
    LP64ClightContext.sourceIdentifier "lean_io_result_is_ok"
  resultGetValue :=
    LP64ClightContext.sourceIdentifier "lean_io_result_get_value"

/-- The inline-header identifiers of the LP64 context are `identifiers`. -/
@[simp]
theorem identifiers_eq :
    InlineHeaderClight.identifiers LP64ClightContext.context =
      .ok identifiers := by
  rfl

/-- The Lean object type of the LP64 context is the object type of `identifiers`. -/
@[simp]
theorem leanObjectType_eq :
    LP64ClightContext.context.leanObjectType =
      InlineHeaderClight.objectType identifiers := by
  rfl

/-- The LP64 target has 64-bit pointers. -/
@[simp]
theorem pointerBits_eq :
    LP64ClightContext.context.target.pointerBits = 64 := by
  rfl

/-- `LP64ClightContext.sourceIdentifier` maps different names to different identifiers. -/
theorem sourceIdentifier_ne
    {left right : String}
    (different : left ≠ right) :
    LP64ClightContext.sourceIdentifier left ≠
      LP64ClightContext.sourceIdentifier right := by
  intro equality
  exact different (LP64ClightContext.sourceIdentifier_injective equality)

/-- The constructor composite and the object composite of `identifiers` are different identifiers. -/
theorem ctorComposite_ne_objectComposite :
    identifiers.projection.ctorComposite ≠
      identifiers.projection.objectComposite := by
  apply sourceIdentifier_ne
  decide

/-- The once-cell composite of the LP64 context differs from the object composite of `identifiers`. -/
theorem onceCell_ne_objectComposite :
    LP64ClightContext.onceCellIdentifiers.composite ≠
      identifiers.projection.objectComposite := by
  apply sourceIdentifier_ne
  decide

/-- The once-cell composite of the LP64 context differs from the constructor composite of `identifiers`. -/
theorem onceCell_ne_ctorComposite :
    LP64ClightContext.onceCellIdentifiers.composite ≠
      identifiers.projection.ctorComposite := by
  apply sourceIdentifier_ne
  decide

/-- Concrete layout environment of the exact replacement runtime header. -/
def compositeEnvironment : CompositeEnvironment :=
  CompositeEnvironment.set
    (CompositeEnvironment.set
      (ConcreteTypeLayout.Projection.objectEnvironment
        identifiers.projection)
      identifiers.projection.ctorComposite
      (ConcreteTypeLayout.Projection.ctorLayout
        identifiers.projection))
    LP64ClightContext.onceCellIdentifiers.composite
    (ConcreteTypeLayout.OnceCell.layout
      LP64ClightContext.onceCellIdentifiers)

/-- In the object environment extended with the constructor layout, the once-cell composite definition of the LP64
context has the layout `ConcreteTypeLayout.OnceCell.layout`. -/
theorem onceCellComposite_layout :
    compositeOfDefinition
        (CompositeEnvironment.set
          (ConcreteTypeLayout.Projection.objectEnvironment
            identifiers.projection)
          identifiers.projection.ctorComposite
          (ConcreteTypeLayout.Projection.ctorLayout
            identifiers.projection))
        (OnceCellClight.composite
          LP64ClightContext.onceCellIdentifiers) =
      .ok
        (ConcreteTypeLayout.OnceCell.layout
          LP64ClightContext.onceCellIdentifiers) := by
  simp [compositeOfDefinition, OnceCellClight.composite,
    OnceCellClight.signedIntType, ConcreteTypeLayout.OnceCell.layout,
    ConcreteTypeLayout.Projection.objectEnvironment,
    CompositeEnvironment.set, onceCell_ne_objectComposite,
    onceCell_ne_ctorComposite, completeMembers, completeType, memberType,
    memberIsPadding,
    alignOfComposite, sizeOfComposite, sizeOfStruct, bitSizeOfStruct,
    nextField, bitAlignmentOf, bitSizeOf,
    CertiLean.CompCert.V318.Concrete.alignOf,
    CertiLean.CompCert.V318.Concrete.sizeOf, align, bytesOfBits,
    alignAttribute, Clight.noAttr, rankOfMembers, rankOfType]
  decide

/--
The exact composite list produced by the replacement runtime header builds
the concrete environment above.
-/
theorem build_compositeEnvironment :
    buildCompositeEnvironment
        (InlineHeaderClight.compositeTypes identifiers ++
          [OnceCellClight.composite
            LP64ClightContext.onceCellIdentifiers]) =
      .ok compositeEnvironment := by
  change
    buildCompositeEnvironment [
        identifiers.projection.composite,
        ProjectionHeaderClight.ctorComposite identifiers.projection,
        OnceCellClight.composite
          LP64ClightContext.onceCellIdentifiers] =
      .ok compositeEnvironment
  rw [buildCompositeEnvironment, addCompositeDefinitions]
  rw [ConcreteTypeLayout.Projection.objectComposite_layout]
  change
    addCompositeDefinitions
        (ConcreteTypeLayout.Projection.objectEnvironment
          identifiers.projection)
        [ProjectionHeaderClight.ctorComposite identifiers.projection,
          OnceCellClight.composite
            LP64ClightContext.onceCellIdentifiers] =
      .ok compositeEnvironment
  rw [addCompositeDefinitions,
    ConcreteTypeLayout.Projection.ctorComposite_layout
      identifiers.projection ctorComposite_ne_objectComposite]
  change
    addCompositeDefinitions
        (CompositeEnvironment.set
          (ConcreteTypeLayout.Projection.objectEnvironment
            identifiers.projection)
          identifiers.projection.ctorComposite
          (ConcreteTypeLayout.Projection.ctorLayout
            identifiers.projection))
        [OnceCellClight.composite
          LP64ClightContext.onceCellIdentifiers] =
      .ok compositeEnvironment
  simp only [addCompositeDefinitions]
  rw [onceCellComposite_layout]
  rfl

end CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution

/-- The generated-main header identifiers selected by the LP64 context
(`Program.GeneratedMainInlineHeader.identifiers`). Every namespace below `Clight1Execution`
refers to them as `ids`. -/
abbrev ids : CertiLean.EmitC.GeneratedMain.InlineHeaderClight.Identifiers :=
  CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution

/-!
## Concrete scalar laws for the generated-main inline header

This module evaluates the LP64 casts and integer operations used by the
generated-main helper chain. The statements are phrased directly in the
concrete Clight model so they can be supplied to the source-stage execution
constructors without an additional transport layer.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation
open CertiLean.CompCert.V318.Concrete.Runtime (taggedWord)

/-- Pointer-to-word cast for a tagged immediate on LP64. -/
theorem boxedUInt32PointerCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : UInt32) :
    (clightModel program runtime).cast
        (.long (taggedWord value.toNat))
        (InlineHeaderClight.objectPointerType ids)
        LeanObjectTagClight.uint64Type memory =
      some (.long (taggedWord value.toNat)) := by
  rfl

/-- Shifting the exact tagged word right by one recovers its payload word. -/
theorem boxedUInt32Shift
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : UInt32) :
    (clightModel program runtime).binary .shiftRight
        (.long (taggedWord value.toNat))
        LeanObjectTagClight.uint64Type
        ((clightModel program runtime).intValue (UInt32.ofNat 1))
        LeanObjectTagClight.signedIntType memory =
  some (.long (UInt64.ofNat value.toNat)) := by
  simp [clightModel, Scalar.binary, Scalar.shift,
    FixedWord.shiftRight, FixedWord.unsigned, FixedWidth.unsigned, FixedWidth.shiftRight?,
    FixedWidth.unsignedShiftRight,
    LeanObjectTagClight.uint64Type, LeanObjectTagClight.signedIntType,
    classifyShift, typeConversion, removeAttributes, changeAttributes]
  apply UInt64.toNat.inj
  simp only [Word64.ofBits, UInt64.toNat_ofBitVec,
    BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec,
    taggedWord_uint32_toNat, UInt32.toNat_toUInt64,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

/-- The `lean_unbox` return conversion preserves its 64-bit result. -/
theorem unboxedUInt32LongCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : UInt32) :
    (clightModel program runtime).cast
        (.long (UInt64.ofNat value.toNat))
        LeanObjectTagClight.uint64Type
        LeanObjectTagClight.uint64Type memory =
      some (.long (UInt64.ofNat value.toNat)) := by
  rfl

/-- The outer inline wrapper truncates the recovered payload to the original word. -/
theorem unboxedUInt32ResultCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : UInt32) :
    (clightModel program runtime).cast
        (.long (UInt64.ofNat value.toNat))
        LeanObjectTagClight.uint64Type
        LeanObjectTagClight.uint32Type memory =
      some (.int value) := by
  simp [clightModel, Scalar.cast, classifyCast,
    LeanObjectTagClight.uint64Type, LeanObjectTagClight.uint32Type,
    Word64.toInt, Word64.lowWord]

/--
The generated `ret` assignment preserves the 32-bit word returned by
`lean_unbox_uint32` when converting from `uint32_t` to C `int`.
-/
theorem uint32ToSignedIntCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : UInt32) :
    (clightModel program runtime).cast
        (.int value)
        LeanObjectTagClight.uint32Type
        EntryAdapter.signedIntType memory =
      some (.int value) := by
  rfl

/-- An ordinary heap object pointer is unchanged by an object-pointer cast. -/
theorem objectPointerIdentityCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).cast
        (.pointer block offset)
        (InlineHeaderClight.objectPointerType ids)
        (InlineHeaderClight.objectPointerType ids) memory =
      some (.pointer block offset) := by
  rfl

/-- A tagged object word is unchanged by an object-pointer cast. -/
theorem taggedObjectPointerIdentityCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (word : UInt64) :
    (clightModel program runtime).cast
        (.long word)
        (InlineHeaderClight.objectPointerType ids)
        (InlineHeaderClight.objectPointerType ids) memory =
      some (.long word) := by
  rfl

/--
A value certified as a `lean_object *` representation is unchanged by the
same-type return cast used by the projection helpers.
-/
theorem canonicalObjectPointerIdentityCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : Value)
    (canonical :
      CertiLean.CompCert.V318.Concrete.Scalar.CanonicalFor
        (InlineHeaderClight.objectPointerType ids)
        value) :
    (clightModel program runtime).cast
        value
        (InlineHeaderClight.objectPointerType ids)
        (InlineHeaderClight.objectPointerType ids) memory =
      some value := by
  exact
    CertiLean.CompCert.V318.Concrete.Scalar.cast_canonical
      (Memory.scalarContext program.composites)
      (memory := memory)
      canonical

/-- `lean_to_ctor` preserves the concrete heap pointer while changing its C type. -/
theorem objectToCtorPointerCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).cast
        (.pointer block offset)
        ids.projection.objectPointerType
        (ProjectionHeaderClight.ctorPointerType ids.projection) memory =
      some (.pointer block offset) := by
  rfl

/-- The `lean_to_ctor` return conversion preserves the concrete pointer. -/
theorem ctorPointerIdentityCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).cast
        (.pointer block offset)
        (ProjectionHeaderClight.ctorPointerType ids.projection)
        (ProjectionHeaderClight.ctorPointerType ids.projection) memory =
      some (.pointer block offset) := by
  rfl

/-- The literal zero argument of `lean_ctor_get` converts exactly to `uint32_t`. -/
theorem zeroToUInt32Cast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).cast
        ((clightModel program runtime).intValue (UInt32.ofNat 0))
        LeanObjectTagClight.signedIntType
        LeanObjectTagClight.uint32Type memory =
      some (.int (UInt32.ofNat 0)) := by
  rfl

/-- The result constructor tag is preserved by the header's `uint8_t` return cast. -/
theorem resultTagReturnCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (view : GeneratedMainRuntimeContract.IOResultView Value) :
    (clightModel program runtime).cast
        (.int view.tag)
        LeanObjectTagClight.signedIntType
        LeanObjectTagClight.uint8Type memory =
      some (.int view.tag) := by
  cases view <;>
    rfl

/-- The tag comparison is the canonical `_Bool` word for the result view. -/
theorem resultTagComparisonValue
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (view : GeneratedMainRuntimeContract.IOResultView Value) :
    (clightModel program runtime).binary .equal
        (.int view.tag)
        LeanObjectTagClight.uint8Type
        ((clightModel program runtime).intValue (UInt32.ofNat 0))
        LeanObjectTagClight.signedIntType memory =
      some (CertiLean.CompCert.V318.Concrete.Scalar.valueOfBool view.isOk) := by
  cases view <;>
    rfl

/-- A canonical comparison result is unchanged by conversion to C `_Bool`. -/
theorem comparisonToBoolCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (truth : Bool) :
    (clightModel program runtime).cast
        (Scalar.valueOfBool truth)
        LeanObjectTagClight.signedIntType
        InlineHeaderClight.boolType memory =
      some (Scalar.valueOfBool truth) := by
  cases truth <;>
    rfl

/-- The canonical C `_Bool` word tests as its originating Boolean. -/
theorem boolValueOfBool
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (truth : Bool) :
    (clightModel program runtime).boolValue
        (CertiLean.CompCert.V318.Concrete.Scalar.valueOfBool truth)
        InlineHeaderClight.boolType memory =
      some truth := by
  cases truth <;>
    rfl

/--
The word-size test `sizeof(void*) == 4` of `lean_unbox_uint32` compares the
LP64 `size_t` value 8 with the `int` 4 and yields the C false word.
-/
theorem wordSizeComparison
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).binary .equal
        ((clightModel program runtime).sizeValue
          ((clightModel program runtime).sizeOf
            RuntimeHeaderClight.voidPointerType))
        LeanObjectTagClight.uint64Type
        ((clightModel program runtime).intValue (UInt32.ofNat 4))
        LeanObjectTagClight.signedIntType memory =
      some (.int Word32.zero) := by
  rfl

/-- The false word of the word-size test selects the LP64 branch. -/
theorem wordSizeTestFalse
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).boolValue (.int Word32.zero)
        LeanObjectTagClight.signedIntType memory =
      some false := by
  rfl

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar

/-!
## Concrete layout laws for generated-main helper execution

This module connects the pinned Lean object representation to the exact
Clight field and pointer operations used by the generated-main inline header.
It also transports represented `IO.Result` values across internal calls that
preserve pre-existing memory blocks.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/-- The composite environment of the generated-main inline header,
`Program.GeneratedMainInlineHeader.compositeEnvironment`. -/
abbrev composites : CompositeEnvironment :=
  Program.GeneratedMainInlineHeader.compositeEnvironment

/-- The exact generated object-tag lookup is byte four, bits 24 through 31. -/
theorem resultTagFieldOffset :
    FieldLayout.structFieldOffset composites
        ids.projection.objectComposite ids.projection.tagField =
      some
        (Runtime.Layout.packedHeaderOffset, .bits .i32 .unsigned 24 8) := by
  set_option maxRecDepth 10000 in
    rfl

/-- Specialize the exact tag offset to a checked program using this header. -/
theorem modelResultTagFieldOffset
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (composites_eq : program.composites = composites) :
    (clightModel program runtime).structFieldOffset
        ids.projection.objectComposite ids.projection.tagField =
      some
        (Runtime.Layout.packedHeaderOffset, .bits .i32 .unsigned 24 8) := by
  change
    FieldLayout.structFieldOffset program.composites
        ids.projection.objectComposite ids.projection.tagField =
      some
        (Runtime.Layout.packedHeaderOffset, .bits .i32 .unsigned 24 8)
  rw [composites_eq]
  exact resultTagFieldOffset

/-- The exact generated constructor-object array starts at byte eight. -/
theorem ctorObjectsFieldOffset :
    FieldLayout.structFieldOffset composites
        ids.projection.ctorComposite ids.projection.objectsField =
      some (Runtime.Layout.constructorObjectsOffset, .full) := by
  set_option maxRecDepth 10000 in
    rfl

/-- Specialize the exact payload-array offset to a checked program. -/
theorem modelCtorObjectsFieldOffset
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (composites_eq : program.composites = composites) :
    (clightModel program runtime).structFieldOffset
        ids.projection.ctorComposite ids.projection.objectsField =
      some (Runtime.Layout.constructorObjectsOffset, .full) := by
  change
    FieldLayout.structFieldOffset program.composites
        ids.projection.ctorComposite ids.projection.objectsField =
      some (Runtime.Layout.constructorObjectsOffset, .full)
  rw [composites_eq]
  exact ctorObjectsFieldOffset

/-- An represented result remains represented after preserving old blocks. -/
theorem result_preserved
    {result : Value}
    {memory later : Memory.State}
    {view : GeneratedMainRuntimeContract.IOResultView Value}
    (representation : Result ids.projection result memory view)
    (preservation : memory.PreservesExistingBlocks later) :
    Result ids.projection result later view := by
  rcases representation with
    ⟨block, offset, result_eq, valid, tag, payload, payloadCanonical⟩
  refine
    ⟨block, offset, result_eq, preservation.validBlock valid, ?_, ?_,
      payloadCanonical⟩
  · unfold Memory.dereference at tag ⊢
    rw [← preservation.dereferenceLocation valid
      ProjectionHeaderClight.signedIntType
      (Offset.add offset Runtime.Layout.packedHeaderOffset)
      (.bits .i32 .unsigned 24 8)]
    exact tag
  · unfold Memory.dereference at payload ⊢
    rw [← preservation.dereferenceLocation valid
      ids.projection.objectPointerType
      (Offset.add offset Runtime.Layout.constructorObjectsOffset)
      .full]
    exact payload

/--
Storing into a block distinct from the represented result preserves the
result's exact tag and payload reads.

This is the form needed by generated `main`: the callback object lives in a
heap block, while the assignment target is the separately allocated `res`
local.
-/
theorem result_preserved_by_assignment
    {result : Value}
    {memory assignedMemory : Memory.State}
    {view : GeneratedMainRuntimeContract.IOResultView Value}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (representation : Result ids.projection result memory view)
    (resultBlockDistinct :
      ∀ offset, result ≠ .pointer assignedBlock offset)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    Result ids.projection result assignedMemory view := by
  rcases representation with
    ⟨block, offset, result_eq, valid, tag, payload, payloadCanonical⟩
  have different : assignedBlock ≠ block := by
    intro equal
    subst assignedBlock
    exact resultBlockDistinct offset result_eq
  have frontier :
      assignedMemory.nextBlock = memory.nextBlock :=
    Memory.nextBlock_assignLocation assignment
  refine
    ⟨block, offset, result_eq, ?_, ?_, ?_, payloadCanonical⟩
  · unfold Memory.State.validBlock at valid ⊢
    rw [frontier]
    exact valid
  · exact
      Memory.assign_preserves_other_dereference
        different assignment tag
  · exact
      Memory.assign_preserves_other_dereference
        different assignment payload

/-- Aggregate object l-values evaluate by reference at their own address. -/
theorem objectStructByReference
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).dereference
        ids.projection.objectType
        memory block offset
        (clightModel program runtime).fullBitfield
        ((clightModel program runtime).pointerValue block offset) := by
  rfl

/-- Constructor aggregate l-values evaluate by reference at their address. -/
theorem ctorStructByReference
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).dereference
        (ProjectionHeaderClight.ctorType ids.projection)
        memory block offset
        (clightModel program runtime).fullBitfield
        ((clightModel program runtime).pointerValue block offset) := by
  rfl

/-- The flexible constructor object array evaluates to its byte-eight address. -/
theorem objectArrayByReference
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).dereference
        (ProjectionHeaderClight.objectArrayType ids.projection)
        memory block
        (Offset.add offset Runtime.Layout.constructorObjectsOffset)
        (clightModel program runtime).fullBitfield
        ((clightModel program runtime).pointerValue block
          (Offset.add offset Runtime.Layout.constructorObjectsOffset)) := by
  rfl

/-- Array-to-pointer conversion preserves the concrete byte-eight address. -/
theorem objectArrayToPointerCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).cast
        ((clightModel program runtime).pointerValue block
          (Offset.add offset Runtime.Layout.constructorObjectsOffset))
        (ProjectionHeaderClight.objectArrayType ids.projection)
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        memory =
      some
        ((clightModel program runtime).pointerValue block
          (Offset.add offset Runtime.Layout.constructorObjectsOffset)) := by
  rfl

/-- Adding constructor index zero preserves the payload-slot address. -/
theorem objectPointerIndexZero
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (offset : Offset) :
    (clightModel program runtime).binary .add
        ((clightModel program runtime).pointerValue block
          (Offset.add offset Runtime.Layout.constructorObjectsOffset))
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        ((clightModel program runtime).intValue (UInt32.ofNat 0))
        ProjectionHeaderClight.uint32Type memory =
      some
        ((clightModel program runtime).pointerValue block
          (Offset.add offset Runtime.Layout.constructorObjectsOffset)) := by
  change
    Scalar.binary (Memory.scalarContext program.composites) .add
        (.pointer block (Offset.add offset Runtime.Layout.constructorObjectsOffset))
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        (.int (UInt32.ofNat 0))
        ProjectionHeaderClight.uint32Type memory =
      some
        (.pointer block (Offset.add offset Runtime.Layout.constructorObjectsOffset))
  simp only [Scalar.binary, Scalar.add, classifyAdd, typeConversion,
    removeAttributes, changeAttributes, Scalar.addPointerInt,
    Scalar.scaledOffset, Scalar.offsetOfWord32,
    Memory.scalarContext, Scalar.Context.sizeOf,
    ProjectionHeaderClight.objectPointerPointerType,
    ObjectHeaderIdentifiers.objectPointerType,
    ObjectHeaderIdentifiers.objectType,
    ProjectionHeaderClight.uint32Type]
  simp [FixedWord.mul, FixedWord.repr, Word32.toLong, FixedWord.add,
    FixedWord.ofBits, Word64.ofBits, FixedWidth.mul, FixedWidth.add]

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout
