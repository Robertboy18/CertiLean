/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Cases.ObjTag
import LeanCodegen.Simulation.Concrete.Inline
import LeanCodegen.Simulation.Concrete.Layers.Union

/-!
# Operational runtime layer for the adapted `lean_is_scalar`

Under `-DLEAN_COMPCERT` the header declares `lean_is_scalar` without a body,
so in the concrete CompCert 3.18 model a call to it is an
`EF_external "lean_is_scalar"` transition. `extend` adds exactly the
transitions of `Call` to any runtime interface; the added relation is finite
and indexed by exact CompCert arguments, so it can be inverted
(`call_cases`). `extend` and the theorems below that execute the helper hold
for every base interface, with no premise on its own `lean_is_scalar`
transitions.

`spec` shows that the concrete model with this layer satisfies
`AdaptedHeader.IsScalarSpec`. The scalar and heap branches of every header
function that tests for scalars can therefore execute against the stock
CompCert value semantics; no pointer-to-integer arithmetic is evaluated.
The truth tests generated code applies to the helper's result are computed
by the stock semantics as well (`boolValue_one`, `boolValue_zero`).

`objectTagHeapCallee` and `objectTagTaggedCallee` are the complete heap and
scalar executions of `lean_obj_tag` in this model under CompCert's
`function_entry2`, for any program containing the header slice
(`ObjectTagSlice`). `pointerTagBody` and `taggedFrames` prove the
`lean_ptr_tag` body and the entry frames from stock CompCert 3.18 semantics.
The only assumption in these executions is the `lean_is_scalar` transition
`Call` of the adapted header.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
The external-call relation assumed for the out-of-line `lean_is_scalar` of
the adapted header. It has exactly two transitions, both without events and
without a memory change:

* a CompCert integer `Vlong word` with `word` odd returns 1;
* a CompCert pointer `Vptr block offset` with `offset` even returns 0.

Any other argument (an even integer, a pointer at an odd offset, `Vint`,
`Vundef`, a float) has no transition, so no execution in this model depends
on what the helper would return there.

What is assumed: the verified program is linked with
a C helper whose body is the original test
`((size_t)(o) & 1) == 1`, and every block whose pointer is passed to the
helper starts at an even machine address.

Why this holds on the target machine. The helper reads nothing but its
argument register and has no side effect, so memory is unchanged and there is
no event. An integer argument is the machine word itself, so an odd word
gives 1; generated code only passes the words `2 * n + 1` built by
`lean_box`. A pointer argument is the machine address of its block plus
`offset`. Generated code only passes pointers to Lean objects, and the Lean
4.35.0 runtime places every object at a multiple of 8: `lean_alloc_small_object`
takes mimalloc blocks, which are at least 8-byte aligned, and its build without
mimalloc returns a 16-byte aligned `malloc` block advanced by one `size_t`;
`lean_alloc_object` takes large objects from the same allocators; and the
object compactor rounds every object in a compacted region up to
`sizeof(void*)`. An even offset from such a base is an even word, so the
helper returns 0.

CertiCoq's verified garbage collector specifies its `test_int_or_ptr` helper
the same way (`test_int_or_ptr_spec` in CertiGraph's `CertiGC/gc_spec.v`);
its `valid_int_or_ptr` admits odd integers and pointers whose two low offset
bits are clear. This relation needs only the low bit, the one
`lean_is_scalar` tests.
-/
inductive Call (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | tagged
      {memory : Memory.State}
      {word : UInt64}
      (odd : word % 2 = 1) :
      Call base AdaptedHeader.isScalar [.long word] memory base.emptyTrace
        (.int (UInt32.ofNat 1)) memory
  | heap
      {memory : Memory.State}
      {block : Block}
      {offset : Offset}
      (even : offset % 2 = 0) :
      Call base AdaptedHeader.isScalar [.pointer block offset] memory
        base.emptyTrace (.int (UInt32.ofNat 0)) memory

/-- Extend a runtime interface with the adapted helper. -/
def extend (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (Call base)

/-- The helper has exactly the two transitions of `Call`. -/
theorem call_cases
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      Call base external arguments memory trace result finalMemory) :
    external = AdaptedHeader.isScalar ∧
      trace = base.emptyTrace ∧
      finalMemory = memory ∧
      ((∃ word : UInt64,
          arguments = [.long word] ∧ word % 2 = 1 ∧
            result = .int (UInt32.ofNat 1)) ∨
        (∃ (block : Block) (offset : Offset),
          arguments = [.pointer block offset] ∧ offset % 2 = 0 ∧
            result = .int (UInt32.ofNat 0))) := by
  cases call with
  | tagged odd =>
      exact ⟨rfl, rfl, rfl, .inl ⟨_, rfl, odd, rfl⟩⟩
  | heap even =>
      exact ⟨rfl, rfl, rfl, .inr ⟨_, _, rfl, even, rfl⟩⟩

/-- The helper's result and final memory are determined by its arguments. -/
theorem call_deterministic
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory leftMemory rightMemory : Memory.State}
    {leftTrace rightTrace : base.Trace}
    {leftResult rightResult : Value}
    (left :
      Call base external arguments memory leftTrace leftResult leftMemory)
    (right :
      Call base external arguments memory rightTrace rightResult
        rightMemory) :
    leftTrace = rightTrace ∧ leftResult = rightResult ∧
      leftMemory = rightMemory := by
  cases left <;> cases right <;> exact ⟨rfl, rfl, rfl⟩

/-- `lean_box payload` is an odd word. -/
theorem taggedWord_odd (payload : Nat) :
    UInt64.ofNat (2 * payload + 1) % 2 = 1 := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_mod, UInt64.toNat_ofNat]

/-- The helper returns 1 on a tagged scalar, by the assumed `Call.tagged`. -/
theorem tagged_external
    {base : Runtime.Interface}
    {memory : Memory.State}
    (payload : Nat) :
    (extend base).externalCall AdaptedHeader.isScalar
      [.long (UInt64.ofNat (2 * payload + 1))] memory base.emptyTrace
      (.int (UInt32.ofNat 1)) memory :=
  externalCall_externalUnion_right (.tagged (taggedWord_odd payload))

/-- The helper returns 0 on a heap object pointer, by the assumed `Call.heap`. -/
theorem heap_external
    {base : Runtime.Interface}
    {memory : Memory.State}
    (block : Block) :
    (extend base).externalCall AdaptedHeader.isScalar
      [.pointer block Offset.zero] memory base.emptyTrace
      (.int (UInt32.ofNat 0)) memory :=
  externalCall_externalUnion_right (.heap (by decide))

/--
The concrete CompCert 3.18 model whose runtime includes the helper satisfies
the abstract external-call specification of the adapted header. Both cases are
the assumed transitions of `Call`.
-/
theorem spec
    (program : CheckedProgram)
    (base : Runtime.Interface) :
    AdaptedHeader.IsScalarSpec (clightModel program (extend base)) where
  tagged payload _memory :=
    tagged_external payload
  heap block _memory :=
    heap_external block

/-- `if (lean_is_scalar(o))` takes its then-branch on the result 1. -/
theorem boolValue_one
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).boolValue
        (.int (UInt32.ofNat 1)) AdaptedHeader.uint8Type memory =
      some true :=
  Scalar.boolValue_int (Memory.scalarContext program.composites)
    (type := AdaptedHeader.uint8Type) rfl (UInt32.ofNat 1) memory

/-- `if (lean_is_scalar(o))` takes its else-branch on the result 0. -/
theorem boolValue_zero
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).boolValue
        (.int (UInt32.ofNat 0)) AdaptedHeader.uint8Type memory =
      some false :=
  Scalar.boolValue_int (Memory.scalarContext program.composites)
    (type := AdaptedHeader.uint8Type) rfl (UInt32.ofNat 0) memory

/-- `lean_unbox` shifts the tagged word of `payload` back to `payload`. -/
theorem unbox_taggedWord
    (payload : Nat)
    (payload_lt : payload < 2 ^ 63) :
    Word64.ofBits
        (FixedWidth.unsignedShiftRight
          (UInt64.ofNat (2 * payload + 1)).toBitVec 1) =
      UInt64.ofNat payload := by
  apply UInt64.toNat_inj.mp
  simp only [Word64.ofBits, FixedWidth.unsignedShiftRight,
    UInt64.toNat_ofBitVec, BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec,
    UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

/-- The `lean_unbox` shift of CompCert 3.18 on the tagged word of `payload`. -/
theorem shift_taggedWord
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat)
    (payload_lt : payload < 2 ^ 63) :
    (clightModel program runtime).binary .shiftRight
        (.long (UInt64.ofNat (2 * payload + 1)))
        (.long .unsigned Clight.noAttr) (.int (UInt32.ofNat 1))
        (.int .i32 .signed Clight.noAttr) memory =
      some (.long (UInt64.ofNat payload)) := by
  have step :
      (clightModel program runtime).binary .shiftRight
          (.long (UInt64.ofNat (2 * payload + 1)))
          (.long .unsigned Clight.noAttr) (.int (UInt32.ofNat 1))
          (.int .i32 .signed Clight.noAttr) memory =
        some
          (.long
            (Word64.ofBits
              (FixedWidth.unsignedShiftRight
                (UInt64.ofNat (2 * payload + 1)).toBitVec 1))) :=
    rfl
  rw [step, unbox_taggedWord payload payload_lt]

/-- The `size_t` to `unsigned` return cast of `lean_obj_tag` keeps the payload. -/
theorem cast_payload_uint32
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat) :
    (clightModel program runtime).cast (.long (UInt64.ofNat payload))
        (.long .unsigned Clight.noAttr) (.int .i32 .unsigned Clight.noAttr)
        memory =
      some (.int (UInt32.ofNat payload)) := by
  have step :
      (clightModel program runtime).cast (.long (UInt64.ofNat payload))
          (.long .unsigned Clight.noAttr) (.int .i32 .unsigned Clight.noAttr)
          memory =
        some (.int (Word64.toInt .i32 .unsigned (UInt64.ofNat payload))) :=
    rfl
  rw [step]
  simp [Word64.toInt, Word32.cast, Word64.lowWord]

open LeanObjectTagClight in
/--
Every scalar-branch operator fact of `lean_obj_tag` holds in the concrete
CompCert 3.18 model with the adapted header, for each payload below `2^32`:
the helper returns 1 on the tagged word (the assumed `Call.tagged`)
and its truth test is true, and the `lean_unbox` cast and shift and the final
return cast compute the payload.
-/
theorem taggedOperators
    (program : CheckedProgram)
    (base : Runtime.Interface)
    (ids : Identifiers)
    (memory : Memory.State)
    {payload : Nat}
    (payload_lt_uint32 : payload < UInt32.size) :
    TaggedScalarOperatorExecution (clightModel program (extend base)) ids
      payload memory where
  payload_lt_uint32 := payload_lt_uint32
  pointerCast := rfl
  scalarTest := tagged_external payload
  boolTrue := boolValue_one program (extend base) memory
  shift :=
    shift_taggedWord program (extend base) memory payload (by
      have size_eq : UInt32.size = 2 ^ 32 := rfl
      omega)
  unboxReturnCast := rfl
  objectTagReturnCast :=
    cast_payload_uint32 program (extend base) memory payload


section ObjectTag

open LeanObjectTagClight

/--
What a checked program must contain for the `lean_obj_tag` slice of the
adapted header to run under `function_entry2`: the five definitions of
`ProgramInputCertificate` under uniquely named globals, the checked
`lean_object` layout, and the identifier separations that hold for the
pinned header.
-/
structure ObjectTagSlice (program : CheckedProgram) (ids : Identifiers) :
    Prop where
  certificate : ProgramInputCertificate program.input ids
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  objectLayout :
    program.composites ids.objectComposite =
      some (ConcreteTypeLayout.ObjectTag.objectLayout ids)
  parameter_ne_isScalarTemporary :
    ids.objectParameter ≠ ids.isScalarTemporary
  parameter_ne_pointerTagTemporary :
    ids.objectParameter ≠ ids.pointerTagTemporary
  parameter_ne_unboxTemporary :
    ids.objectParameter ≠ ids.unboxTemporary
  tagField_ne_referenceCountField :
    ids.tagField ≠ ids.referenceCountField
  tagField_ne_scalarSizeField : ids.tagField ≠ ids.scalarSizeField
  tagField_ne_otherField : ids.tagField ≠ ids.otherField

/-- The `m_tag` bitfield of the checked layout: byte four, bits 24 to 31. -/
theorem tagFieldOffset_of_layout
    {program : CheckedProgram}
    {ids : Identifiers}
    (objectLayout :
      program.composites ids.objectComposite =
        some (ConcreteTypeLayout.ObjectTag.objectLayout ids))
    (tagField_ne_referenceCountField :
      ids.tagField ≠ ids.referenceCountField)
    (tagField_ne_scalarSizeField : ids.tagField ≠ ids.scalarSizeField)
    (tagField_ne_otherField : ids.tagField ≠ ids.otherField)
    (runtime : Runtime.Interface) :
    (clightModel program runtime).structFieldOffset ids.objectComposite
        ids.tagField =
      some (Offset.ofInt 4, .bits .i32 .unsigned 24 8) := by
  show FieldLayout.structFieldOffset program.composites _ _ = _
  simp [FieldLayout.structFieldOffset, objectLayout,
    ConcreteTypeLayout.ObjectTag.objectLayout, Concrete.fieldOffset,
    fieldOffsetFrom, objectComposite, memberName, layoutField, nextField,
    signedIntType, bitAlignmentOf, bitSizeOf,
    LeanCodegen.CompCert.V318.Concrete.alignOf,
    LeanCodegen.CompCert.V318.Concrete.sizeOf, bitAlignmentOfIntSize,
    bitSizeOfIntSize, alignAttribute, Clight.noAttr, align, floor,
    tagField_ne_referenceCountField, tagField_ne_scalarSizeField,
    tagField_ne_otherField]
  rfl

/-- The `m_tag` bitfield of a program containing the slice. -/
theorem ObjectTagSlice.tagFieldOffset
    {program : CheckedProgram}
    {ids : Identifiers}
    (slice : ObjectTagSlice program ids)
    (runtime : Runtime.Interface) :
    (clightModel program runtime).structFieldOffset ids.objectComposite
        ids.tagField =
      some (Offset.ofInt 4, .bits .i32 .unsigned 24 8) :=
  tagFieldOffset_of_layout slice.objectLayout
    slice.tagField_ne_referenceCountField slice.tagField_ne_scalarSizeField
    slice.tagField_ne_otherField runtime

/-- A read of the unsigned 8-bit `m_tag` bitfield yields a word below 256. -/
theorem tagRead_lt
    {memory : Memory.State}
    {block : Block}
    {offset : Offset}
    {word : UInt32}
    (read :
      Memory.dereference signedIntType memory block offset
        (.bits .i32 .unsigned 24 8) (.int word)) :
    word.toNat < 256 := by
  unfold Memory.dereference Memory.dereferenceLocation at read
  simp only [signedIntType, Memory.State.loadPointer_eq] at read
  split at read
  · split at read
    · simp only [Option.some.injEq, Value.int.injEq] at read
      subst read
      simp [Memory.extractBitfield, FixedWidth.zeroExtend,
        FixedWidth.unsignedShiftRight]
      omega
    · simp at read
  · simp at read

/-- The `int` to `uint8_t` return cast of `lean_ptr_tag` keeps a tag word. -/
theorem cast_tag_uint8
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    {word : UInt32}
    (word_lt : word.toNat < 256) :
    (clightModel program runtime).cast (.int word) signedIntType uint8Type
        memory =
      some (.int word) := by
  show some (Value.int (Word32.cast .i8 .unsigned word)) = _
  congr 2
  apply UInt32.toNat_inj.mp
  simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]
  omega

/-- The `uint8_t` to `unsigned` return cast of `lean_obj_tag` is the identity. -/
theorem cast_uint8_uint32
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (word : UInt32) :
    (clightModel program runtime).cast (.int word) uint8Type uint32Type
        memory =
      some (.int word) := by
  rfl

/--
The exact body of `lean_ptr_tag` under `function_entry2`, on a heap object
pointer `Vptr block 0` whose `m_tag` bitfield holds `tag`: entry binds the
parameter as a temporary and leaves memory unchanged, the field load reads
`tag`, and the `uint8_t` return cast keeps it.
-/
def pointerTagBody
    {program : CheckedProgram}
    {ids : Identifiers}
    (slice : ObjectTagSlice program ids)
    (runtime : Runtime.Interface)
    {memory : Memory.State}
    {block : Block}
    {tag : Nat}
    (tagRead :
      Memory.dereference signedIntType memory block (Offset.ofInt 4)
        (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag))) :
    PointerTagBodyExecution (clightModel program runtime)
      (Clight2FunctionEntry program runtime) ids
      (.pointer block Offset.zero) (.int (UInt32.ofNat tag)) memory where
  locals := ClightSemantics.emptyLocalEnvironment _
  temps :=
    (ClightSemantics.emptyTempEnvironment _).set ids.objectParameter
      (Value.pointer block Offset.zero)
  block := block
  offset := Offset.zero
  fieldDelta := Offset.ofInt 4
  fieldBitfield := .bits .i32 .unsigned 24 8
  loadedValue := .int (UInt32.ofNat tag)
  entry := by
    refine .intro ?_ ?_ ?_ (.nil _ _) ?_
    · simp [pointerTagFunction]
    · simp [pointerTagFunction]
    · simp [pointerTagFunction]
    · rfl
  parameter := by simp [ClightSemantics.TempEnvironment.set]
  pointerRepresentation := rfl
  structByReference := rfl
  fieldOffset := slice.tagFieldOffset runtime
  fieldLoad := by
    show Memory.dereference signedIntType memory block
      (Offset.add Offset.zero (Offset.ofInt 4)) _ _
    rw [Offset.zero_add]
    exact tagRead
  returnCast := cast_tag_uint8 program runtime memory (tagRead_lt tagRead)
  freeLocals := rfl

/-- Temporaries on entry to `lean_obj_tag` under `function_entry2`. -/
def objectTagEntryTemps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : Identifiers)
    (objectValue : Value) :
    ClightSemantics.TempEnvironment (clightModel program runtime) :=
  (ClightSemantics.createUndefinedTemps _
      (objectTagFunction ids).temporaries).set
    ids.objectParameter objectValue

/--
For every memory `memory` and object value `objectValue`, given an object-tag slice,
`function_entry2` enters `lean_obj_tag` (`objectTagFunction ids`) on `[objectValue]` with `memory`
unchanged, empty locals and the temporaries `objectTagEntryTemps program runtime ids objectValue`.
-/
theorem ObjectTagSlice.objectTagEntry
    {program : CheckedProgram}
    {ids : Identifiers}
    (slice : ObjectTagSlice program ids)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (objectValue : Value) :
    Clight2FunctionEntry program runtime (objectTagFunction ids)
      [objectValue] memory (ClightSemantics.emptyLocalEnvironment _)
      (objectTagEntryTemps program runtime ids objectValue) memory := by
  refine .intro ?_ ?_ ?_ (.nil _ _) ?_
  · simp [objectTagFunction]
  · simp [objectTagFunction]
  · simp [objectTagFunction, slice.parameter_ne_isScalarTemporary,
      slice.parameter_ne_pointerTagTemporary,
      slice.parameter_ne_unboxTemporary]
  · rfl

/--
The entry temporaries `objectTagEntryTemps program runtime ids objectValue` bind the object
parameter `ids.objectParameter` to `objectValue`.
-/
theorem objectTagEntryTemps_parameter
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : Identifiers)
    (objectValue : Value) :
    objectTagEntryTemps program runtime ids objectValue ids.objectParameter =
      some objectValue := by
  simp [objectTagEntryTemps, ClightSemantics.TempEnvironment.set]
  rfl

/--
The `function_entry2` frames of the scalar branch of `lean_obj_tag` on the
tagged word of `payload`: both entries leave memory unchanged and bind the
parameter as a temporary, and both functions have no locals to free.
-/
def taggedFrames
    {program : CheckedProgram}
    {ids : Identifiers}
    (slice : ObjectTagSlice program ids)
    (base : Runtime.Interface)
    (payload : Nat)
    (memory : Memory.State) :
    TaggedScalarExecutionFrames (clightModel program (extend base))
      program.input (Clight2FunctionEntry program (extend base)) ids payload
      memory where
  programCertificate := slice.certificate
  globalEnvironment :=
    (Laws.globalEnvironment program (extend base) memory)
      |>.toProgramGlobalEnvironment slice.namesNodup
  objectTagLocals := ClightSemantics.emptyLocalEnvironment _
  objectTagTemps :=
    objectTagEntryTemps program (extend base) ids
      (taggedScalarObjectValue (clightModel program (extend base)) payload)
  objectTagEntry := slice.objectTagEntry (extend base) memory _
  objectTagParameter := objectTagEntryTemps_parameter program (extend base) ids _
  isScalarTemporary_ne_parameter :=
    Ne.symm slice.parameter_ne_isScalarTemporary
  objectArgumentCast := rfl
  objectTagFreeLocals := rfl
  classifyIsScalar := rfl
  classifyUnbox := rfl
  isScalarLocalAbsent := rfl
  unboxLocalAbsent := rfl
  unboxLocals := ClightSemantics.emptyLocalEnvironment _
  unboxTemps :=
    (ClightSemantics.emptyTempEnvironment _).set ids.objectParameter
      (taggedScalarObjectValue (clightModel program (extend base)) payload)
  unboxEntry := by
    refine .intro ?_ ?_ ?_ (.nil _ _) ?_
    · simp [unboxFunction]
    · simp [unboxFunction]
    · simp [unboxFunction]
    · rfl
  unboxParameter := by simp [ClightSemantics.TempEnvironment.set]
  unboxFreeLocals := rfl

/--
The heap branch of `lean_obj_tag` in the concrete CompCert 3.18 model with
the adapted header and `function_entry2`, on a heap object pointer
`Vptr block 0` whose `m_tag` bitfield holds `tag`. It returns `tag` with
memory unchanged.

Every step is a stock CompCert 3.18 fact proved here except the
`lean_is_scalar` call, which is the assumed external transition
`IsScalarRuntimeLayer.Call.heap` of the adapted header.
-/
def objectTagHeapCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : Identifiers}
    (slice : ObjectTagSlice program ids)
    {callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (extend base))}
    {callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (extend base))}
    {memory : Memory.State}
    {block : Block}
    {tag : Nat}
    (tagRead :
      Memory.dereference signedIntType memory block (Offset.ofInt 4)
        (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)))
    (result : Clight.Ident) :
    RuntimeRefinement.InternalCalleeExecution
      (clightModel program (extend base))
      (Clight2FunctionEntry program (extend base))
      (objectTagFunction ids) (.pointer block Offset.zero)
      (.int (UInt32.ofNat tag)) result callerLocals callerTemps memory
      memory :=
  let globalEnvironment :=
    (Laws.globalEnvironment program (extend base) memory)
      |>.toProgramGlobalEnvironment slice.namesNodup
  let helpers :
      ConcreteHeapHelperExecutions (clightModel program (extend base))
        (Clight2FunctionEntry program (extend base)) ids
        (ClightSemantics.emptyLocalEnvironment _)
        (objectTagEntryTemps program (extend base) ids
          (.pointer block Offset.zero))
        memory (.pointer block Offset.zero) (.int (UInt32.ofNat 0))
        (.int (UInt32.ofNat tag)) := {
    objectParameter :=
      objectTagEntryTemps_parameter program (extend base) ids _
    isScalarTemporary_ne_parameter :=
      Ne.symm slice.parameter_ne_isScalarTemporary
    argumentCast := rfl
    classifyIsScalar := rfl
    isScalarResolution :=
      globalEnvironment.isScalarResolution slice.certificate _ rfl
    pointerTagResolution :=
      globalEnvironment.pointerTagResolution slice.certificate _ rfl
    scalarTest := heap_external block
    pointerTagBody := pointerTagBody slice (extend base) tagRead
  }
  helpers.callee (slice.objectTagEntry (extend base) memory _)
    (boolValue_zero program (extend base) memory)
    (cast_uint8_uint32 program (extend base) memory _) rfl result

/--
The scalar branch of `lean_obj_tag` in the concrete CompCert 3.18 model with
the adapted header and `function_entry2`, on the tagged word of a payload
below `2^32`. It returns the payload with memory unchanged.

Every step is a stock CompCert 3.18 fact proved here (`taggedFrames`,
`taggedOperators`) except the `lean_is_scalar` call, which is the assumed
external transition `IsScalarRuntimeLayer.Call.tagged` of the adapted header.
-/
def objectTagTaggedCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : Identifiers}
    (slice : ObjectTagSlice program ids)
    {payload : Nat}
    (memory : Memory.State)
    (payload_lt_uint32 : payload < UInt32.size)
    (result : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    RuntimeRefinement.InternalCalleeExecution
      (clightModel program (extend base))
      (Clight2FunctionEntry program (extend base))
      (objectTagFunction ids)
      (taggedScalarObjectValue (clightModel program (extend base)) payload)
      (taggedScalarResultValue (clightModel program (extend base)) payload)
      result callerLocals callerTemps memory memory :=
  (taggedFrames slice base payload memory).callee
    (taggedOperators program base ids memory payload_lt_uint32)
    result callerLocals callerTemps

end ObjectTag

end LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
