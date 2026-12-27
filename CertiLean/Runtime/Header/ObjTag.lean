/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.ObjectTagDefinitions
public import CertiLean.Runtime.Header.Value

/-!
# The Clight of `lean_obj_tag`

The runtime-header slice used by the object-tag proof, in the Clight that CompCert 3.18
produces: the `Identifiers` it refers to, the internal helpers `lean_unbox` and
`lean_ptr_tag`, the adapted external `lean_is_scalar` declaration, `lean_obj_tag` with
its temporaries, and the object-header composite. `ProgramInputCertificate`
certifies that the assembled program contains these four definitions, in exactly these forms, and
the composite.

For executions, `ScalarHelperExecutions` and `HeapHelperExecutions` describe the helper
calls reachable from the scalar and heap branches, and `TaggedScalarOperatorExecution`
fixes the model operations of the scalar branch on the 64-bit tagged representation.
`UnboxBodyExecution` and `PointerTagBodyExecution` give the semantic facts of the two
helper bodies, and their `toUnaryReturn` is the one value return
`Clight1.InternalExecution.UnaryReturnExecution` at a single memory.
-/

@[expose] public section

namespace CertiLean.EmitC.LeanObjectTagClight

open CertiLean.CompCert.V318

open CertiLean.EmitC

/-- The 64-bit model value of the tagged word `2 * payload + 1`
(`RuntimeRefinement.taggedObjectWord`) modulo 2^64: the pointer value of the boxed scalar
`payload`. -/
def taggedScalarObjectValue
    (model : ClightSemantics.Model)
    (payload : Nat) : model.Value :=
  model.longValue
    (UInt64.ofNat (RuntimeRefinement.taggedObjectWord payload))

/-- The 32-bit model value 1, the result of `lean_is_scalar` on a tagged scalar. -/
def taggedScalarTrueValue
    (model : ClightSemantics.Model) : model.Value :=
  model.intValue (UInt32.ofNat 1)

/-- The 64-bit model value of `payload` modulo 2^64, the result of `lean_unbox` on the tagged
scalar `payload`. -/
def taggedScalarPayloadValue
    (model : ClightSemantics.Model)
    (payload : Nat) : model.Value :=
  model.longValue (UInt64.ofNat payload)

/-- The 32-bit model value of `payload` modulo 2^32, the `unsigned` result of `lean_obj_tag` on the
tagged scalar `payload`. -/
def taggedScalarResultValue
    (model : ClightSemantics.Model)
    (payload : Nat) : model.Value :=
  model.intValue (UInt32.ofNat payload)

/-- The adapted header's out-of-line `lean_is_scalar` declaration. -/
def isScalarFundef (ids : Identifiers) : Clight.Fundef :=
  AdaptedHeader.isScalarFundef ids.objectPointerType

/-- The four function definitions of the object-tag slice, in order: the adapted external
`lean_is_scalar` and the internal `lean_unbox`, `lean_ptr_tag` and `lean_obj_tag`. -/
def definitions (ids : Identifiers) :
    List (Clight.Ident × Clight.GlobDef) := [
  (ids.isScalar, .function (isScalarFundef ids)),
  (ids.unbox, .function (.internal (unboxFunction ids))),
  (ids.pointerTag, .function (.internal (pointerTagFunction ids))),
  (ids.objectTag, .function (.internal (objectTagFunction ids)))
]

/--
The assembled CompCert program input contains the exact runtime-header slice
used by the object-tag execution proof.
-/
structure ProgramInputCertificate
    (program : Clight.ProgramInput)
    (ids : Identifiers) : Prop where
  compositeMember :
    ids.composite ∈ program.compositeTypes
  isScalarMember :
    (ids.isScalar, .function (isScalarFundef ids)) ∈
      program.definitions
  unboxMember :
    (ids.unbox,
      .function (.internal (unboxFunction ids))) ∈
        program.definitions
  pointerTagMember :
    (ids.pointerTag,
      .function (.internal (pointerTagFunction ids))) ∈
        program.definitions
  objectTagMember :
    (ids.objectTag,
      .function (.internal (objectTagFunction ids))) ∈
        program.definitions

/-- `lean_unbox` has the function type `unsigned long (lean_object *)` (`uint64Type`). -/
theorem unboxFunction_type (ids : Identifiers) :
    ClightSemantics.functionType (unboxFunction ids) =
      ids.unaryFunctionType uint64Type := by
  rfl

/-- `lean_ptr_tag` has the function type `uint8_t (lean_object *)`. -/
theorem pointerTagFunction_type (ids : Identifiers) :
    ClightSemantics.functionType (pointerTagFunction ids) =
      ids.unaryFunctionType uint8Type := by
  rfl

/--
Exactly the helper calls reachable from the scalar branch of
`lean_obj_tag`: the adapted external `lean_is_scalar` and the internal
`lean_unbox`.
-/
structure ScalarHelperExecutions
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (objectValue isScalarValue unboxValue : model.Value) : Type where
  objectParameter :
    temps ids.objectParameter = some objectValue
  objectParameter_after_isScalar :
    (temps.set ids.isScalarTemporary isScalarValue)
        ids.objectParameter =
      some objectValue
  argumentCast :
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType memory =
      some objectValue
  isScalarFunctionValue : model.Value
  unboxFunctionValue : model.Value
  classifyIsScalar :
    model.classifyFunction
        (ids.unaryFunctionType uint8Type) =
      some ([ids.objectPointerType], uint8Type,
        Clight.defaultCallingConvention)
  classifyUnbox :
    model.classifyFunction
        (ids.unaryFunctionType uint64Type) =
      some ([ids.objectPointerType], uint64Type,
        Clight.defaultCallingConvention)
  evalIsScalar :
    ∀ (currentTemps : ClightSemantics.TempEnvironment model),
      ClightSemantics.EvalExpr model locals currentTemps memory
        (functionExpression ids.isScalar ids uint8Type)
        isScalarFunctionValue
  evalUnbox :
    ∀ (currentTemps : ClightSemantics.TempEnvironment model),
      ClightSemantics.EvalExpr model locals currentTemps memory
        (functionExpression ids.unbox ids uint64Type)
        unboxFunctionValue
  findIsScalar :
    model.findFunction isScalarFunctionValue =
      some (isScalarFundef ids)
  findUnbox :
    model.findFunction unboxFunctionValue =
      some (.internal (unboxFunction ids))
  isScalarTraces : List model.Trace
  unboxTraces : List model.Trace
  executeIsScalar :
    ∀ (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (isScalarFundef ids)
          [objectValue]
          (.call (some ids.isScalarTemporary)
            (objectTagFunction ids) locals temps continuation)
          memory)
        isScalarTraces
        (.executing (objectTagFunction ids) .skip continuation
          locals (temps.set ids.isScalarTemporary isScalarValue)
          memory)
  executeUnbox :
    ∀ (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal (unboxFunction ids))
          [objectValue]
          (.call (some ids.unboxTemporary)
            (objectTagFunction ids) locals
            (temps.set ids.isScalarTemporary isScalarValue)
            continuation)
          memory)
        unboxTraces
        (.executing (objectTagFunction ids) .skip continuation
          locals
          ((temps.set ids.isScalarTemporary isScalarValue).set
            ids.unboxTemporary unboxValue)
          memory)

/--
Exactly the helper calls reachable from the heap branch of
`lean_obj_tag`: the adapted external `lean_is_scalar` and the internal
`lean_ptr_tag`.
-/
structure HeapHelperExecutions
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (objectValue isScalarValue pointerTagValue : model.Value) : Type where
  objectParameter :
    temps ids.objectParameter = some objectValue
  objectParameter_after_isScalar :
    (temps.set ids.isScalarTemporary isScalarValue)
        ids.objectParameter =
      some objectValue
  argumentCast :
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType memory =
      some objectValue
  isScalarFunctionValue : model.Value
  pointerTagFunctionValue : model.Value
  classifyIsScalar :
    model.classifyFunction
        (ids.unaryFunctionType uint8Type) =
      some ([ids.objectPointerType], uint8Type,
        Clight.defaultCallingConvention)
  evalIsScalar :
    ∀ (currentTemps : ClightSemantics.TempEnvironment model),
      ClightSemantics.EvalExpr model locals currentTemps memory
        (functionExpression ids.isScalar ids uint8Type)
        isScalarFunctionValue
  evalPointerTag :
    ∀ (currentTemps : ClightSemantics.TempEnvironment model),
      ClightSemantics.EvalExpr model locals currentTemps memory
        (functionExpression ids.pointerTag ids uint8Type)
        pointerTagFunctionValue
  findIsScalar :
    model.findFunction isScalarFunctionValue =
      some (isScalarFundef ids)
  findPointerTag :
    model.findFunction pointerTagFunctionValue =
      some (.internal (pointerTagFunction ids))
  isScalarTraces : List model.Trace
  pointerTagTraces : List model.Trace
  executeIsScalar :
    ∀ (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (isScalarFundef ids)
          [objectValue]
          (.call (some ids.isScalarTemporary)
            (objectTagFunction ids) locals temps continuation)
          memory)
        isScalarTraces
        (.executing (objectTagFunction ids) .skip continuation
          locals (temps.set ids.isScalarTemporary isScalarValue)
          memory)
  executePointerTag :
    ∀ (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal (pointerTagFunction ids))
          [objectValue]
          (.call (some ids.pointerTagTemporary)
            (objectTagFunction ids) locals
            (temps.set ids.isScalarTemporary isScalarValue)
            continuation)
          memory)
        pointerTagTraces
        (.executing (objectTagFunction ids) .skip continuation
          locals
          ((temps.set ids.isScalarTemporary isScalarValue).set
            ids.pointerTagTemporary pointerTagValue)
          memory)

/--
The model operations used by the scalar branch on the pinned 64-bit tagged
representation: the adapted external `lean_is_scalar` call, the truth test
of its result, the exact CompCert operations of the `lean_unbox` body, and
the final return cast of `lean_obj_tag`.

This is the remaining model-specific boundary: the surrounding Clight
evaluation and control flow are proved from these individual facts.
-/
structure TaggedScalarOperatorExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (payload : Nat)
    (memory : model.Memory) : Prop where
  payload_lt_uint32 :
    payload < UInt32.size
  pointerCast :
    model.cast (taggedScalarObjectValue model payload)
        ids.objectPointerType uint64Type memory =
      some (taggedScalarObjectValue model payload)
  scalarTest :
    model.externalCall AdaptedHeader.isScalar
      [taggedScalarObjectValue model payload] memory model.emptyTrace
      (taggedScalarTrueValue model) memory
  boolTrue :
    model.boolValue (taggedScalarTrueValue model) uint8Type memory =
      some true
  shift :
    model.binary .shiftRight (taggedScalarObjectValue model payload)
        uint64Type
        (model.intValue (UInt32.ofNat 1)) signedIntType memory =
      some (taggedScalarPayloadValue model payload)
  unboxReturnCast :
    model.cast (taggedScalarPayloadValue model payload)
        uint64Type uint64Type memory =
      some (taggedScalarPayloadValue model payload)
  objectTagReturnCast :
    model.cast (taggedScalarPayloadValue model payload)
        uint64Type uint32Type memory =
      some (taggedScalarResultValue model payload)

/-- Semantic facts for the exact body of `lean_unbox`. -/
structure UnboxBodyExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue resultValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  wordValue : model.Value
  shiftedValue : model.Value
  entry :
    functionEntry (unboxFunction ids) [objectValue] memory
      locals temps memory
  parameter :
    temps ids.objectParameter = some objectValue
  pointerCast :
    model.cast objectValue ids.objectPointerType uint64Type
        memory =
      some wordValue
  shift :
    model.binary .shiftRight wordValue uint64Type
        (model.intValue (UInt32.ofNat 1)) signedIntType
        memory =
      some shiftedValue
  returnCast :
    model.cast shiftedValue uint64Type uint64Type memory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) memory memory

/-- Under the facts of an `UnboxBodyExecution`, the returned expression `(size_t)(o) >> 1` of
`lean_unbox` evaluates to `shiftedValue` in the entry environments. -/
theorem UnboxBodyExecution.evaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {memory : model.Memory}
    (execution :
      UnboxBodyExecution model functionEntry ids objectValue
        resultValue memory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps
      memory (unboxExpression ids) execution.shiftedValue := by
  apply ClightSemantics.EvalExpr.binary
  · exact
      .cast (.temp execution.parameter)
        execution.pointerCast
  · exact .constInt
  · exact execution.shift

/-- Package an `UnboxBodyExecution` as the one value return
`Clight1.InternalExecution.UnaryReturnExecution` of `lean_unbox`, with the same memory at entry, in
the body and after freeing the locals. -/
def UnboxBodyExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {memory : model.Memory}
    (execution :
      UnboxBodyExecution model functionEntry ids objectValue
        resultValue memory) :
    Clight1.InternalExecution.UnaryReturnExecution model functionEntry
      (unboxFunction ids) (unboxExpression ids)
      objectValue execution.shiftedValue resultValue memory memory memory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

/-- On the tagged scalar `payload`, the operator facts `operators`, an entry of `lean_unbox` that
binds `o` to `taggedScalarObjectValue model payload` without changing memory, and a free of its
locals that leaves memory unchanged give an `UnboxBodyExecution` with result
`taggedScalarPayloadValue model payload`. -/
def TaggedScalarOperatorExecution.unboxBody
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {payload : Nat}
    {memory : model.Memory}
    (operators :
      TaggedScalarOperatorExecution model ids payload memory)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (unboxFunction ids)
        [taggedScalarObjectValue model payload] memory
        locals temps memory)
    (parameter :
      temps ids.objectParameter =
        some (taggedScalarObjectValue model payload))
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals) memory memory) :
    UnboxBodyExecution model functionEntry ids
      (taggedScalarObjectValue model payload)
      (taggedScalarPayloadValue model payload) memory where
  locals := locals
  temps := temps
  wordValue := taggedScalarObjectValue model payload
  shiftedValue := taggedScalarPayloadValue model payload
  entry := entry
  parameter := parameter
  pointerCast := operators.pointerCast
  shift := operators.shift
  returnCast := operators.unboxReturnCast
  freeLocals := freeLocals

/-- Semantic facts for the exact body of `lean_ptr_tag`. -/
structure PointerTagBodyExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue resultValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  block : model.Block
  offset : model.Offset
  fieldDelta : model.Offset
  fieldBitfield : model.Bitfield
  loadedValue : model.Value
  entry :
    functionEntry (pointerTagFunction ids) [objectValue] memory
      locals temps memory
  parameter :
    temps ids.objectParameter = some objectValue
  pointerRepresentation :
    objectValue = model.pointerValue block offset
  structByReference :
    model.dereference ids.objectType memory block offset
      model.fullBitfield (model.pointerValue block offset)
  fieldOffset :
    model.structFieldOffset ids.objectComposite ids.tagField =
      some (fieldDelta, fieldBitfield)
  fieldLoad :
    model.dereference signedIntType memory block
      (model.addOffset offset fieldDelta) fieldBitfield loadedValue
  returnCast :
    model.cast loadedValue signedIntType uint8Type memory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) memory memory

/-- Under the facts of a `PointerTagBodyExecution`, the returned expression `o->m_tag` of
`lean_ptr_tag` evaluates to `loadedValue` in the entry environments. -/
theorem PointerTagBodyExecution.evaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {memory : model.Memory}
    (execution :
      PointerTagBodyExecution model functionEntry ids objectValue
        resultValue memory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps
      memory (pointerTagExpression ids) execution.loadedValue := by
  have argumentEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps
        memory ids.objectArgument
        (model.pointerValue execution.block execution.offset) := by
    rw [← execution.pointerRepresentation]
    exact .temp execution.parameter
  have dereferenceLValue :
      ClightSemantics.EvalLValue model execution.locals execution.temps
        memory
        (.dereference ids.objectArgument ids.objectType)
        execution.block execution.offset model.fullBitfield :=
    .dereference argumentEvaluation
  have dereferenceEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps
        memory
        (.dereference ids.objectArgument ids.objectType)
        (model.pointerValue execution.block execution.offset) :=
    .lvalue dereferenceLValue execution.structByReference
  have fieldLValue :
      ClightSemantics.EvalLValue model execution.locals execution.temps
        memory (pointerTagExpression ids)
        execution.block
        (model.addOffset execution.offset execution.fieldDelta)
        execution.fieldBitfield := by
    exact
      .structField dereferenceEvaluation rfl
        execution.fieldOffset
  exact .lvalue fieldLValue execution.fieldLoad

/-- Package a `PointerTagBodyExecution` as the one value return
`Clight1.InternalExecution.UnaryReturnExecution` of `lean_ptr_tag`, with the same memory at entry,
in the body and after freeing the locals. -/
def PointerTagBodyExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {memory : model.Memory}
    (execution :
      PointerTagBodyExecution model functionEntry ids objectValue
        resultValue memory) :
    Clight1.InternalExecution.UnaryReturnExecution model functionEntry
      (pointerTagFunction ids) (pointerTagExpression ids)
      objectValue execution.loadedValue resultValue memory memory memory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

end CertiLean.EmitC.LeanObjectTagClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.LeanObjectTagClight.definitions
  CertiLean.EmitC.LeanObjectTagClight.pointerTagFunction CertiLean.EmitC.LeanObjectTagClight.unboxFunction
