/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Value

/-!
# The Clight of `lean_obj_tag`

The runtime-header slice used by the object-tag proof, in the Clight that CompCert 3.18
produces: the `Identifiers` it refers to, the internal helpers `lean_unbox` and
`lean_ptr_tag`, the adapted external `lean_is_scalar` declaration, `lean_obj_tag` with
its temporaries, and the object-header composite. `ProgramInputCertificate`
certifies that the assembled program contains exactly these definitions.

For executions, `ScalarHelperExecutions` and `HeapHelperExecutions` describe the helper
calls reachable from the scalar and heap branches, `UnaryReturnExecution` covers
functions whose body returns a single value, and `TaggedScalarOperatorExecution` fixes
the model operations of the scalar branch on the 64-bit tagged representation.
`UnboxBodyExecution` and `PointerTagBodyExecution` give the semantic facts of the two
helper bodies.
-/

namespace LeanCodegen.EmitC.LeanObjectTagClight

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

export LeanCodegen.EmitC.ScalarClight (signedIntType uint8Type uint32Type uint64Type)

def taggedScalarObjectValue
    (model : ClightSemantics.Model)
    (payload : Nat) : model.Value :=
  model.longValue
    (UInt64.ofNat (RuntimeRefinement.taggedObjectWord payload))

def taggedScalarTrueValue
    (model : ClightSemantics.Model) : model.Value :=
  model.intValue (UInt32.ofNat 1)

def taggedScalarPayloadValue
    (model : ClightSemantics.Model)
    (payload : Nat) : model.Value :=
  model.longValue (UInt64.ofNat payload)

def taggedScalarResultValue
    (model : ClightSemantics.Model)
    (payload : Nat) : model.Value :=
  model.intValue (UInt32.ofNat payload)

structure Identifiers where
  objectComposite : Clight.Ident
  referenceCountField : Clight.Ident
  scalarSizeField : Clight.Ident
  otherField : Clight.Ident
  tagField : Clight.Ident
  objectParameter : Clight.Ident
  isScalar : Clight.Ident
  unbox : Clight.Ident
  pointerTag : Clight.Ident
  objectTag : Clight.Ident
  unboxTemporary : Clight.Ident
  pointerTagTemporary : Clight.Ident
  isScalarTemporary : Clight.Ident

def objectType (ids : Identifiers) : Clight.CType :=
  .struct ids.objectComposite Clight.noAttr

def objectPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (objectType ids) Clight.noAttr

def unaryFunctionType
    (ids : Identifiers)
    (result : Clight.CType) :
    Clight.CType :=
  .function [objectPointerType ids] result
    Clight.defaultCallingConvention

def objectArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.objectParameter (objectPointerType ids)

def functionExpression
    (identifier : Clight.Ident)
    (ids : Identifiers)
    (result : Clight.CType) :
    Clight.Expr :=
  .variable identifier (unaryFunctionType ids result)

export LeanCodegen.EmitC.ScalarClight (one)

def unboxExpression (ids : Identifiers) : Clight.Expr :=
  .binary .shiftRight
    (.cast (objectArgument ids) uint64Type)
    one
    uint64Type

def pointerTagExpression (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference (objectArgument ids) (objectType ids))
    ids.tagField
    signedIntType

/-- The adapted header's out-of-line `lean_is_scalar` declaration. -/
def isScalarFundef (ids : Identifiers) : Clight.Fundef :=
  AdaptedHeader.isScalarFundef (objectPointerType ids)

def unboxFunction (ids : Identifiers) : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := []
  body := .return (some (unboxExpression ids))

def pointerTagFunction (ids : Identifiers) : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := []
  body := .return (some (pointerTagExpression ids))

def isScalarCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.isScalarTemporary)
    (functionExpression ids.isScalar ids uint8Type)
    [objectArgument ids]

def unboxCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.unboxTemporary)
    (functionExpression ids.unbox ids uint64Type)
    [objectArgument ids]

def pointerTagCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.pointerTagTemporary)
    (functionExpression ids.pointerTag ids uint8Type)
    [objectArgument ids]

def scalarBranch (ids : Identifiers) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [unboxCall ids])
    (.return
      (some
        (.tempVariable ids.unboxTemporary uint64Type)))

def heapBranch (ids : Identifiers) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [pointerTagCall ids])
    (.return
      (some
        (.tempVariable ids.pointerTagTemporary uint8Type)))

def objectTagCondition (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.isScalarTemporary uint8Type

def objectTagBody (ids : Identifiers) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [isScalarCall ids])
    (.ifThenElse
      (objectTagCondition ids)
      (scalarBranch ids)
      (heapBranch ids))

/--
`lean_obj_tag` as CompCert 3.18 emits it. `SimplExpr` translates both branches
before the condition, so `_t'1` (`unboxTemporary`) and `_t'2`
(`pointerTagTemporary`) belong to the branches and `_t'3`
(`isScalarTemporary`) to the `lean_is_scalar` call; the temporaries are listed
newest first, as in `fn_temps`.
-/
def objectTagFunction (ids : Identifiers) : Clight.Function where
  returnType := uint32Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := [
    (ids.isScalarTemporary, uint8Type),
    (ids.pointerTagTemporary, uint8Type),
    (ids.unboxTemporary, uint64Type)
  ]
  body := objectTagBody ids

def objectComposite (ids : Identifiers) :
    Clight.CompositeDefinition where
  name := ids.objectComposite
  kind := .struct
  members := [
    .plain ids.referenceCountField signedIntType,
    .bitfield ids.scalarSizeField .i32 .unsigned
      Clight.noAttr 16 false,
    .bitfield ids.otherField .i32 .unsigned
      Clight.noAttr 8 false,
    .bitfield ids.tagField .i32 .unsigned
      Clight.noAttr 8 false
  ]
  attr := Clight.noAttr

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
    objectComposite ids ∈ program.compositeTypes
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

theorem unboxFunction_type (ids : Identifiers) :
    ClightSemantics.functionType (unboxFunction ids) =
      unaryFunctionType ids uint64Type := by
  rfl

theorem pointerTagFunction_type (ids : Identifiers) :
    ClightSemantics.functionType (pointerTagFunction ids) =
      unaryFunctionType ids uint8Type := by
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
    model.cast objectValue (objectPointerType ids)
        (objectPointerType ids) memory =
      some objectValue
  isScalarFunctionValue : model.Value
  unboxFunctionValue : model.Value
  classifyIsScalar :
    model.classifyFunction
        (unaryFunctionType ids uint8Type) =
      some ([objectPointerType ids], uint8Type,
        Clight.defaultCallingConvention)
  classifyUnbox :
    model.classifyFunction
        (unaryFunctionType ids uint64Type) =
      some ([objectPointerType ids], uint64Type,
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
    model.cast objectValue (objectPointerType ids)
        (objectPointerType ids) memory =
      some objectValue
  isScalarFunctionValue : model.Value
  pointerTagFunctionValue : model.Value
  classifyIsScalar :
    model.classifyFunction
        (unaryFunctionType ids uint8Type) =
      some ([objectPointerType ids], uint8Type,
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
Execution data for one internal function whose body is a single value return.
-/
structure UnaryReturnExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (expression : Clight.Expr)
    (argument expressionValue returnValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry function [argument] memory locals temps memory
  evaluation :
    ClightSemantics.EvalExpr model locals temps memory
      expression expressionValue
  returnCast :
    model.cast expressionValue expression.typeOf function.returnType
        memory =
      some returnValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) memory memory

theorem UnaryReturnExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {expression : Clight.Expr}
    {argument expressionValue returnValue : model.Value}
    {memory : model.Memory}
    (execution :
      UnaryReturnExecution model functionEntry function expression
        argument expressionValue returnValue memory)
    (body :
      function.body = .return (some expression))
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal function) [argument]
        (.call (some result) caller callerLocals callerTemps
          continuation)
        memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result returnValue) memory) := by
  clight_steps [execution.entry, body, execution.evaluation,
    execution.returnCast, execution.freeLocals]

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
        (objectPointerType ids) uint64Type memory =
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
    model.cast objectValue (objectPointerType ids) uint64Type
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

def UnboxBodyExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {memory : model.Memory}
    (execution :
      UnboxBodyExecution model functionEntry ids objectValue
        resultValue memory) :
    UnaryReturnExecution model functionEntry
      (unboxFunction ids) (unboxExpression ids)
      objectValue execution.shiftedValue resultValue memory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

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
    model.dereference (objectType ids) memory block offset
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
        memory (objectArgument ids)
        (model.pointerValue execution.block execution.offset) := by
    rw [← execution.pointerRepresentation]
    exact .temp execution.parameter
  have dereferenceLValue :
      ClightSemantics.EvalLValue model execution.locals execution.temps
        memory
        (.dereference (objectArgument ids) (objectType ids))
        execution.block execution.offset model.fullBitfield :=
    .dereference argumentEvaluation
  have dereferenceEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps
        memory
        (.dereference (objectArgument ids) (objectType ids))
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

def PointerTagBodyExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {memory : model.Memory}
    (execution :
      PointerTagBodyExecution model functionEntry ids objectValue
        resultValue memory) :
    UnaryReturnExecution model functionEntry
      (pointerTagFunction ids) (pointerTagExpression ids)
      objectValue execution.loadedValue resultValue memory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

end LeanCodegen.EmitC.LeanObjectTagClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EmitC.LeanObjectTagClight.definitions
  LeanCodegen.EmitC.LeanObjectTagClight.pointerTagFunction LeanCodegen.EmitC.LeanObjectTagClight.unboxFunction
