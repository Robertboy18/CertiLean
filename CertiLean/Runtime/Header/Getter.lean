/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Setter

/-!
# Clight1 execution of the scalar constructor getters

The six typed getters `lean_ctor_get_uint8`, `lean_ctor_get_uint16`,
`lean_ctor_get_uint32`, `lean_ctor_get_uint64`, `lean_ctor_get_float` and
`lean_ctor_get_float32` are the one Clight function
`ProjectionHeaderClight.scalarGetFunction ids type` at their result types. Their
Clight1 form, its body, its read and its execution are stated once, for every
result type `type`:

* `Clight1Header.scalarGetFunction`, the Clight1 form of the getter at `type`;
* `scalarGetFunction_body`, its body
  `$t = lean_ctor_obj_cptr(o); return *((T *) ((unsigned char *) $t + offset));`;
* `ScalarReadExecution` and `ScalarReadExecution.evaluation`, the read of the field
  through the byte pointer `(unsigned char *) $t + offset` at type `type`;
* `ScalarGetExecution`, `ScalarGetExecution.of` and `ScalarGetExecution.callee`,
  the call of the getter, independent of its caller.

`lean_ctor_get_usize` reads the word `i` of the object array at `size_t`:

* `Clight1Header.usizeGetFunction` and `usizeGetFunction_body`;
* `USizeReadExecution` and `USizeReadExecution.evaluation`;
* `USizeGetExecution`, `USizeGetExecution.of` and `USizeGetExecution.callee`.

The parameters `o`, `offset` and `i` are memory-bound Clight1 variables; only the
result slot `$t` of `lean_ctor_obj_cptr` is a temporary. A getter shares its parameters,
its call of `lean_ctor_obj_cptr` and its field location with the setter of the same field,
so the getters are stated over `ConstructorSetterClight.Identifiers` and return the value
at the setters' l-values `Clight1Execution.Setter.scalarLocation` and
`Clight1Execution.Setter.usizeLocation`.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain.Clight1Header

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Clight1 form of `lean_ctor_get_<T>` at the result type `type`. -/
def scalarGetFunction
    (ids : ConstructorSetterClight.Identifiers)
    (type : Clight.CType) : Clight.Function :=
  withoutLiftedLocals
    (ProjectionHeaderClight.scalarGetFunction ids.projection type)

/-- Clight1 form of `lean_ctor_get_usize`. -/
def usizeGetFunction
    (ids : ConstructorSetterClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (ProjectionHeaderClight.usizeGetFunction ids.projection)

end CertiLean.EmitC.GeneratedMain.Clight1Header

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.InternalExecution
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter
open CertiLean.EmitC.ConstructorSetterClight (Identifiers)

/--
The body of the Clight1 `lean_ctor_get_<T>` at every result type: when `o`,
`offset` and `$t` are distinct, both parameters are read from their blocks and
`$t` stays a temporary.
-/
theorem scalarGetFunction_body
    (ids : Identifiers)
    (type : Clight.CType)
    (objectParameter_ne_offsetParameter :
      ids.projection.objectParameter ≠ ids.projection.offsetParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.projection.callTemporary)
    (offsetParameter_ne_temporary :
      ids.projection.offsetParameter ≠ ids.projection.callTemporary) :
    (Clight1Header.scalarGetFunction ids type).body =
      .sequence (Projection.objectPointerDataCall ids.projection)
        (.return (some (scalarLocation ids type))) := by
  simp [Clight1Header.scalarGetFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    ProjectionHeaderClight.scalarGetFunction,
    ProjectionHeaderClight.typedScalarRead,
    ProjectionHeaderClight.byteOffsetPointer,
    ProjectionHeaderClight.offsetArgument,
    ProjectionHeaderClight.objectPointerDataCall,
    ProjectionHeaderClight.objectPointerDataFunctionExpression,
    ObjectHeaderIdentifiers.objectArgument,
    ProjectionHeaderClight.objectPointerDataTemporary,
    Projection.objectPointerDataCall, Projection.objectArgument, scalarLocation,
    byteOffsetPointer, offsetArgument,
    objectParameter_ne_offsetParameter,
    objectParameter_ne_temporary, offsetParameter_ne_temporary]

/--
The body of the Clight1 `lean_ctor_get_usize`: when `o`, `i` and `$t` are
distinct, both parameters are read from their blocks and `$t` stays a temporary.
-/
theorem usizeGetFunction_body
    (ids : Identifiers)
    (objectParameter_ne_indexParameter :
      ids.projection.objectParameter ≠ ids.projection.indexParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.projection.callTemporary)
    (indexParameter_ne_temporary :
      ids.projection.indexParameter ≠ ids.projection.callTemporary) :
    (Clight1Header.usizeGetFunction ids).body =
      .sequence (Projection.objectPointerDataCall ids.projection)
        (.return (some (usizeLocation ids))) := by
  simp [Clight1Header.usizeGetFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    ProjectionHeaderClight.usizeGetFunction,
    ProjectionHeaderClight.objectPointerDataCall,
    ProjectionHeaderClight.objectPointerDataFunctionExpression,
    ObjectHeaderIdentifiers.objectArgument,
    ProjectionHeaderClight.objectPointerDataTemporary,
    ProjectionHeaderClight.indexedObjectPointer,
    ProjectionHeaderClight.indexArgument,
    Projection.objectPointerDataCall, Projection.objectArgument, usizeLocation,
    indexedObjectPointer, Projection.indexArgument,
    objectParameter_ne_indexParameter,
    objectParameter_ne_temporary, indexParameter_ne_temporary]

/--
The read `*((T *) ((unsigned char *) $t + offset))` at the result type `type`:
`offset` is read from its block, the data pointer is cast to a byte pointer,
`offset` is added to it, the sum is cast to a pointer to `type`, and the field is
loaded at `type`.
-/
structure ScalarReadExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (type : Clight.CType)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (dataPointerValue offsetValue loadedValue : model.Value) : Type where
  bytePointerValue : model.Value
  fieldPointerValue : model.Value
  resultBlock : model.Block
  resultOffset : model.Offset
  offsetParameter :
    LocalRead model locals memory ids.projection.offsetParameter
      ProjectionHeaderClight.uint32Type offsetValue
  bytePointerCast :
    model.cast dataPointerValue
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        ProjectionHeaderClight.bytePointerType memory =
      some bytePointerValue
  byteAddition :
    model.binary .add bytePointerValue ProjectionHeaderClight.bytePointerType
        offsetValue ProjectionHeaderClight.uint32Type memory =
      some fieldPointerValue
  typedPointerCast :
    model.cast fieldPointerValue ProjectionHeaderClight.bytePointerType
        (ProjectionHeaderClight.pointerType type) memory =
      some (model.pointerValue resultBlock resultOffset)
  load :
    model.dereference type memory resultBlock resultOffset
      model.fullBitfield loadedValue

/-- With the data pointer `dataPointerValue` in `$t`, the facts of a `ScalarReadExecution`
evaluate the field read `scalarLocation ids type` to `loadedValue`. -/
theorem ScalarReadExecution.evaluation
    {model : ClightSemantics.Model}
    {ids : Identifiers}
    {type : Clight.CType}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {dataPointerValue offsetValue loadedValue : model.Value}
    (execution :
      ScalarReadExecution model ids type locals memory
        dataPointerValue offsetValue loadedValue) :
    ClightSemantics.EvalExpr model locals
      (temps.set ids.projection.callTemporary dataPointerValue)
      memory (scalarLocation ids type) loadedValue := by
  have dataEvaluation :
      ClightSemantics.EvalExpr model locals
        (temps.set ids.projection.callTemporary dataPointerValue)
        memory (ProjectionHeaderClight.objectPointerDataTemporary ids.projection)
        dataPointerValue :=
    .temp (by simp [ClightSemantics.TempEnvironment.set])
  have fieldEvaluation :
      ClightSemantics.EvalExpr model locals
        (temps.set ids.projection.callTemporary dataPointerValue)
        memory (byteOffsetPointer ids) execution.fieldPointerValue :=
    .binary (.cast dataEvaluation execution.bytePointerCast)
      execution.offsetParameter.evaluation execution.byteAddition
  exact
    .lvalue (.dereference (.cast fieldEvaluation execution.typedPointerCast))
      execution.load

/-- Source-stage execution of `lean_ctor_get_<T>` at the result type `type`. -/
abbrev ScalarGetExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (type : Clight.CType)
    (objectValue offsetValue dataPointerValue _loadedValue
      resultValue : model.Value)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) :=
  BinaryCallReturnExecution model functionEntry
    (Clight1Header.scalarGetFunction ids type)
    (objectPointerDataFunction ids)
    objectValue offsetValue [objectValue] dataPointerValue resultValue
    ids.projection.callTemporary
    (ProjectionHeaderClight.objectPointerDataFunctionExpression ids.projection)
    [Projection.objectArgument ids.projection]
    [ids.projection.objectPointerType]
    (ProjectionHeaderClight.objectPointerPointerType ids.projection)
    (scalarLocation ids type)
    initialMemory bodyMemory callMemory finalMemory

/-- A `ScalarGetExecution` from its parts: the entry of the Clight1 getter at `type`, the read and
cast of `o`, the classification, resolution and call of `lean_ctor_obj_cptr` into `$t`, the field
read (`ScalarReadExecution`), the return cast at `type` and the release of the locals. -/
def ScalarGetExecution.of
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {type : Clight.CType}
    {objectValue offsetValue dataPointerValue loadedValue
      resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (Clight1Header.scalarGetFunction ids type)
        [objectValue, offsetValue]
        initialMemory locals temps bodyMemory)
    (objectParameter :
      LocalRead model locals bodyMemory
        ids.projection.objectParameter
        ids.projection.objectPointerType
        objectValue)
    (argumentCast :
      model.cast objectValue
          ids.projection.objectPointerType
          ids.projection.objectPointerType
          bodyMemory =
        some objectValue)
    (classify :
      model.classifyFunction
          (ProjectionHeaderClight.objectPointerDataFunctionExpression
            ids.projection).typeOf =
        some
          ([ids.projection.objectPointerType],
            ProjectionHeaderClight.objectPointerPointerType
              ids.projection,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionExecution.Resolution model locals bodyMemory
        ids.projection.objectPointerData
        (ProjectionHeaderClight.unaryFunctionType
          ids.projection.objectPointerType
          (ProjectionHeaderClight.objectPointerPointerType
            ids.projection))
        (objectPointerDataFunction ids))
    (objectPointerData :
      RuntimeRefinement.InternalCalleeExecution model functionEntry
        (objectPointerDataFunction ids)
        objectValue dataPointerValue ids.projection.callTemporary
        locals temps bodyMemory callMemory)
    (read :
      ScalarReadExecution model ids type locals callMemory
        dataPointerValue offsetValue loadedValue)
    (returnCast :
      model.cast loadedValue type type callMemory = some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        callMemory finalMemory) :
    ScalarGetExecution model functionEntry ids type objectValue offsetValue
      dataPointerValue loadedValue resultValue
      initialMemory bodyMemory callMemory finalMemory where
  locals := locals
  temps := temps
  entry := entry
  classify := classify
  functionValue := resolution.value
  evaluateFunction := resolution.evaluation temps
  evaluateArguments := objectParameter.singletonArgument argumentCast
  findFunction := resolution.findFunction
  functionType := by
    rfl
  calleeTraces := objectPointerData.traces
  executeCallee := fun continuation =>
    objectPointerData.execute (Clight1Header.scalarGetFunction ids type)
      continuation
  returnExpressionValue := loadedValue
  returnEvaluation := read.evaluation
  returnCast := returnCast
  freeLocals := freeLocals

/-- Package one call of `lean_ctor_get_<T>` at every result type independently of its caller. -/
def ScalarGetExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {type : Clight.CType}
    {objectValue offsetValue dataPointerValue loadedValue
      resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      ScalarGetExecution model functionEntry ids type objectValue offsetValue
        dataPointerValue loadedValue resultValue
        initialMemory bodyMemory callMemory finalMemory)
    (objectParameter_ne_offsetParameter :
      ids.projection.objectParameter ≠ ids.projection.offsetParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.projection.callTemporary)
    (offsetParameter_ne_temporary :
      ids.projection.offsetParameter ≠ ids.projection.callTemporary)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    BinaryInternalCalleeExecution model functionEntry
      (Clight1Header.scalarGetFunction ids type)
      objectValue offsetValue resultValue result
      callerLocals callerTemps initialMemory finalMemory :=
  CallReturnExecution.callee execution
    (scalarGetFunction_body ids type
      objectParameter_ne_offsetParameter
      objectParameter_ne_temporary
      offsetParameter_ne_temporary)
    result callerLocals callerTemps

/--
The read `*((size_t *) ($t + i))`: `i` is read from its block, added to the data
pointer, the sum is cast to a pointer to `size_t`, and the word is loaded at
`size_t`.
-/
structure USizeReadExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (dataPointerValue indexValue loadedValue : model.Value) : Type where
  wordPointerValue : model.Value
  resultBlock : model.Block
  resultOffset : model.Offset
  indexParameter :
    LocalRead model locals memory ids.projection.indexParameter
      ProjectionHeaderClight.uint32Type indexValue
  pointerAddition :
    model.binary .add dataPointerValue
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        indexValue ProjectionHeaderClight.uint32Type memory =
      some wordPointerValue
  typedPointerCast :
    model.cast wordPointerValue
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        (ProjectionHeaderClight.pointerType ProjectionHeaderClight.uint64Type)
        memory =
      some (model.pointerValue resultBlock resultOffset)
  load :
    model.dereference ProjectionHeaderClight.uint64Type memory resultBlock
      resultOffset model.fullBitfield loadedValue

/-- With the data pointer `dataPointerValue` in `$t`, the facts of a `USizeReadExecution`
evaluate the word read `usizeLocation ids` to `loadedValue`. -/
theorem USizeReadExecution.evaluation
    {model : ClightSemantics.Model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {dataPointerValue indexValue loadedValue : model.Value}
    (execution :
      USizeReadExecution model ids locals memory
        dataPointerValue indexValue loadedValue) :
    ClightSemantics.EvalExpr model locals
      (temps.set ids.projection.callTemporary dataPointerValue)
      memory (usizeLocation ids) loadedValue := by
  have dataEvaluation :
      ClightSemantics.EvalExpr model locals
        (temps.set ids.projection.callTemporary dataPointerValue)
        memory (ProjectionHeaderClight.objectPointerDataTemporary ids.projection)
        dataPointerValue :=
    .temp (by simp [ClightSemantics.TempEnvironment.set])
  have wordEvaluation :
      ClightSemantics.EvalExpr model locals
        (temps.set ids.projection.callTemporary dataPointerValue)
        memory (indexedObjectPointer ids) execution.wordPointerValue :=
    .binary dataEvaluation execution.indexParameter.evaluation
      execution.pointerAddition
  exact
    .lvalue (.dereference (.cast wordEvaluation execution.typedPointerCast))
      execution.load

/-- Source-stage execution of `lean_ctor_get_usize`. -/
abbrev USizeGetExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue indexValue dataPointerValue _loadedValue
      resultValue : model.Value)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) :=
  BinaryCallReturnExecution model functionEntry
    (Clight1Header.usizeGetFunction ids)
    (objectPointerDataFunction ids)
    objectValue indexValue [objectValue] dataPointerValue resultValue
    ids.projection.callTemporary
    (ProjectionHeaderClight.objectPointerDataFunctionExpression ids.projection)
    [Projection.objectArgument ids.projection]
    [ids.projection.objectPointerType]
    (ProjectionHeaderClight.objectPointerPointerType ids.projection)
    (usizeLocation ids)
    initialMemory bodyMemory callMemory finalMemory

/-- A `USizeGetExecution` from its parts: the entry of the Clight1 `lean_ctor_get_usize`, the
read and cast of `o`, the classification, resolution and call of `lean_ctor_obj_cptr` into `$t`,
the word read (`USizeReadExecution`), the return cast at `size_t` and the release of the locals. -/
def USizeGetExecution.of
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue indexValue dataPointerValue loadedValue
      resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (Clight1Header.usizeGetFunction ids)
        [objectValue, indexValue]
        initialMemory locals temps bodyMemory)
    (objectParameter :
      LocalRead model locals bodyMemory
        ids.projection.objectParameter
        ids.projection.objectPointerType
        objectValue)
    (argumentCast :
      model.cast objectValue
          ids.projection.objectPointerType
          ids.projection.objectPointerType
          bodyMemory =
        some objectValue)
    (classify :
      model.classifyFunction
          (ProjectionHeaderClight.objectPointerDataFunctionExpression
            ids.projection).typeOf =
        some
          ([ids.projection.objectPointerType],
            ProjectionHeaderClight.objectPointerPointerType
              ids.projection,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionExecution.Resolution model locals bodyMemory
        ids.projection.objectPointerData
        (ProjectionHeaderClight.unaryFunctionType
          ids.projection.objectPointerType
          (ProjectionHeaderClight.objectPointerPointerType
            ids.projection))
        (objectPointerDataFunction ids))
    (objectPointerData :
      RuntimeRefinement.InternalCalleeExecution model functionEntry
        (objectPointerDataFunction ids)
        objectValue dataPointerValue ids.projection.callTemporary
        locals temps bodyMemory callMemory)
    (read :
      USizeReadExecution model ids locals callMemory
        dataPointerValue indexValue loadedValue)
    (returnCast :
      model.cast loadedValue ProjectionHeaderClight.uint64Type
          ProjectionHeaderClight.uint64Type callMemory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        callMemory finalMemory) :
    USizeGetExecution model functionEntry ids objectValue indexValue
      dataPointerValue loadedValue resultValue
      initialMemory bodyMemory callMemory finalMemory where
  locals := locals
  temps := temps
  entry := entry
  classify := classify
  functionValue := resolution.value
  evaluateFunction := resolution.evaluation temps
  evaluateArguments := objectParameter.singletonArgument argumentCast
  findFunction := resolution.findFunction
  functionType := by
    rfl
  calleeTraces := objectPointerData.traces
  executeCallee := fun continuation =>
    objectPointerData.execute (Clight1Header.usizeGetFunction ids)
      continuation
  returnExpressionValue := loadedValue
  returnEvaluation := read.evaluation
  returnCast := returnCast
  freeLocals := freeLocals

/-- Package one call of `lean_ctor_get_usize` independently of its caller. -/
def USizeGetExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue indexValue dataPointerValue loadedValue
      resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      USizeGetExecution model functionEntry ids objectValue indexValue
        dataPointerValue loadedValue resultValue
        initialMemory bodyMemory callMemory finalMemory)
    (objectParameter_ne_indexParameter :
      ids.projection.objectParameter ≠ ids.projection.indexParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.projection.callTemporary)
    (indexParameter_ne_temporary :
      ids.projection.indexParameter ≠ ids.projection.callTemporary)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    BinaryInternalCalleeExecution model functionEntry
      (Clight1Header.usizeGetFunction ids)
      objectValue indexValue resultValue result
      callerLocals callerTemps initialMemory finalMemory :=
  CallReturnExecution.callee execution
    (usizeGetFunction_body ids
      objectParameter_ne_indexParameter
      objectParameter_ne_temporary
      indexParameter_ne_temporary)
    result callerLocals callerTemps

end CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter
