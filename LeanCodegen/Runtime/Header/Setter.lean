/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Main

/-!
# Constructor `size_t` and integer setters

The Clight that CompCert 3.18's `clightgen -normalize` produces for the
release-preprocessed Lean 4.35.0 setters `lean_ctor_set_usize` and
`lean_ctor_set_uint8/16/32/64` (lean.h lines 916-939; `NDEBUG` removes the
assertions), their Clight1 forms, and the executions of the Clight1 forms as
internal functions.

Each body calls `lean_ctor_obj_cptr(o)` into the temporary of
`ProjectionHeaderClight` and assigns the value parameter through the same
pointer expression the matching getter dereferences:

```c
$t = lean_ctor_obj_cptr(o);
*((T *) ((unsigned char *) $t + offset)) = v;      /* lean_ctor_set_<T>  */
*((unsigned long long *) ($t + i)) = v;            /* lean_ctor_set_usize */
```

`Clight1Header.scalarSetFunction` and `Clight1Header.usizeSetFunction` are the
Clight1 forms: function entry allocates `o`, `offset` (or `i`) and `v` as
memory locals, so the body reads them from their blocks, while `$t` stays a
temporary (`scalarSetFunction_body`, `usizeSetFunction_body`).
`Clight1Execution.Setter.SetterExecution` collects the model-generic data of
one call of such a body: the entry, the read of `o`, the internal
`lean_ctor_obj_cptr` call with its own memories, the assignment and the release
of the parameter blocks. `SetterExecution.steps` executes it from the call to
the return into the caller and `SetterExecution.callee` packages it
independently of the caller. `LeanCodegen.Simulation.Concrete.Data.Setter`
constructs these executions in the concrete CompCert model.
-/

namespace LeanCodegen.EmitC.ConstructorSetterClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open ProjectionHeaderClight

/-- Identifiers of the setter slice beyond those of the getter slice. -/
structure Identifiers where
  projection : ProjectionHeaderClight.Identifiers
  valueParameter : Clight.Ident
  usizeSet : Clight.Ident
  uint8Set : Clight.Ident
  uint16Set : Clight.Ident
  uint32Set : Clight.Ident
  uint64Set : Clight.Ident

/-- The value parameter `v` of a setter, read at type `type`. -/
def valueArgument (ids : Identifiers) (type : Clight.CType) : Clight.Expr :=
  .tempVariable ids.valueParameter type

/-- `*((T *) ((unsigned char *) $t + offset))`, the l-value of `lean_ctor_set_<T>`. -/
def scalarLocation (ids : Identifiers) (type : Clight.CType) : Clight.Expr :=
  typedScalarRead ids.projection type

/-- `*((unsigned long long *) ($t + i))`, the l-value of `lean_ctor_set_usize`. -/
def usizeLocation (ids : Identifiers) : Clight.Expr :=
  .dereference
    (.cast (indexedObjectPointer ids.projection) (pointerType uint64Type))
    uint64Type

/-- The assignment of `lean_ctor_set_<T>`. -/
def scalarStore (ids : Identifiers) (type : Clight.CType) : Clight.Statement :=
  .assign (scalarLocation ids type) (valueArgument ids type)

/-- The assignment of `lean_ctor_set_usize`. -/
def usizeStore (ids : Identifiers) : Clight.Statement :=
  .assign (usizeLocation ids) (valueArgument ids uint64Type)

/-- The C type `void (lean_object *, unsigned, T)` of a setter. -/
def setterFunctionType (ids : Identifiers) (type : Clight.CType) :
    Clight.CType :=
  .function [objectPointerType ids.projection, uint32Type, type] .void
    Clight.defaultCallingConvention

/-- `lean_ctor_set_<T>` for the value type `type`. -/
def scalarSetFunction (ids : Identifiers) (type : Clight.CType) :
    Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, objectPointerType ids.projection),
    (ids.projection.offsetParameter, uint32Type),
    (ids.valueParameter, type)
  ]
  variables := []
  temporaries := [
    (ids.projection.callTemporary, objectPointerPointerType ids.projection)
  ]
  body :=
    .sequence (objectPointerDataCall ids.projection) (scalarStore ids type)

/-- `lean_ctor_set_usize`. -/
def usizeSetFunction (ids : Identifiers) : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, objectPointerType ids.projection),
    (ids.projection.indexParameter, uint32Type),
    (ids.valueParameter, uint64Type)
  ]
  variables := []
  temporaries := [
    (ids.projection.callTemporary, objectPointerPointerType ids.projection)
  ]
  body := .sequence (objectPointerDataCall ids.projection) (usizeStore ids)

end LeanCodegen.EmitC.ConstructorSetterClight

namespace LeanCodegen.EmitC.GeneratedMain.Clight1Header

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- Clight1 form of `lean_ctor_set_<T>` for the value type `type`. -/
def scalarSetFunction
    (ids : ConstructorSetterClight.Identifiers)
    (type : Clight.CType) : Clight.Function :=
  withoutLiftedLocals (ConstructorSetterClight.scalarSetFunction ids type)

/-- Clight1 form of `lean_ctor_set_usize`. -/
def usizeSetFunction
    (ids : ConstructorSetterClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals (ConstructorSetterClight.usizeSetFunction ids)

end LeanCodegen.EmitC.GeneratedMain.Clight1Header

namespace LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain

abbrev Identifiers := ConstructorSetterClight.Identifiers

/-- The object parameter `o`, read from its block. -/
def objectArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.objectParameter
    (ProjectionHeaderClight.objectPointerType ids.projection)

/-- The byte-offset parameter `offset` of `lean_ctor_set_<T>`, read from its block. -/
def offsetArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.offsetParameter ProjectionHeaderClight.uint32Type

/-- The index parameter `i` of `lean_ctor_set_usize`, read from its block. -/
def indexArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.indexParameter ProjectionHeaderClight.uint32Type

/-- The value parameter `v` of a setter, read from its block at type `type`. -/
def valueArgument (ids : Identifiers) (type : Clight.CType) : Clight.Expr :=
  .variable ids.valueParameter type

/-- Clight1 form of `lean_ctor_obj_cptr`, the callee of every setter. -/
def objectPointerDataFunction (ids : Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals
    (ProjectionHeaderClight.objectPointerDataFunction ids.projection)

/-- `$t = lean_ctor_obj_cptr(o);` with `o` read from its block. -/
def objectPointerDataCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.projection.callTemporary)
    (ProjectionHeaderClight.objectPointerDataFunctionExpression
      ids.projection)
    [objectArgument ids]

/-- `(unsigned char *) $t + offset`. -/
def byteOffsetPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add
    (.cast (ProjectionHeaderClight.objectPointerDataTemporary ids.projection)
      ProjectionHeaderClight.bytePointerType)
    (offsetArgument ids) ProjectionHeaderClight.bytePointerType

/-- `*((T *) ((unsigned char *) $t + offset))`, the l-value of `lean_ctor_set_<T>`. -/
def scalarLocation (ids : Identifiers) (type : Clight.CType) : Clight.Expr :=
  .dereference
    (.cast (byteOffsetPointer ids) (ProjectionHeaderClight.pointerType type))
    type

/-- `$t + i`. -/
def indexedObjectPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add
    (ProjectionHeaderClight.objectPointerDataTemporary ids.projection)
    (indexArgument ids)
    (ProjectionHeaderClight.objectPointerPointerType ids.projection)

/-- `*((unsigned long long *) ($t + i))`, the l-value of `lean_ctor_set_usize`. -/
def usizeLocation (ids : Identifiers) : Clight.Expr :=
  .dereference
    (.cast (indexedObjectPointer ids)
      (ProjectionHeaderClight.pointerType ProjectionHeaderClight.uint64Type))
    ProjectionHeaderClight.uint64Type

theorem objectPointerDataFunction_type (ids : Identifiers) :
    ClightSemantics.functionType (objectPointerDataFunction ids) =
      ProjectionHeaderClight.unaryFunctionType
        (ProjectionHeaderClight.objectPointerType ids.projection)
        (ProjectionHeaderClight.objectPointerPointerType ids.projection) := by
  rfl

theorem scalarSetFunction_type (ids : Identifiers) (type : Clight.CType) :
    ClightSemantics.functionType (Clight1Header.scalarSetFunction ids type) =
      ConstructorSetterClight.setterFunctionType ids type := by
  rfl

theorem usizeSetFunction_type (ids : Identifiers) :
    ClightSemantics.functionType (Clight1Header.usizeSetFunction ids) =
      ConstructorSetterClight.setterFunctionType ids
        ProjectionHeaderClight.uint64Type := by
  rfl

/--
The body of the Clight1 `lean_ctor_set_<T>`: when `o`, `offset`, `v` and `$t`
are distinct, the three parameters are read from their blocks and `$t` stays
a temporary.
-/
theorem scalarSetFunction_body
    (ids : Identifiers)
    (type : Clight.CType)
    (objectParameter_ne_offsetParameter :
      ids.projection.objectParameter ≠ ids.projection.offsetParameter)
    (objectParameter_ne_valueParameter :
      ids.projection.objectParameter ≠ ids.valueParameter)
    (offsetParameter_ne_valueParameter :
      ids.projection.offsetParameter ≠ ids.valueParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.projection.callTemporary)
    (offsetParameter_ne_temporary :
      ids.projection.offsetParameter ≠ ids.projection.callTemporary)
    (valueParameter_ne_temporary :
      ids.valueParameter ≠ ids.projection.callTemporary) :
    (Clight1Header.scalarSetFunction ids type).body =
      .sequence (objectPointerDataCall ids)
        (.assign (scalarLocation ids type) (valueArgument ids type)) := by
  simp [Clight1Header.scalarSetFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    ConstructorSetterClight.scalarSetFunction,
    ConstructorSetterClight.scalarStore,
    ConstructorSetterClight.scalarLocation,
    ConstructorSetterClight.valueArgument,
    ProjectionHeaderClight.typedScalarRead,
    ProjectionHeaderClight.byteOffsetPointer,
    ProjectionHeaderClight.offsetArgument,
    ProjectionHeaderClight.objectPointerDataCall,
    ProjectionHeaderClight.objectPointerDataFunctionExpression,
    ProjectionHeaderClight.objectArgument,
    ProjectionHeaderClight.objectPointerDataTemporary,
    objectPointerDataCall, objectArgument, scalarLocation,
    byteOffsetPointer, offsetArgument, valueArgument,
    objectParameter_ne_offsetParameter, objectParameter_ne_valueParameter,
    offsetParameter_ne_valueParameter, objectParameter_ne_temporary,
    offsetParameter_ne_temporary, valueParameter_ne_temporary]

/--
The body of the Clight1 `lean_ctor_set_usize`: when `o`, `i`, `v` and `$t` are
distinct, the three parameters are read from their blocks and `$t` stays a
temporary.
-/
theorem usizeSetFunction_body
    (ids : Identifiers)
    (objectParameter_ne_indexParameter :
      ids.projection.objectParameter ≠ ids.projection.indexParameter)
    (objectParameter_ne_valueParameter :
      ids.projection.objectParameter ≠ ids.valueParameter)
    (indexParameter_ne_valueParameter :
      ids.projection.indexParameter ≠ ids.valueParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.projection.callTemporary)
    (indexParameter_ne_temporary :
      ids.projection.indexParameter ≠ ids.projection.callTemporary)
    (valueParameter_ne_temporary :
      ids.valueParameter ≠ ids.projection.callTemporary) :
    (Clight1Header.usizeSetFunction ids).body =
      .sequence (objectPointerDataCall ids)
        (.assign (usizeLocation ids)
          (valueArgument ids ProjectionHeaderClight.uint64Type)) := by
  simp [Clight1Header.usizeSetFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    ConstructorSetterClight.usizeSetFunction,
    ConstructorSetterClight.usizeStore,
    ConstructorSetterClight.usizeLocation,
    ConstructorSetterClight.valueArgument,
    ProjectionHeaderClight.indexedObjectPointer,
    ProjectionHeaderClight.indexArgument,
    ProjectionHeaderClight.objectPointerDataCall,
    ProjectionHeaderClight.objectPointerDataFunctionExpression,
    ProjectionHeaderClight.objectArgument,
    ProjectionHeaderClight.objectPointerDataTemporary,
    objectPointerDataCall, objectArgument, usizeLocation,
    indexedObjectPointer, indexArgument, valueArgument,
    objectParameter_ne_indexParameter, objectParameter_ne_valueParameter,
    indexParameter_ne_valueParameter, objectParameter_ne_temporary,
    indexParameter_ne_temporary, valueParameter_ne_temporary]

/-- A complete three-argument internal call returning no C value. -/
structure TernaryVoidInternalCalleeExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (first second third : model.Value)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  traces : List model.Trace
  execute :
    ∀ (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal function) [first, second, third]
          (.call none caller callerLocals callerTemps continuation)
          initialMemory)
        traces
        (.executing caller .skip continuation callerLocals callerTemps
          finalMemory)

/--
One call of a Clight1 setter body `$t = lean_ctor_obj_cptr(o); left = right;`
on the arguments `[objectValue, secondValue, argumentValue]`: the entry, which
allocates the parameters and takes `initialMemory` to `bodyMemory`; the read of
`o` from its block and the internal `lean_ctor_obj_cptr` call, which returns
`dataPointerValue` and takes `bodyMemory` to `callMemory`; the assignment of
`right` (value `assignedValue`, converted to `storedValue`) to the location of
`left`, which takes `callMemory` to `storedMemory`; and the release of the
parameter blocks, which takes `storedMemory` to `finalMemory`.
-/
structure SetterExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (function : Clight.Function)
    (left right : Clight.Expr)
    (objectValue secondValue argumentValue dataPointerValue assignedValue
      storedValue : model.Value)
    (initialMemory bodyMemory callMemory storedMemory
      finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry function [objectValue, secondValue, argumentValue]
      initialMemory locals temps bodyMemory
  objectParameter :
    LocalRead model locals bodyMemory ids.projection.objectParameter
      (ProjectionHeaderClight.objectPointerType ids.projection) objectValue
  argumentCast :
    model.cast objectValue
        (ProjectionHeaderClight.objectPointerType ids.projection)
        (ProjectionHeaderClight.objectPointerType ids.projection)
        bodyMemory =
      some objectValue
  classify :
    model.classifyFunction
        (ProjectionHeaderClight.objectPointerDataFunctionExpression
          ids.projection).typeOf =
      some
        ([ProjectionHeaderClight.objectPointerType ids.projection],
          ProjectionHeaderClight.objectPointerPointerType ids.projection,
          Clight.defaultCallingConvention)
  resolution :
    InternalFunctionResolution model locals bodyMemory
      ids.projection.objectPointerData
      (ProjectionHeaderClight.unaryFunctionType
        (ProjectionHeaderClight.objectPointerType ids.projection)
        (ProjectionHeaderClight.objectPointerPointerType ids.projection))
      (objectPointerDataFunction ids)
  objectPointerData :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (objectPointerDataFunction ids) objectValue dataPointerValue
      ids.projection.callTemporary locals temps bodyMemory callMemory
  block : model.Block
  offset : model.Offset
  bitfield : model.Bitfield
  location :
    ClightSemantics.EvalLValue model locals
      (temps.set ids.projection.callTemporary dataPointerValue) callMemory
      left block offset bitfield
  value :
    ClightSemantics.EvalExpr model locals
      (temps.set ids.projection.callTemporary dataPointerValue) callMemory
      right assignedValue
  cast :
    model.cast assignedValue right.typeOf left.typeOf callMemory =
      some storedValue
  assign :
    model.assign left.typeOf callMemory block offset bitfield storedValue
      storedMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) storedMemory finalMemory

/-- The traces of one setter call around those of `lean_ctor_obj_cptr`. -/
def setterExecutionTraces
    (model : ClightSemantics.Model)
    (objectPointerDataTraces : List model.Trace) : List model.Trace :=
  model.emptyTrace ::
    model.emptyTrace ::
      ((model.emptyTrace :: objectPointerDataTraces) ++
      model.emptyTrace ::
        [model.emptyTrace, model.emptyTrace, model.emptyTrace])

/--
A Clight1 setter body runs from the call `f(o, s, v);` to the caller's next
statement with the caller's locals and temporaries and the memory after the
assignment and the release of the parameter blocks.
-/
theorem SetterExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {function : Clight.Function}
    {left right : Clight.Expr}
    {objectValue secondValue argumentValue dataPointerValue assignedValue
      storedValue : model.Value}
    {initialMemory bodyMemory callMemory storedMemory
      finalMemory : model.Memory}
    (execution :
      SetterExecution model functionEntry ids function left right
        objectValue secondValue argumentValue dataPointerValue assignedValue
        storedValue initialMemory bodyMemory callMemory storedMemory
        finalMemory)
    (body :
      function.body =
        .sequence (objectPointerDataCall ids) (.assign left right))
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal function) [objectValue, secondValue, argumentValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (setterExecutionTraces model execution.objectPointerData.traces)
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  clight_steps [execution.entry, body,
    execution.classify,
    execution.resolution.evaluation execution.temps,
    execution.objectParameter.singletonArgument execution.argumentCast,
    execution.resolution.findFunction,
    objectPointerDataFunction_type ids,
    execution.objectPointerData.execute,
    ClightSemantics.Step.assign execution.location execution.value
      execution.cast execution.assign,
    execution.freeLocals]

/-- Package a Clight1 setter execution independently of its caller. -/
def SetterExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {function : Clight.Function}
    {left right : Clight.Expr}
    {objectValue secondValue argumentValue dataPointerValue assignedValue
      storedValue : model.Value}
    {initialMemory bodyMemory callMemory storedMemory
      finalMemory : model.Memory}
    (execution :
      SetterExecution model functionEntry ids function left right
        objectValue secondValue argumentValue dataPointerValue assignedValue
        storedValue initialMemory bodyMemory callMemory storedMemory
        finalMemory)
    (body :
      function.body =
        .sequence (objectPointerDataCall ids) (.assign left right))
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    TernaryVoidInternalCalleeExecution model functionEntry function
      objectValue secondValue argumentValue callerLocals callerTemps
      initialMemory finalMemory where
  traces := setterExecutionTraces model execution.objectPointerData.traces
  execute := fun caller continuation =>
    execution.steps body caller callerLocals callerTemps continuation

end LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter
