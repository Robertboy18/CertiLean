/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Data

/-!
# Clight1 executions of the reference-count helpers

The data runtime header uses `DataRuntimeHeaderClight.getRcFunction`,
`DataRuntimeHeaderClight.subRcFunction` and
`DataRuntimeHeaderClight.decRefFunction`. They are the `clightgen` bodies of
`lean_internal_get_rc`, `lean_internal_sub_rc` and `lean_dec_ref` with their
parameters restored by `withoutLiftedLocals`, so the parameters `o` and `sub`
live in memory and every read of them is a `LocalRead`, while the call results
of `lean_dec_ref` stay temporaries. Entry, body and exit memories are distinct,
and every helper call inside `lean_dec_ref` has its own memory before and after.

This module proves:
* the body equations `getRcFunction_body` (`return o->m_rc;`),
  `subRcFunction_body` (`o->m_rc = o->m_rc - sub;`, when `o` and `sub` are
  different identifiers) and `decRefFunction_body` (when neither call
  temporary is `o`);
* `ReferenceCountRead.lvalue` and `ReferenceCountRead.evaluation`, the location
  and value of `o->m_rc` from a memory-bound `o`;
* `GetRcExecution.callee` and `SubRcExecution.callee`, one complete call of each
  helper from its function entry to the caller's continuation;
* the three paths of `lean_dec_ref`, each as one complete call from the given
  helper calls: `DecRefDecrementExecution.callee` (first count `> 1`, then
  `lean_internal_sub_rc(o, 1)`), `DecRefZeroExecution.callee` (both tests
  fail) and `DecRefColdExecution.callee` (first count `<= 1`, second count
  nonzero, then the external `lean_dec_ref_cold(o)`). The cold path takes the
  external function and its transition as fields and fixes no contract for it.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.InternalExecution

/-- The Clight1 field `o->m_rc`. -/
def referenceCount (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Expr :=
  .field (.dereference (objectArgument ids) ids.projection.objectType)
    ids.projection.referenceCountField CtorReleaseHeaderClight.signedIntType

/-- The Clight1 read of the parameter `sub`. -/
def subtrahendArgument (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Expr :=
  .variable ids.subParameter CtorReleaseHeaderClight.signedIntType

/-- The Clight1 statement `o->m_rc = o->m_rc - sub`. -/
def subtractReferenceCount (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Statement :=
  .assign (referenceCount ids)
    (.binary .sub (referenceCount ids) (subtrahendArgument ids)
      CtorReleaseHeaderClight.signedIntType)

/-- The body of the Clight1 `lean_internal_get_rc` is `return o->m_rc;`, with `o` read from its
block. -/
@[simp]
theorem getRcFunction_body (ids : CtorReleaseHeaderClight.Identifiers) :
    (DataRuntimeHeaderClight.getRcFunction ids).body =
      .return (some (referenceCount ids)) := by
  simp [DataRuntimeHeaderClight.getRcFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    CtorReleaseHeaderClight.getRcFunction,
    CtorReleaseHeaderClight.referenceCount,
    ObjectHeaderIdentifiers.objectArgument,
    referenceCount, objectArgument]

/-- If `o` and `sub` are different identifiers, the body of the Clight1 `lean_internal_sub_rc` is
`o->m_rc = o->m_rc - sub;` (`subtractReferenceCount`). -/
theorem subRcFunction_body (ids : CtorReleaseHeaderClight.Identifiers)
    (distinct : ids.projection.objectParameter ≠ ids.subParameter) :
    (DataRuntimeHeaderClight.subRcFunction ids).body =
      subtractReferenceCount ids := by
  simp [DataRuntimeHeaderClight.subRcFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    CtorReleaseHeaderClight.subRcFunction,
    CtorReleaseHeaderClight.subtractReferenceCount,
    CtorReleaseHeaderClight.subtrahendArgument,
    CtorReleaseHeaderClight.referenceCount,
    ObjectHeaderIdentifiers.objectArgument,
    subtractReferenceCount, subtrahendArgument,
    referenceCount, objectArgument, distinct]

/-- A read of `o->m_rc` where `o` is read from its Clight1 memory block. -/
structure ReferenceCountRead
    (model : ClightSemantics.Model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (objectValue referenceCountValue : model.Value) : Type where
  parameter :
    LocalRead model locals memory ids.projection.objectParameter
      ids.projection.objectPointerType objectValue
  objectBlock : model.Block
  objectOffset : model.Offset
  fieldDelta : model.Offset
  fieldBitfield : model.Bitfield
  objectValue_eq :
    objectValue = model.pointerValue objectBlock objectOffset
  objectByReference :
    model.dereference ids.projection.objectType memory objectBlock
      objectOffset model.fullBitfield
      (model.pointerValue objectBlock objectOffset)
  fieldOffset :
    model.structFieldOffset ids.projection.objectComposite
        ids.projection.referenceCountField =
      some (fieldDelta, fieldBitfield)
  fieldLoad :
    model.dereference CtorReleaseHeaderClight.signedIntType memory objectBlock
      (model.addOffset objectOffset fieldDelta) fieldBitfield
      referenceCountValue

/-- Given a `ReferenceCountRead`, `*o` evaluates by reference to the object pointer
`pointerValue objectBlock objectOffset`, in any temporaries. -/
theorem ReferenceCountRead.objectDereference
    {model : ClightSemantics.Model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue referenceCountValue : model.Value}
    (read :
      ReferenceCountRead model ids locals memory objectValue
        referenceCountValue) :
    ClightSemantics.EvalExpr model locals temps memory
      (.dereference (objectArgument ids) ids.projection.objectType)
      (model.pointerValue read.objectBlock read.objectOffset) := by
  have argument :
      ClightSemantics.EvalExpr model locals temps memory
        (objectArgument ids)
        (model.pointerValue read.objectBlock read.objectOffset) := by
    simpa [objectArgument, read.objectValue_eq] using
      (read.parameter.evaluation (temps := temps))
  exact .lvalue (.dereference argument) read.objectByReference

/-- Given a `ReferenceCountRead`, the l-value `o->m_rc` is at the block `objectBlock` and the offset
`addOffset objectOffset fieldDelta`, with the bit field `fieldBitfield`, in any temporaries. -/
theorem ReferenceCountRead.lvalue
    {model : ClightSemantics.Model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue referenceCountValue : model.Value}
    (read :
      ReferenceCountRead model ids locals memory objectValue
        referenceCountValue) :
    ClightSemantics.EvalLValue model locals temps memory
      (referenceCount ids) read.objectBlock
      (model.addOffset read.objectOffset read.fieldDelta)
      read.fieldBitfield :=
  .structField read.objectDereference rfl read.fieldOffset

/-- Given a `ReferenceCountRead`, `o->m_rc` evaluates to `referenceCountValue`, in any
temporaries. -/
theorem ReferenceCountRead.evaluation
    {model : ClightSemantics.Model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue referenceCountValue : model.Value}
    (read :
      ReferenceCountRead model ids locals memory objectValue
        referenceCountValue) :
    ClightSemantics.EvalExpr model locals temps memory
      (referenceCount ids) referenceCountValue :=
  .lvalue read.lvalue read.fieldLoad

/-- Clight1 execution data for one call of `lean_internal_get_rc`. -/
structure GetRcExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue referenceCountValue resultValue : model.Value)
    (initialMemory bodyMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (DataRuntimeHeaderClight.getRcFunction ids)
      [objectValue] initialMemory locals temps bodyMemory
  countRead :
    ReferenceCountRead model ids locals bodyMemory objectValue
      referenceCountValue
  returnCast :
    model.cast referenceCountValue CtorReleaseHeaderClight.signedIntType CtorReleaseHeaderClight.signedIntType
        bodyMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) bodyMemory
      finalMemory

/-- A `GetRcExecution` as the `UnaryReturnExecution` of the Clight1 `lean_internal_get_rc`, whose
return expression `o->m_rc` evaluates to `referenceCountValue`. -/
def GetRcExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue referenceCountValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      GetRcExecution model functionEntry ids objectValue
        referenceCountValue resultValue initialMemory bodyMemory
        finalMemory) :
    UnaryReturnExecution model functionEntry
      (DataRuntimeHeaderClight.getRcFunction ids) (referenceCount ids)
      objectValue referenceCountValue resultValue
      initialMemory bodyMemory finalMemory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.countRead.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

/-- One complete call `result = lean_internal_get_rc(o)` of the Clight1 body. -/
def GetRcExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue referenceCountValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      GetRcExecution model functionEntry ids objectValue
        referenceCountValue resultValue initialMemory bodyMemory
        finalMemory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.getRcFunction ids) objectValue
      resultValue result callerLocals callerTemps initialMemory
      finalMemory :=
  execution.toUnaryReturn.callee (getRcFunction_body ids) result
    callerLocals callerTemps

/-- Clight1 execution data for one call of `lean_internal_sub_rc`. -/
structure SubRcExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue subtrahendValue referenceCountValue subtractedValue
      storedValue : model.Value)
    (initialMemory bodyMemory storedMemory finalMemory :
      model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (DataRuntimeHeaderClight.subRcFunction ids)
      [objectValue, subtrahendValue] initialMemory locals temps
      bodyMemory
  subtrahend :
    LocalRead model locals bodyMemory ids.subParameter CtorReleaseHeaderClight.signedIntType
      subtrahendValue
  countRead :
    ReferenceCountRead model ids locals bodyMemory objectValue
      referenceCountValue
  subtraction :
    model.binary .sub referenceCountValue CtorReleaseHeaderClight.signedIntType
        subtrahendValue CtorReleaseHeaderClight.signedIntType bodyMemory =
      some subtractedValue
  cast :
    model.cast subtractedValue CtorReleaseHeaderClight.signedIntType CtorReleaseHeaderClight.signedIntType
        bodyMemory =
      some storedValue
  assign :
    model.assign CtorReleaseHeaderClight.signedIntType bodyMemory
      countRead.objectBlock
      (model.addOffset countRead.objectOffset
        countRead.fieldDelta)
      countRead.fieldBitfield storedValue storedMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) storedMemory
      finalMemory

/-- The store `o->m_rc = o->m_rc - sub` of one `lean_internal_sub_rc` call. -/
theorem SubRcExecution.step
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue subtrahendValue referenceCountValue subtractedValue
      storedValue : model.Value}
    {initialMemory bodyMemory storedMemory finalMemory : model.Memory}
    (execution :
      SubRcExecution model functionEntry ids objectValue
        subtrahendValue referenceCountValue subtractedValue storedValue
        initialMemory bodyMemory storedMemory finalMemory)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Step model functionEntry
      (.executing (DataRuntimeHeaderClight.subRcFunction ids)
        (subtractReferenceCount ids) continuation execution.locals
        execution.temps bodyMemory)
      model.emptyTrace
      (.executing (DataRuntimeHeaderClight.subRcFunction ids) .skip
        continuation execution.locals execution.temps storedMemory) :=
  .assign execution.countRead.lvalue
    (.binary execution.countRead.evaluation
      execution.subtrahend.evaluation execution.subtraction)
    execution.cast execution.assign

/-- If `o` and `sub` are different identifiers, a call `lean_internal_sub_rc(o, sub)` runs in four
empty-trace steps from its call state to the caller's continuation, with the caller's temporaries
unchanged and the memory `finalMemory`. -/
theorem SubRcExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue subtrahendValue referenceCountValue subtractedValue
      storedValue : model.Value}
    {initialMemory bodyMemory storedMemory finalMemory : model.Memory}
    (execution :
      SubRcExecution model functionEntry ids objectValue
        subtrahendValue referenceCountValue subtractedValue storedValue
        initialMemory bodyMemory storedMemory finalMemory)
    (distinct : ids.projection.objectParameter ≠ ids.subParameter)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.subRcFunction ids))
        [objectValue, subtrahendValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace]
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  clight_steps [execution.entry, subRcFunction_body ids distinct,
    execution.step, execution.freeLocals]

/-- One complete call `lean_internal_sub_rc(o, sub)` of the Clight1 body. -/
def SubRcExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue subtrahendValue referenceCountValue subtractedValue
      storedValue : model.Value}
    {initialMemory bodyMemory storedMemory finalMemory : model.Memory}
    (execution :
      SubRcExecution model functionEntry ids objectValue
        subtrahendValue referenceCountValue subtractedValue storedValue
        initialMemory bodyMemory storedMemory finalMemory)
    (distinct : ids.projection.objectParameter ≠ ids.subParameter)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    CtorReleaseExecution.BinaryVoidInternalCalleeExecution model
      functionEntry (DataRuntimeHeaderClight.subRcFunction ids)
      objectValue subtrahendValue callerLocals callerTemps
      initialMemory finalMemory where
  traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace,
      model.emptyTrace]
  execute := fun caller continuation =>
    execution.steps distinct caller callerLocals callerTemps
      continuation

/-! ## `lean_dec_ref` -/

/-- The Clight1 count read `result = lean_internal_get_rc(o)`. -/
def getRcCall (ids : CtorReleaseHeaderClight.Identifiers)
    (result : Clight.Ident) : Clight.Statement :=
  .call (some result) (ids.projection.getRcFunctionExpression ids.getRc)
    [objectArgument ids]

/-- The Clight1 decrement `lean_internal_sub_rc(o, 1)`. -/
def subRcCall (ids : CtorReleaseHeaderClight.Identifiers) :
    Clight.Statement :=
  .call none (CtorReleaseHeaderClight.subRcFunctionExpression ids)
    [objectArgument ids, CtorReleaseHeaderClight.one]

/-- The Clight1 release call `lean_dec_ref_cold(o)`. -/
def decRefColdCall (ids : CtorReleaseHeaderClight.Identifiers) :
    Clight.Statement :=
  .call none (CtorReleaseHeaderClight.decRefColdFunctionExpression ids)
    [objectArgument ids]

/-- The Clight1 else branch of `lean_dec_ref`. -/
def decRefElse (ids : CtorReleaseHeaderClight.Identifiers) :
    Clight.Statement :=
  .sequence (getRcCall ids ids.projection.callTemporary)
    (.ifThenElse (CtorReleaseHeaderClight.innerCondition ids)
      (decRefColdCall ids) .skip)

/-- The Clight1 outer `if` of `lean_dec_ref`. -/
def outerBranch (ids : CtorReleaseHeaderClight.Identifiers) :
    Clight.Statement :=
  .ifThenElse (CtorReleaseHeaderClight.outerCondition ids)
    (subRcCall ids) (decRefElse ids)

/--
The Clight1 body of `lean_dec_ref`, when neither call temporary is the
parameter `o`.
-/
theorem decRefFunction_body (ids : CtorReleaseHeaderClight.Identifiers)
    (secondDistinct :
      ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct :
      ids.projection.callTemporary ≠ ids.projection.objectParameter) :
    (DataRuntimeHeaderClight.decRefFunction ids).body =
      .sequence (getRcCall ids ids.secondCallTemporary)
        (outerBranch ids) := by
  simp [DataRuntimeHeaderClight.decRefFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    CtorReleaseHeaderClight.decRefFunction,
    CtorReleaseHeaderClight.outerBranch,
    CtorReleaseHeaderClight.decRefElse,
    CtorReleaseHeaderClight.innerBranch,
    CtorReleaseHeaderClight.getRcCall,
    CtorReleaseHeaderClight.subRcCall,
    CtorReleaseHeaderClight.decRefColdCall,
    CtorReleaseHeaderClight.outerCondition,
    CtorReleaseHeaderClight.innerCondition,
    CtorReleaseHeaderClight.outerCount,
    CtorReleaseHeaderClight.innerCount,
    ObjectHeaderIdentifiers.getRcFunctionExpression,
    CtorReleaseHeaderClight.subRcFunctionExpression,
    CtorReleaseHeaderClight.decRefColdFunctionExpression,
    CtorReleaseHeaderClight.one, CtorReleaseHeaderClight.zero,
    ObjectHeaderIdentifiers.objectArgument,
    getRcCall, subRcCall, decRefColdCall, decRefElse, outerBranch,
    objectArgument, Ne.symm secondDistinct, Ne.symm callDistinct]

/-- The function type of the Clight1 `lean_internal_get_rc` is `int (lean_object *)`. -/
theorem getRcFunction_type (ids : CtorReleaseHeaderClight.Identifiers) :
    ClightSemantics.functionType
        (DataRuntimeHeaderClight.getRcFunction ids) =
      ids.projection.unaryFunctionType CtorReleaseHeaderClight.signedIntType :=
  rfl

/-- The function type of the Clight1 `lean_internal_sub_rc` is `subRcFunctionType`, that is
`void (lean_object *, int)`. -/
theorem subRcFunction_type (ids : CtorReleaseHeaderClight.Identifiers) :
    ClightSemantics.functionType
        (DataRuntimeHeaderClight.subRcFunction ids) =
      CtorReleaseHeaderClight.subRcFunctionType ids :=
  rfl

/-- The argument list `[o]` of a Clight1 helper call. -/
theorem objectArgumentList
    {model : ClightSemantics.Model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue : model.Value}
    (parameter :
      LocalRead model locals memory ids.projection.objectParameter
        ids.projection.objectPointerType objectValue)
    (argumentCast :
      model.cast objectValue ids.projection.objectPointerType
          ids.projection.objectPointerType memory =
        some objectValue) :
    ClightSemantics.EvalExprList model locals temps memory
      [objectArgument ids] [ids.projection.objectPointerType]
      [objectValue] :=
  parameter.singletonArgument argumentCast

/--
The common Clight1 `lean_dec_ref` prefix: enter the function, read the count
with `lean_internal_get_rc`, and evaluate the `count > 1` test.
-/
structure DecRefPrefixExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue countValue comparisonValue : model.Value)
    (decision : Bool)
    (initialMemory entryMemory countMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (DataRuntimeHeaderClight.decRefFunction ids)
      [objectValue] initialMemory locals temps entryMemory
  parameter :
    LocalRead model locals entryMemory ids.projection.objectParameter
      ids.projection.objectPointerType objectValue
  secondCallTemporary_ne_objectParameter :
    ids.secondCallTemporary ≠ ids.projection.objectParameter
  callTemporary_ne_objectParameter :
    ids.projection.callTemporary ≠ ids.projection.objectParameter
  argumentCast :
    model.cast objectValue ids.projection.objectPointerType
        ids.projection.objectPointerType entryMemory =
      some objectValue
  classifyGetRc :
    model.classifyFunction
        (ids.projection.getRcFunctionExpression ids.getRc).typeOf =
      some
        ([ids.projection.objectPointerType],
          CtorReleaseHeaderClight.signedIntType,
          Clight.defaultCallingConvention)
  getRcResolution :
    InternalFunctionExecution.Resolution model locals entryMemory
      ids.getRc (ids.projection.unaryFunctionType CtorReleaseHeaderClight.signedIntType)
      (DataRuntimeHeaderClight.getRcFunction ids)
  getRcCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.getRcFunction ids) objectValue countValue
      ids.secondCallTemporary locals temps entryMemory countMemory
  comparison :
    model.binary .greater countValue CtorReleaseHeaderClight.signedIntType
        (model.intValue (UInt32.ofNat 1))
        CtorReleaseHeaderClight.signedIntType countMemory =
      some comparisonValue
  condition :
    model.boolValue comparisonValue CtorReleaseHeaderClight.signedIntType
        countMemory =
      some decision

namespace DecRefPrefixExecution

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue countValue comparisonValue : model.Value}
    {decision : Bool}
    {initialMemory entryMemory countMemory : model.Memory}

/-- Once the first count read has stored `countValue` in `_t'2`, the outer test `_t'2 > 1` evaluates
to `comparisonValue`. -/
theorem conditionEvaluation
    (execution :
      DecRefPrefixExecution model functionEntry ids objectValue
        countValue comparisonValue decision initialMemory entryMemory
        countMemory) :
    ClightSemantics.EvalExpr model execution.locals
      (execution.temps.set ids.secondCallTemporary countValue) countMemory
      (CtorReleaseHeaderClight.outerCondition ids) comparisonValue :=
  .binary
    (.temp (by simp [ClightSemantics.TempEnvironment.set]))
    .constInt execution.comparison

/-- Execute the first count read into `secondCallTemporary`. -/
theorem callSteps
    (execution :
      DecRefPrefixExecution model functionEntry ids objectValue
        countValue comparisonValue decision initialMemory entryMemory
        countMemory)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing (DataRuntimeHeaderClight.decRefFunction ids)
        (getRcCall ids ids.secondCallTemporary) continuation
        execution.locals execution.temps entryMemory)
      (model.emptyTrace :: execution.getRcCallee.traces)
      (.executing (DataRuntimeHeaderClight.decRefFunction ids) .skip
        continuation execution.locals
        (execution.temps.set ids.secondCallTemporary countValue)
        countMemory) := by
  clight_steps [execution.classifyGetRc,
    execution.getRcResolution.evaluation execution.temps,
    objectArgumentList (temps := execution.temps) execution.parameter
      execution.argumentCast,
    execution.getRcResolution.findFunction, getRcFunction_type ids,
    execution.getRcCallee.execute
      (DataRuntimeHeaderClight.decRefFunction ids) continuation]

end DecRefPrefixExecution

/-- The Clight1 `count > 1` path through `lean_dec_ref`. -/
structure DecRefDecrementExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue countValue comparisonValue oneValue : model.Value)
    (initialMemory entryMemory countMemory decrementedMemory
      finalMemory : model.Memory) : Type where
  common :
    DecRefPrefixExecution model functionEntry ids objectValue countValue
      comparisonValue true initialMemory entryMemory countMemory
  parameter :
    LocalRead model common.locals countMemory
      ids.projection.objectParameter
      ids.projection.objectPointerType objectValue
  argumentCast :
    model.cast objectValue ids.projection.objectPointerType
        ids.projection.objectPointerType countMemory =
      some objectValue
  oneCast :
    model.cast (model.intValue (UInt32.ofNat 1))
        CtorReleaseHeaderClight.signedIntType
        CtorReleaseHeaderClight.signedIntType countMemory =
      some oneValue
  classifySubRc :
    model.classifyFunction
        (CtorReleaseHeaderClight.subRcFunctionExpression ids).typeOf =
      some
        ([ids.projection.objectPointerType,
            CtorReleaseHeaderClight.signedIntType], .void,
          Clight.defaultCallingConvention)
  subRcResolution :
    InternalFunctionExecution.Resolution model common.locals countMemory
      ids.subRc (CtorReleaseHeaderClight.subRcFunctionType ids)
      (DataRuntimeHeaderClight.subRcFunction ids)
  subRcCallee :
    CtorReleaseExecution.BinaryVoidInternalCalleeExecution model
      functionEntry (DataRuntimeHeaderClight.subRcFunction ids)
      objectValue oneValue common.locals
      (common.temps.set ids.secondCallTemporary countValue)
      countMemory decrementedMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals common.locals)
      decrementedMemory finalMemory

/-- The traces of one Clight1 `count > 1` call of `lean_dec_ref`. -/
def decRefDecrementTraces
    (model : ClightSemantics.Model)
    (getRcTraces subRcTraces : List model.Trace) : List model.Trace :=
  model.emptyTrace ::
    ((model.emptyTrace :: model.emptyTrace :: getRcTraces) ++
      model.emptyTrace :: model.emptyTrace ::
        ((model.emptyTrace :: subRcTraces) ++
          [model.emptyTrace, model.emptyTrace]))

/-- A call `lean_dec_ref(o)` on the `count > 1` path runs from its call state to the caller's
continuation, with the caller's temporaries unchanged and the traces `decRefDecrementTraces` of its
`lean_internal_get_rc` and `lean_internal_sub_rc` calls. -/
theorem DecRefDecrementExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue countValue comparisonValue oneValue : model.Value}
    {initialMemory entryMemory countMemory decrementedMemory
      finalMemory : model.Memory}
    (execution :
      DecRefDecrementExecution model functionEntry ids objectValue
        countValue comparisonValue oneValue initialMemory entryMemory
        countMemory decrementedMemory finalMemory)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.decRefFunction ids))
        [objectValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (decRefDecrementTraces model execution.common.getRcCallee.traces
        execution.subRcCallee.traces)
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  clight_steps [execution.common.entry,
    decRefFunction_body ids
      execution.common.secondCallTemporary_ne_objectParameter
      execution.common.callTemporary_ne_objectParameter,
    execution.common.callSteps,
    execution.common.conditionEvaluation, execution.common.condition,
    execution.classifySubRc,
    execution.subRcResolution.evaluation
      (execution.common.temps.set ids.secondCallTemporary countValue),
    ClightSemantics.EvalExprList.cons
      execution.parameter.evaluation execution.argumentCast
      (.cons .constInt execution.oneCast .nil),
    execution.subRcResolution.findFunction, subRcFunction_type ids,
    execution.subRcCallee.execute, execution.freeLocals]

/-- One complete Clight1 `count > 1` call `lean_dec_ref(o)`. -/
def DecRefDecrementExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue countValue comparisonValue oneValue : model.Value}
    {initialMemory entryMemory countMemory decrementedMemory
      finalMemory : model.Memory}
    (execution :
      DecRefDecrementExecution model functionEntry ids objectValue
        countValue comparisonValue oneValue initialMemory entryMemory
        countMemory decrementedMemory finalMemory)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    CtorReleaseExecution.UnaryVoidInternalCalleeExecution model
      functionEntry (DataRuntimeHeaderClight.decRefFunction ids)
      objectValue callerLocals callerTemps initialMemory finalMemory where
  traces :=
    decRefDecrementTraces model execution.common.getRcCallee.traces
      execution.subRcCallee.traces
  execute := fun caller continuation =>
    execution.steps caller callerLocals callerTemps continuation

/-- Temporaries after both Clight1 count reads of `lean_dec_ref`. -/
def afterInnerCount
    {model : ClightSemantics.Model}
    (ids : CtorReleaseHeaderClight.Identifiers)
    (temps : ClightSemantics.TempEnvironment model)
    (outerCountValue innerCountValue : model.Value) :
    ClightSemantics.TempEnvironment model :=
  (temps.set ids.secondCallTemporary outerCountValue).set
    ids.projection.callTemporary innerCountValue

/-- The second Clight1 count read and the `count != 0` test of the else branch. -/
structure InnerTestExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue : model.Value)
    (decision : Bool)
    (initialMemory entryMemory countMemory innerCountMemory :
      model.Memory) : Type where
  common :
    DecRefPrefixExecution model functionEntry ids objectValue
      outerCountValue outerComparisonValue false initialMemory entryMemory
      countMemory
  parameter :
    LocalRead model common.locals countMemory
      ids.projection.objectParameter
      ids.projection.objectPointerType objectValue
  argumentCast :
    model.cast objectValue ids.projection.objectPointerType
        ids.projection.objectPointerType countMemory =
      some objectValue
  getRcResolution :
    InternalFunctionExecution.Resolution model common.locals countMemory
      ids.getRc (ids.projection.unaryFunctionType CtorReleaseHeaderClight.signedIntType)
      (DataRuntimeHeaderClight.getRcFunction ids)
  getRcCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.getRcFunction ids) objectValue
      innerCountValue ids.projection.callTemporary common.locals
      (common.temps.set ids.secondCallTemporary outerCountValue)
      countMemory innerCountMemory
  comparison :
    model.binary .notEqual innerCountValue
        CtorReleaseHeaderClight.signedIntType
        (model.intValue (UInt32.ofNat 0))
        CtorReleaseHeaderClight.signedIntType innerCountMemory =
      some innerComparisonValue
  condition :
    model.boolValue innerComparisonValue
        CtorReleaseHeaderClight.signedIntType innerCountMemory =
      some decision

namespace InnerTestExecution

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue : model.Value}
    {decision : Bool}
    {initialMemory entryMemory countMemory innerCountMemory :
      model.Memory}

/-- After both count reads (`afterInnerCount`), the inner test `_t'1 != 0` evaluates to
`innerComparisonValue`. -/
theorem conditionEvaluation
    (execution :
      InnerTestExecution model functionEntry ids objectValue
        outerCountValue outerComparisonValue innerCountValue
        innerComparisonValue decision initialMemory entryMemory
        countMemory innerCountMemory) :
    ClightSemantics.EvalExpr model execution.common.locals
      (afterInnerCount ids execution.common.temps outerCountValue
        innerCountValue)
      innerCountMemory (CtorReleaseHeaderClight.innerCondition ids)
      innerComparisonValue :=
  .binary
    (.temp (by simp [afterInnerCount, ClightSemantics.TempEnvironment.set]))
    .constInt execution.comparison

/-- Execute the second count read into `projection.callTemporary`. -/
theorem callSteps
    (execution :
      InnerTestExecution model functionEntry ids objectValue
        outerCountValue outerComparisonValue innerCountValue
        innerComparisonValue decision initialMemory entryMemory
        countMemory innerCountMemory)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing (DataRuntimeHeaderClight.decRefFunction ids)
        (getRcCall ids ids.projection.callTemporary) continuation
        execution.common.locals
        (execution.common.temps.set ids.secondCallTemporary
          outerCountValue)
        countMemory)
      (model.emptyTrace :: execution.getRcCallee.traces)
      (.executing (DataRuntimeHeaderClight.decRefFunction ids) .skip
        continuation execution.common.locals
        (afterInnerCount ids execution.common.temps outerCountValue
          innerCountValue)
        innerCountMemory) := by
  clight_steps [execution.common.classifyGetRc,
    execution.getRcResolution.evaluation
      (execution.common.temps.set ids.secondCallTemporary
        outerCountValue),
    objectArgumentList
      (temps :=
        execution.common.temps.set ids.secondCallTemporary
          outerCountValue)
      execution.parameter execution.argumentCast,
    execution.getRcResolution.findFunction, getRcFunction_type ids,
    afterInnerCount,
    execution.getRcCallee.execute
      (DataRuntimeHeaderClight.decRefFunction ids) continuation]

end InnerTestExecution

/-- The Clight1 path of `lean_dec_ref` on which the `> 1` and `!= 0` tests both fail. -/
structure DecRefZeroExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue : model.Value)
    (initialMemory entryMemory countMemory innerCountMemory
      finalMemory : model.Memory) : Type where
  inner :
    InnerTestExecution model functionEntry ids objectValue
      outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue false initialMemory entryMemory countMemory
      innerCountMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals inner.common.locals)
      innerCountMemory finalMemory

/-- The traces of one Clight1 zero-count call of `lean_dec_ref`. -/
def decRefZeroTraces
    (model : ClightSemantics.Model)
    (outerTraces innerTraces : List model.Trace) : List model.Trace :=
  model.emptyTrace ::
    ((model.emptyTrace :: model.emptyTrace :: outerTraces) ++
      model.emptyTrace :: model.emptyTrace ::
        (model.emptyTrace ::
          (model.emptyTrace :: innerTraces) ++
            model.emptyTrace :: model.emptyTrace ::
              [model.emptyTrace, model.emptyTrace]))

/-- A call `lean_dec_ref(o)` on which both tests fail runs from its call state to the caller's
continuation, with the caller's temporaries unchanged and the traces `decRefZeroTraces` of its two
count reads. -/
theorem DecRefZeroExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue : model.Value}
    {initialMemory entryMemory countMemory innerCountMemory
      finalMemory : model.Memory}
    (execution :
      DecRefZeroExecution model functionEntry ids objectValue
        outerCountValue outerComparisonValue innerCountValue
        innerComparisonValue initialMemory entryMemory countMemory
        innerCountMemory finalMemory)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.decRefFunction ids))
        [objectValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (decRefZeroTraces model execution.inner.common.getRcCallee.traces
        execution.inner.getRcCallee.traces)
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  clight_steps [execution.inner.common.entry,
    decRefFunction_body ids
      execution.inner.common.secondCallTemporary_ne_objectParameter
      execution.inner.common.callTemporary_ne_objectParameter,
    execution.inner.common.callSteps,
    execution.inner.common.conditionEvaluation,
    execution.inner.common.condition, execution.inner.callSteps,
    execution.inner.conditionEvaluation, execution.inner.condition,
    execution.freeLocals]

/-- One complete Clight1 zero-count call `lean_dec_ref(o)`. -/
def DecRefZeroExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue : model.Value}
    {initialMemory entryMemory countMemory innerCountMemory
      finalMemory : model.Memory}
    (execution :
      DecRefZeroExecution model functionEntry ids objectValue
        outerCountValue outerComparisonValue innerCountValue
        innerComparisonValue initialMemory entryMemory countMemory
        innerCountMemory finalMemory)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    CtorReleaseExecution.UnaryVoidInternalCalleeExecution model
      functionEntry (DataRuntimeHeaderClight.decRefFunction ids)
      objectValue callerLocals callerTemps initialMemory finalMemory where
  traces :=
    decRefZeroTraces model execution.inner.common.getRcCallee.traces
      execution.inner.getRcCallee.traces
  execute := fun caller continuation =>
    execution.steps caller callerLocals callerTemps continuation

/-- An external function with the parameter types `[lean_object *]` and the result `void` has the
function type `void (lean_object *)`. -/
theorem externalUnaryVoid_type
    (ids : CtorReleaseHeaderClight.Identifiers)
    (external : Clight.ExternalFunction) :
    ClightSemantics.fundefType
        (.external external [ids.projection.objectPointerType]
          .void Clight.defaultCallingConvention) =
      ids.projection.unaryFunctionType .void :=
  rfl

/--
The Clight1 path of `lean_dec_ref` that calls the external
`lean_dec_ref_cold`: the first count is at most `1` and the second is
nonzero. `external` is the declared `lean_dec_ref_cold` and `externalCall` is
its transition; this structure fixes no contract for it.
-/
structure DecRefColdExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (external : Clight.ExternalFunction)
    (objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue externalResult : model.Value)
    (initialMemory entryMemory countMemory innerCountMemory callMemory
      finalMemory : model.Memory) : Type where
  inner :
    InnerTestExecution model functionEntry ids objectValue
      outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue true initialMemory entryMemory countMemory
      innerCountMemory
  parameter :
    LocalRead model inner.common.locals innerCountMemory
      ids.projection.objectParameter
      ids.projection.objectPointerType objectValue
  argumentCast :
    model.cast objectValue ids.projection.objectPointerType
        ids.projection.objectPointerType innerCountMemory =
      some objectValue
  classify :
    model.classifyFunction
        (CtorReleaseHeaderClight.decRefColdFunctionExpression ids).typeOf =
      some
        ([ids.projection.objectPointerType], .void,
          Clight.defaultCallingConvention)
  resolution :
    ExternalFunctionExecution.Resolution model inner.common.locals
      innerCountMemory ids.decRefCold
      [ids.projection.objectPointerType] .void
      Clight.defaultCallingConvention external
  trace : model.Trace
  externalCall :
    model.externalCall external [objectValue] innerCountMemory trace
      externalResult callMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals inner.common.locals)
      callMemory finalMemory

/-- The traces of one Clight1 cold-release call of `lean_dec_ref`. -/
def decRefColdTraces
    (model : ClightSemantics.Model)
    (outerTraces innerTraces : List model.Trace)
    (externalTrace : model.Trace) : List model.Trace :=
  model.emptyTrace ::
    ((model.emptyTrace :: model.emptyTrace :: outerTraces) ++
      model.emptyTrace :: model.emptyTrace ::
        (model.emptyTrace ::
          (model.emptyTrace :: innerTraces) ++
            model.emptyTrace :: model.emptyTrace ::
              ([model.emptyTrace, externalTrace, model.emptyTrace] ++
                [model.emptyTrace, model.emptyTrace])))

/-- A call `lean_dec_ref(o)` on the cold path runs through both count reads and the external call
`lean_dec_ref_cold(o)` to the caller's continuation, with the caller's temporaries unchanged and the
traces `decRefColdTraces`, which include the trace of the external call. -/
theorem DecRefColdExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {external : Clight.ExternalFunction}
    {objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue externalResult : model.Value}
    {initialMemory entryMemory countMemory innerCountMemory callMemory
      finalMemory : model.Memory}
    (execution :
      DecRefColdExecution model functionEntry ids external objectValue
        outerCountValue outerComparisonValue innerCountValue
        innerComparisonValue externalResult initialMemory entryMemory
        countMemory innerCountMemory callMemory finalMemory)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.decRefFunction ids))
        [objectValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (decRefColdTraces model execution.inner.common.getRcCallee.traces
        execution.inner.getRcCallee.traces execution.trace)
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  clight_steps [execution.inner.common.entry,
    decRefFunction_body ids
      execution.inner.common.secondCallTemporary_ne_objectParameter
      execution.inner.common.callTemporary_ne_objectParameter,
    execution.inner.common.callSteps,
    execution.inner.common.conditionEvaluation,
    execution.inner.common.condition, execution.inner.callSteps,
    execution.inner.conditionEvaluation, execution.inner.condition,
    execution.classify,
    execution.resolution.evaluation
      (afterInnerCount ids execution.inner.common.temps outerCountValue
        innerCountValue),
    objectArgumentList
      (temps :=
        afterInnerCount ids execution.inner.common.temps outerCountValue
          innerCountValue)
      execution.parameter execution.argumentCast,
    execution.resolution.findFunction, externalUnaryVoid_type ids external,
    execution.externalCall, execution.freeLocals]

/-- One complete Clight1 cold-release call `lean_dec_ref(o)`. -/
def DecRefColdExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {external : Clight.ExternalFunction}
    {objectValue outerCountValue outerComparisonValue innerCountValue
      innerComparisonValue externalResult : model.Value}
    {initialMemory entryMemory countMemory innerCountMemory callMemory
      finalMemory : model.Memory}
    (execution :
      DecRefColdExecution model functionEntry ids external objectValue
        outerCountValue outerComparisonValue innerCountValue
        innerComparisonValue externalResult initialMemory entryMemory
        countMemory innerCountMemory callMemory finalMemory)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    CtorReleaseExecution.UnaryVoidInternalCalleeExecution model
      functionEntry (DataRuntimeHeaderClight.decRefFunction ids)
      objectValue callerLocals callerTemps initialMemory finalMemory where
  traces :=
    decRefColdTraces model execution.inner.common.getRcCallee.traces
      execution.inner.getRcCallee.traces execution.trace
  execute := fun caller continuation =>
    execution.steps caller callerLocals callerTemps continuation

end CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount
