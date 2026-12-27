/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.DecRefClight1

/-!
# Clight1 executions of the exclusivity helpers

The data runtime header carries `DataRuntimeHeaderClight.exclusiveGetRcFunction`,
`DataRuntimeHeaderClight.isStFunction` and `DataRuntimeHeaderClight.isExclusiveFunction`, the
`clightgen` bodies of `lean_internal_get_rc`, `lean_is_st` and `lean_is_exclusive` with the
parameter `o` restored by `withoutLiftedLocals`: `o` lives in memory and every read of it is a
`LocalRead`, while the call results stay temporaries.

This module proves:
* the body equations `isStFunction_body` (`_t'1 = lean_internal_get_rc(o); return _t'1 > 0;`)
  and `isExclusiveFunction_body` (`_t'2 = lean_is_st(o); if (_t'2) { _t'1 =
  lean_internal_get_rc(o); return _t'1 == 1; } else return 0;`), when no call temporary is
  `o`;
* `IsStExecution.callee`, one complete call of `lean_is_st`, from a `CallReturnExecution`;
* the two paths of `lean_is_exclusive`, each as one complete call from the given helper calls:
  `IsExclusivePositiveExecution.callee` (`lean_is_st` answers true, then the count read and the
  test `count == 1`) and `IsExclusiveNonpositiveExecution.callee` (`lean_is_st` answers false,
  and the body returns `0`).
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.IsShared

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.InternalExecution

/-- The Clight1 read of the parameter `o`. -/
def objectArgument (ids : IsSharedHeaderClight.Identifiers) : Clight.Expr :=
  .variable ids.objectParameter ids.objectPointerType

/-- The Clight1 count read `result = lean_internal_get_rc(o)`. -/
def getRcCall (ids : IsSharedHeaderClight.Identifiers) (result : Clight.Ident) :
    Clight.Statement :=
  .call (some result) (ids.getRcFunctionExpression ids.getRc) [objectArgument ids]

/-- The Clight1 call `_t'2 = lean_is_st(o)`. -/
def isStCall (ids : IsSharedHeaderClight.Identifiers) : Clight.Statement :=
  .call (some ids.secondCallTemporary) (IsSharedHeaderClight.isStFunctionExpression ids)
    [objectArgument ids]

/-- The Clight1 single-threaded branch of `lean_is_exclusive`. -/
def isExclusiveThen (ids : IsSharedHeaderClight.Identifiers) : Clight.Statement :=
  .sequence (getRcCall ids ids.callTemporary)
    (.return (some (IsSharedHeaderClight.isExclusiveExpression ids)))

/-- The Clight1 body of `lean_is_st`, when the call temporary is not the parameter `o`. -/
theorem isStFunction_body (ids : IsSharedHeaderClight.Identifiers)
    (callDistinct : ids.callTemporary ≠ ids.objectParameter) :
    (DataRuntimeHeaderClight.isStFunction ids).body =
      .sequence (getRcCall ids ids.callTemporary)
        (.return (some (IsSharedHeaderClight.isStExpression ids))) := by
  simp [DataRuntimeHeaderClight.isStFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    IsSharedHeaderClight.isStFunction,
    IsSharedHeaderClight.getRcCall,
    ObjectHeaderIdentifiers.objectArgument,
    IsSharedHeaderClight.isStExpression,
    IsSharedHeaderClight.countTemporary,
    ObjectHeaderIdentifiers.getRcFunctionExpression,
    getRcCall, objectArgument, Ne.symm callDistinct, ScalarClight.zero]

/-- The Clight1 body of `lean_is_exclusive`, when neither call temporary is the parameter `o`. -/
theorem isExclusiveFunction_body (ids : IsSharedHeaderClight.Identifiers)
    (secondDistinct : ids.secondCallTemporary ≠ ids.objectParameter)
    (callDistinct : ids.callTemporary ≠ ids.objectParameter) :
    (DataRuntimeHeaderClight.isExclusiveFunction ids).body =
      .sequence (isStCall ids)
        (.ifThenElse (IsSharedHeaderClight.isExclusiveCondition ids) (isExclusiveThen ids)
          (.return (some ScalarClight.zero))) := by
  simp [DataRuntimeHeaderClight.isExclusiveFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    IsSharedHeaderClight.isExclusiveFunction,
    IsSharedHeaderClight.isExclusiveThen,
    IsSharedHeaderClight.isExclusiveCondition,
    IsSharedHeaderClight.isExclusiveExpression,
    IsSharedHeaderClight.isStCall,
    IsSharedHeaderClight.getRcCall,
    ObjectHeaderIdentifiers.objectArgument,
    IsSharedHeaderClight.countTemporary,
    ObjectHeaderIdentifiers.getRcFunctionExpression,
    IsSharedHeaderClight.isStFunctionExpression,
    isStCall, isExclusiveThen, getRcCall, objectArgument,
    Ne.symm secondDistinct, Ne.symm callDistinct, ScalarClight.zero, ScalarClight.one]

/-- The Clight1 `lean_internal_get_rc` of the exclusivity helpers has the function type
`int (lean_object *)`. -/
theorem exclusiveGetRcFunction_type (ids : IsSharedHeaderClight.Identifiers) :
    ClightSemantics.functionType (DataRuntimeHeaderClight.exclusiveGetRcFunction ids) =
      ids.unaryFunctionType ScalarClight.signedIntType :=
  rfl

/-- The Clight1 `lean_is_st` has the function type `bool (lean_object *)`
(`IsSharedHeaderClight.helperFunctionType`). -/
theorem isStFunction_type (ids : IsSharedHeaderClight.Identifiers) :
    ClightSemantics.functionType (DataRuntimeHeaderClight.isStFunction ids) =
      IsSharedHeaderClight.helperFunctionType ids :=
  rfl

/--
One Clight1 call of `lean_is_st`: the call of `lean_internal_get_rc` into the first call
temporary and the return of `count > 0`.
-/
abbrev IsStExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : IsSharedHeaderClight.Identifiers)
    (objectValue countValue resultValue : model.Value)
    (initialMemory bodyMemory countMemory finalMemory : model.Memory) : Type :=
  CallReturnExecution model functionEntry (DataRuntimeHeaderClight.isStFunction ids)
    (DataRuntimeHeaderClight.exclusiveGetRcFunction ids) [objectValue] [objectValue]
    countValue resultValue ids.callTemporary
    (ids.getRcFunctionExpression ids.getRc) [objectArgument ids]
    [ids.objectPointerType] ScalarClight.signedIntType
    (IsSharedHeaderClight.isStExpression ids) initialMemory bodyMemory countMemory finalMemory

/-- One complete call `result = lean_is_st(o)` of the Clight1 body. -/
def IsStExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : IsSharedHeaderClight.Identifiers}
    {objectValue countValue resultValue : model.Value}
    {initialMemory bodyMemory countMemory finalMemory : model.Memory}
    (execution :
      IsStExecution model functionEntry ids objectValue countValue resultValue initialMemory
        bodyMemory countMemory finalMemory)
    (callDistinct : ids.callTemporary ≠ ids.objectParameter)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.isStFunction ids) objectValue resultValue result callerLocals
      callerTemps initialMemory finalMemory :=
  CallReturnExecution.callee execution (isStFunction_body ids callDistinct) result callerLocals
    callerTemps

/--
The common Clight1 `lean_is_exclusive` prefix: enter the function, call `lean_is_st` into the
second call temporary, and evaluate its answer as the condition.
-/
structure IsExclusivePrefixExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : IsSharedHeaderClight.Identifiers)
    (objectValue isStValue : model.Value)
    (decision : Bool)
    (initialMemory entryMemory isStMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (DataRuntimeHeaderClight.isExclusiveFunction ids)
      [objectValue] initialMemory locals temps entryMemory
  parameter :
    LocalRead model locals entryMemory ids.objectParameter
      ids.objectPointerType objectValue
  secondCallTemporary_ne_objectParameter :
    ids.secondCallTemporary ≠ ids.objectParameter
  callTemporary_ne_objectParameter :
    ids.callTemporary ≠ ids.objectParameter
  argumentCast :
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType entryMemory =
      some objectValue
  classifyIsSt :
    model.classifyFunction (IsSharedHeaderClight.isStFunctionExpression ids).typeOf =
      some
        ([ids.objectPointerType], ScalarClight.boolType,
          Clight.defaultCallingConvention)
  isStResolution :
    InternalFunctionExecution.Resolution model locals entryMemory
      ids.isSt (IsSharedHeaderClight.helperFunctionType ids)
      (DataRuntimeHeaderClight.isStFunction ids)
  isStCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.isStFunction ids) objectValue isStValue
      ids.secondCallTemporary locals temps entryMemory isStMemory
  condition :
    model.boolValue isStValue ScalarClight.boolType isStMemory = some decision

namespace IsExclusivePrefixExecution

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : IsSharedHeaderClight.Identifiers}
    {objectValue isStValue : model.Value}
    {decision : Bool}
    {initialMemory entryMemory isStMemory : model.Memory}

/-- Once the answer `isStValue` of `lean_is_st` is stored in `secondCallTemporary`, the branch
condition of `lean_is_exclusive`, a read of that temporary, evaluates to `isStValue`. -/
theorem conditionEvaluation
    (execution :
      IsExclusivePrefixExecution model functionEntry ids objectValue isStValue decision
        initialMemory entryMemory isStMemory) :
    ClightSemantics.EvalExpr model execution.locals
      (execution.temps.set ids.secondCallTemporary isStValue) isStMemory
      (IsSharedHeaderClight.isExclusiveCondition ids) isStValue :=
  .temp (by simp [ClightSemantics.TempEnvironment.set])

/-- Execute the call of `lean_is_st` into `secondCallTemporary`. -/
theorem callSteps
    (execution :
      IsExclusivePrefixExecution model functionEntry ids objectValue isStValue decision
        initialMemory entryMemory isStMemory)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing (DataRuntimeHeaderClight.isExclusiveFunction ids)
        (isStCall ids) continuation execution.locals execution.temps entryMemory)
      (model.emptyTrace :: execution.isStCallee.traces)
      (.executing (DataRuntimeHeaderClight.isExclusiveFunction ids) .skip
        continuation execution.locals
        (execution.temps.set ids.secondCallTemporary isStValue) isStMemory) := by
  clight_steps [execution.classifyIsSt,
    execution.isStResolution.evaluation execution.temps,
    execution.parameter.singletonArgument (temps := execution.temps) execution.argumentCast,
    execution.isStResolution.findFunction, isStFunction_type ids,
    execution.isStCallee.execute
      (DataRuntimeHeaderClight.isExclusiveFunction ids) continuation]

end IsExclusivePrefixExecution

/-- The Clight1 path of `lean_is_exclusive` on which `lean_is_st` answers true. -/
structure IsExclusivePositiveExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : IsSharedHeaderClight.Identifiers)
    (objectValue isStValue countValue comparisonValue resultValue : model.Value)
    (initialMemory entryMemory isStMemory countMemory finalMemory : model.Memory) :
    Type where
  common :
    IsExclusivePrefixExecution model functionEntry ids objectValue isStValue true
      initialMemory entryMemory isStMemory
  parameter :
    LocalRead model common.locals isStMemory ids.objectParameter
      ids.objectPointerType objectValue
  argumentCast :
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType isStMemory =
      some objectValue
  classifyGetRc :
    model.classifyFunction (ids.getRcFunctionExpression ids.getRc).typeOf =
      some
        ([ids.objectPointerType], ScalarClight.signedIntType,
          Clight.defaultCallingConvention)
  getRcResolution :
    InternalFunctionExecution.Resolution model common.locals isStMemory
      ids.getRc (ids.unaryFunctionType ScalarClight.signedIntType)
      (DataRuntimeHeaderClight.exclusiveGetRcFunction ids)
  getRcCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.exclusiveGetRcFunction ids) objectValue countValue
      ids.callTemporary common.locals
      (common.temps.set ids.secondCallTemporary isStValue) isStMemory countMemory
  returnEvaluation :
    ClightSemantics.EvalExpr model common.locals
      ((common.temps.set ids.secondCallTemporary isStValue).set ids.callTemporary countValue)
      countMemory (IsSharedHeaderClight.isExclusiveExpression ids) comparisonValue
  returnCast :
    model.cast comparisonValue ScalarClight.signedIntType ScalarClight.boolType
        countMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals common.locals) countMemory finalMemory

/-- The traces of one Clight1 call of `lean_is_exclusive` on which `lean_is_st` answers true. -/
def isExclusivePositiveTraces
    (model : ClightSemantics.Model)
    (isStTraces getRcTraces : List model.Trace) : List model.Trace :=
  model.emptyTrace :: model.emptyTrace ::
    ((model.emptyTrace :: isStTraces) ++
      model.emptyTrace :: model.emptyTrace :: model.emptyTrace ::
        ((model.emptyTrace :: getRcTraces) ++
          [model.emptyTrace, model.emptyTrace, model.emptyTrace]))

/-- From the call of the Clight1 `lean_is_exclusive` on `objectValue` at `initialMemory`, the facts
of an `IsExclusivePositiveExecution` give the steps, with traces `isExclusivePositiveTraces`, back
to the caller with `resultValue` in its temporary `result` at `finalMemory`. -/
theorem IsExclusivePositiveExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : IsSharedHeaderClight.Identifiers}
    {objectValue isStValue countValue comparisonValue resultValue : model.Value}
    {initialMemory entryMemory isStMemory countMemory finalMemory : model.Memory}
    (execution :
      IsExclusivePositiveExecution model functionEntry ids objectValue isStValue countValue
        comparisonValue resultValue initialMemory entryMemory isStMemory countMemory
        finalMemory)
    (caller : Clight.Function) (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.isExclusiveFunction ids))
        [objectValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      (isExclusivePositiveTraces model execution.common.isStCallee.traces
        execution.getRcCallee.traces)
      (.executing caller .skip continuation callerLocals (callerTemps.set result resultValue)
        finalMemory) := by
  clight_steps [execution.common.entry,
    isExclusiveFunction_body ids
      execution.common.secondCallTemporary_ne_objectParameter
      execution.common.callTemporary_ne_objectParameter,
    execution.common.callSteps,
    execution.common.conditionEvaluation, execution.common.condition,
    execution.classifyGetRc,
    execution.getRcResolution.evaluation
      (execution.common.temps.set ids.secondCallTemporary isStValue),
    execution.parameter.singletonArgument
      (temps := execution.common.temps.set ids.secondCallTemporary isStValue)
      execution.argumentCast,
    execution.getRcResolution.findFunction, exclusiveGetRcFunction_type ids,
    execution.getRcCallee.execute, execution.returnEvaluation, execution.returnCast,
    execution.freeLocals]

/-- One complete Clight1 call `result = lean_is_exclusive(o)` on which `lean_is_st` answers
true. -/
def IsExclusivePositiveExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : IsSharedHeaderClight.Identifiers}
    {objectValue isStValue countValue comparisonValue resultValue : model.Value}
    {initialMemory entryMemory isStMemory countMemory finalMemory : model.Memory}
    (execution :
      IsExclusivePositiveExecution model functionEntry ids objectValue isStValue countValue
        comparisonValue resultValue initialMemory entryMemory isStMemory countMemory
        finalMemory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.isExclusiveFunction ids) objectValue resultValue result
      callerLocals callerTemps initialMemory finalMemory where
  traces :=
    isExclusivePositiveTraces model execution.common.isStCallee.traces
      execution.getRcCallee.traces
  execute := fun caller continuation =>
    execution.steps caller result callerLocals callerTemps continuation

/-- The Clight1 path of `lean_is_exclusive` on which `lean_is_st` answers false. -/
structure IsExclusiveNonpositiveExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : IsSharedHeaderClight.Identifiers)
    (objectValue isStValue resultValue : model.Value)
    (initialMemory entryMemory isStMemory finalMemory : model.Memory) : Type where
  common :
    IsExclusivePrefixExecution model functionEntry ids objectValue isStValue false
      initialMemory entryMemory isStMemory
  returnCast :
    model.cast (model.intValue (UInt32.ofNat 0)) ScalarClight.signedIntType
        ScalarClight.boolType isStMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals common.locals) isStMemory finalMemory

/-- The traces of one Clight1 call of `lean_is_exclusive` on which `lean_is_st` answers
false. -/
def isExclusiveNonpositiveTraces
    (model : ClightSemantics.Model) (isStTraces : List model.Trace) : List model.Trace :=
  model.emptyTrace :: model.emptyTrace ::
    ((model.emptyTrace :: isStTraces) ++
      [model.emptyTrace, model.emptyTrace, model.emptyTrace, model.emptyTrace])

/-- From the call of the Clight1 `lean_is_exclusive` on `objectValue` at `initialMemory`, the facts
of an `IsExclusiveNonpositiveExecution` give the steps, with traces `isExclusiveNonpositiveTraces`,
back to the caller with `resultValue` (the cast of `0`) in its temporary `result` at
`finalMemory`. -/
theorem IsExclusiveNonpositiveExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : IsSharedHeaderClight.Identifiers}
    {objectValue isStValue resultValue : model.Value}
    {initialMemory entryMemory isStMemory finalMemory : model.Memory}
    (execution :
      IsExclusiveNonpositiveExecution model functionEntry ids objectValue isStValue
        resultValue initialMemory entryMemory isStMemory finalMemory)
    (caller : Clight.Function) (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.isExclusiveFunction ids))
        [objectValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      (isExclusiveNonpositiveTraces model execution.common.isStCallee.traces)
      (.executing caller .skip continuation callerLocals (callerTemps.set result resultValue)
        finalMemory) := by
  clight_steps [execution.common.entry,
    isExclusiveFunction_body ids
      execution.common.secondCallTemporary_ne_objectParameter
      execution.common.callTemporary_ne_objectParameter,
    execution.common.callSteps,
    execution.common.conditionEvaluation, execution.common.condition,
    execution.returnCast, execution.freeLocals]

/-- One complete Clight1 call `result = lean_is_exclusive(o)` on which `lean_is_st` answers
false. -/
def IsExclusiveNonpositiveExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : IsSharedHeaderClight.Identifiers}
    {objectValue isStValue resultValue : model.Value}
    {initialMemory entryMemory isStMemory finalMemory : model.Memory}
    (execution :
      IsExclusiveNonpositiveExecution model functionEntry ids objectValue isStValue
        resultValue initialMemory entryMemory isStMemory finalMemory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.isExclusiveFunction ids) objectValue resultValue result
      callerLocals callerTemps initialMemory finalMemory where
  traces := isExclusiveNonpositiveTraces model execution.common.isStCallee.traces
  execute := fun caller continuation =>
    execution.steps caller result callerLocals callerTemps continuation

end CertiLean.EmitC.GeneratedMain.Clight1Execution.IsShared
