/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Call.Box

/-!
# Executions of the inline natural helpers

The source-stage Clight behavior of `lean_usize_to_nat` (tagged branch) and
`lean_unsigned_to_nat`, where parameters live in memory.
-/

@[expose] public section

/-!
## Source-stage execution of inline natural-literal helpers

This module proves the exact Clight1 behavior of `lean_usize_to_nat` and
`lean_unsigned_to_nat`. Source parameters are memory-bound variables, and
every internal entry, nested call, external call, and local cleanup therefore
retains its own memory state.
-/

namespace CertiLean.EmitC.Clight1.LiteralExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open LiteralInlineClight

/-- Value denoted by the target-dependent `SIZE_MAX` expression. -/
def sizeMaximumValue
    (context : ToClight.Context)
    (model : ClightSemantics.Model) : model.Value :=
  if context.target.pointerBits = 32 then
    model.intValue (UInt32.ofNat 4294967295)
  else
    model.longValue (UInt64.ofNat 18446744073709551615)

/-- The `SIZE_MAX` expression `sizeMaximumExpression context` evaluates to `sizeMaximumValue context model` in every
environment and memory. -/
theorem evaluateSizeMaximum
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ClightSemantics.EvalExpr model locals temps memory
      (sizeMaximumExpression context)
      (sizeMaximumValue context model) := by
  by_cases width : context.target.pointerBits = 32
  · simp only [sizeMaximumExpression, sizeMaximumValue, width, ↓reduceIte]
    exact .constInt
  · simp only [sizeMaximumExpression, sizeMaximumValue, width]
    exact .constLong

/-- The `SIZE_MAX` expression has type `size_t` (`sizeType context`). -/
@[simp]
theorem sizeMaximumExpression_type
    (context : ToClight.Context) :
    (sizeMaximumExpression context).typeOf = sizeType context := by
  by_cases width : context.target.pointerBits = 32
  · simp [sizeMaximumExpression, width, Clight.Expr.typeOf]
  · simp [sizeMaximumExpression, width, Clight.Expr.typeOf]

/-- The small-natural limit expression `smallNatLimitExpression context` has type `size_t` (`sizeType context`). -/
@[simp]
theorem smallNatLimitExpression_type
    (context : ToClight.Context) :
    (smallNatLimitExpression context).typeOf = sizeType context := by
  rfl

/-- Evaluation resources for the restored branch condition. -/
structure ConditionExecution
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentValue conditionValue : model.Value)
    (decision : Bool) : Type where
  limitValue : model.Value
  parameter :
    InternalExecution.LocalRead model locals memory
      ids.parameter (sizeType context) argumentValue
  shift :
    model.binary .shiftRight (sizeMaximumValue context model)
        (sizeType context)
        (model.intValue (UInt32.ofNat 1)) signedIntType memory =
      some limitValue
  compare :
    model.binary .lessEqual argumentValue (sizeType context)
        limitValue (sizeType context) memory =
      some conditionValue
  boolValue :
    model.boolValue conditionValue signedIntType memory =
      some decision

/-- The restored branch condition `LiteralHeader.smallNatCondition context ids` evaluates to `conditionValue`. -/
theorem ConditionExecution.evaluation
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentValue conditionValue : model.Value}
    {decision : Bool}
    (execution :
      ConditionExecution context model ids locals temps memory
        argumentValue conditionValue decision) :
    ClightSemantics.EvalExpr model locals temps memory
      (LiteralHeader.smallNatCondition context ids) conditionValue := by
  have limitEvaluation :
      ClightSemantics.EvalExpr model locals temps memory
        (smallNatLimitExpression context) execution.limitValue := by
    apply ClightSemantics.EvalExpr.binary
    · exact evaluateSizeMaximum locals temps memory
    · exact .constInt
    · rw [sizeMaximumExpression_type context]
      simpa [InitializationHeaderClight.one, signedIntType,
        Clight.Expr.typeOf] using execution.shift
  apply ClightSemantics.EvalExpr.binary
  · exact execution.parameter.evaluation
  · exact limitEvaluation
  · rw [smallNatLimitExpression_type context]
    exact execution.compare

/-- Evaluate one restored `size_t` parameter as a call argument. -/
theorem evaluateSizeArgument
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentValue : model.Value}
    (parameter :
      InternalExecution.LocalRead model locals memory
        ids.parameter (sizeType context) argumentValue)
    (argumentCast :
      model.cast argumentValue (sizeType context)
          (sizeType context) memory =
        some argumentValue) :
    ClightSemantics.EvalExprList model locals temps memory
      [.variable ids.parameter (sizeType context)]
      [sizeType context] [argumentValue] :=
  parameter.singletonArgument argumentCast

/-- Traces of one direct call followed by a return. -/
def branchExecutionTraces
    (model : ClightSemantics.Model)
    (calleeTraces : List model.Trace) :
    List model.Trace :=
  model.emptyTrace ::
    (model.emptyTrace :: calleeTraces) ++
    model.emptyTrace :: [model.emptyTrace, model.emptyTrace]

/-- Traces of entering `lean_usize_to_nat` and selecting one branch. -/
def usizeExecutionTraces
    (model : ClightSemantics.Model)
    (calleeTraces : List model.Trace) :
    List model.Trace :=
  model.emptyTrace ::
    model.emptyTrace ::
      branchExecutionTraces model calleeTraces

/-- Resources for the tagged branch of `lean_usize_to_nat`. -/
structure USizeSmallExecution
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (initialization : InitializationHeaderClight.Identifiers)
    (ids : Identifiers)
    (argumentValue boxResultValue returnedValue : model.Value)
    (initialMemory boxMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entryMemory : model.Memory
  conditionValue : model.Value
  entry :
    functionEntry
      (LiteralHeader.usizeToNatFunction context initialization ids)
      [argumentValue] initialMemory locals temps entryMemory
  condition :
    ConditionExecution context model ids locals temps entryMemory
      argumentValue conditionValue true
  boxTarget :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      entryMemory initialization.box [sizeType context]
      (objectPointerType context)
      Clight.defaultCallingConvention
  boxFunction_eq :
    boxTarget.calledFunction =
      .internal (InitializationHeader.boxFunction context initialization)
  argumentCast :
    model.cast argumentValue (sizeType context)
        (sizeType context) entryMemory =
      some argumentValue
  boxBody :
    BoxExecution.BodyExecution context model functionEntry initialization
      argumentValue boxResultValue entryMemory boxMemory
  returnCast :
    model.cast boxResultValue (objectPointerType context)
        (objectPointerType context) boxMemory =
      some returnedValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      boxMemory finalMemory

/-- Execute the restored tagged branch, including the internal `lean_box`. -/
theorem USizeSmallExecution.steps
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {initialization : InitializationHeaderClight.Identifiers}
    {ids : Identifiers}
    {argumentValue boxResultValue returnedValue : model.Value}
    {initialMemory boxMemory finalMemory : model.Memory}
    (execution :
      USizeSmallExecution context model functionEntry initialization ids
        argumentValue boxResultValue returnedValue initialMemory
        boxMemory finalMemory)
    (parameter_ne_first :
      ids.parameter ≠ ids.firstCallTemporary)
    (parameter_ne_second :
      ids.parameter ≠ ids.secondCallTemporary)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling
        (.internal
          (LiteralHeader.usizeToNatFunction
            context initialization ids))
        [argumentValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      (usizeExecutionTraces model
        [model.emptyTrace, model.emptyTrace, model.emptyTrace])
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result returnedValue) finalMemory) := by
  have findBox :
      model.findFunction execution.boxTarget.functionValue =
        some
          (.internal
            (InitializationHeader.boxFunction
              context initialization)) := by
    rw [execution.boxTarget.findFunction, execution.boxFunction_eq]
  have boxFunctionType :
      ClightSemantics.fundefType
          (.internal
            (InitializationHeader.boxFunction
              context initialization)) =
        .function [sizeType context] (objectPointerType context)
          Clight.defaultCallingConvention := by
    rw [← execution.boxFunction_eq]
    exact execution.boxTarget.functionType
  clight_steps [execution.entry,
    LiteralHeader.usizeToNatFunction_body context initialization ids
      parameter_ne_first parameter_ne_second,
    execution.condition.evaluation, execution.condition.boolValue,
    execution.boxTarget.classify, execution.boxTarget.evaluateFunction,
    evaluateSizeArgument execution.condition.parameter
      execution.argumentCast,
    findBox, boxFunctionType, execution.boxBody.steps,
    execution.returnCast, execution.freeLocals]

/-- One complete `lean_usize_to_nat` execution, independent of its branch. -/
structure USizeCalleeExecution
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (initialization : InitializationHeaderClight.Identifiers)
    (ids : Identifiers)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (argumentValue resultValue : model.Value)
    (result : Clight.Ident) : Type where
  traces : List model.Trace
  steps :
    ∀ continuation : ClightSemantics.Continuation model,
      ClightSemantics.Steps model functionEntry
        (.calling
          (.internal
            (LiteralHeader.usizeToNatFunction
              context initialization ids))
          [argumentValue]
          (.call (some result) caller callerLocals callerTemps
            continuation)
          initialMemory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set result resultValue) finalMemory)

/-- The complete `lean_usize_to_nat` execution from an execution of its tagged branch, when the parameter differs from
both call temporaries. -/
def USizeCalleeExecution.ofSmall
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {initialization : InitializationHeaderClight.Identifiers}
    {ids : Identifiers}
    {argumentValue boxResultValue returnedValue : model.Value}
    {initialMemory boxMemory finalMemory : model.Memory}
    (execution :
      USizeSmallExecution context model functionEntry initialization ids
        argumentValue boxResultValue returnedValue initialMemory
        boxMemory finalMemory)
    (parameter_ne_first :
      ids.parameter ≠ ids.firstCallTemporary)
    (parameter_ne_second :
      ids.parameter ≠ ids.secondCallTemporary)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (result : Clight.Ident) :
    USizeCalleeExecution context model functionEntry initialization ids
      caller callerLocals callerTemps initialMemory finalMemory
      argumentValue returnedValue result where
  traces :=
    usizeExecutionTraces model
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  steps := fun continuation =>
    execution.steps parameter_ne_first parameter_ne_second
      caller result callerLocals callerTemps continuation

/--
Source-stage resources for `lean_unsigned_to_nat`.

The outer `uint32_t` parameter is memory-bound, while the nested
`lean_usize_to_nat` call receives the value after the exact argument cast.
-/
structure UnsignedExecution
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (initialization : InitializationHeaderClight.Identifiers)
    (ids : Identifiers)
    (argumentValue convertedArgument calleeResult returnedValue :
      model.Value)
    (initialMemory calleeMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entryMemory : model.Memory
  entry :
    functionEntry
      (LiteralHeader.unsignedToNatFunction context ids)
      [argumentValue] initialMemory locals temps entryMemory
  parameter :
    InternalExecution.LocalRead model locals entryMemory
      ids.parameter uint32Type argumentValue
  argumentCast :
    model.cast argumentValue uint32Type
        (sizeType context) entryMemory =
      some convertedArgument
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      entryMemory ids.usizeToNat [sizeType context]
      (objectPointerType context)
      Clight.defaultCallingConvention
  targetFunction_eq :
    target.calledFunction =
      .internal
        (LiteralHeader.usizeToNatFunction
          context initialization ids)
  callee :
    USizeCalleeExecution context model functionEntry initialization ids
      (LiteralHeader.unsignedToNatFunction context ids)
      locals temps entryMemory calleeMemory convertedArgument calleeResult
      ids.firstCallTemporary
  returnCast :
    model.cast calleeResult (objectPointerType context)
        (objectPointerType context) calleeMemory =
      some returnedValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      calleeMemory finalMemory

/-- Package the restored unsigned wrapper into the generic call-return form. -/
def UnsignedExecution.toCallReturn
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {initialization : InitializationHeaderClight.Identifiers}
    {ids : Identifiers}
    {argumentValue convertedArgument calleeResult returnedValue :
      model.Value}
    {initialMemory calleeMemory finalMemory : model.Memory}
    (execution :
      UnsignedExecution context model functionEntry initialization ids
        argumentValue convertedArgument calleeResult returnedValue
        initialMemory calleeMemory finalMemory) :
    InternalExecution.CallReturnExecution model functionEntry
      (LiteralHeader.unsignedToNatFunction context ids)
      (LiteralHeader.usizeToNatFunction context initialization ids)
      [argumentValue] [convertedArgument] calleeResult returnedValue
      ids.firstCallTemporary
      (usizeToNatFunctionExpression context ids)
      [.variable ids.parameter uint32Type]
      [sizeType context]
      (objectPointerType context)
      (.tempVariable ids.firstCallTemporary
        (objectPointerType context))
      initialMemory execution.entryMemory calleeMemory finalMemory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  classify := execution.target.classify
  functionValue := execution.target.functionValue
  evaluateFunction := execution.target.evaluateFunction
  evaluateArguments :=
    .cons execution.parameter.evaluation execution.argumentCast .nil
  findFunction := by
    rw [execution.target.findFunction, execution.targetFunction_eq]
  functionType := by
    simpa [InitializationHeaderClight.boxFunctionType, sizeType] using
      LiteralHeader.usizeToNatFunction_type
        context initialization ids
  calleeTraces := execution.callee.traces
  executeCallee := execution.callee.steps
  returnExpressionValue := calleeResult
  returnEvaluation :=
    .temp (by simp [ClightSemantics.TempEnvironment.set])
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

/-- Execute the exact restored `lean_unsigned_to_nat` wrapper. -/
theorem UnsignedExecution.steps
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {initialization : InitializationHeaderClight.Identifiers}
    {ids : Identifiers}
    {argumentValue convertedArgument calleeResult returnedValue :
      model.Value}
    {initialMemory calleeMemory finalMemory : model.Memory}
    (execution :
      UnsignedExecution context model functionEntry initialization ids
        argumentValue convertedArgument calleeResult returnedValue
        initialMemory calleeMemory finalMemory)
    (parameter_ne_first :
      ids.parameter ≠ ids.firstCallTemporary)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling
        (.internal
          (LiteralHeader.unsignedToNatFunction context ids))
        [argumentValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      execution.toCallReturn.traces
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result returnedValue) finalMemory) :=
  execution.toCallReturn.steps
    (LiteralHeader.unsignedToNatFunction_body
      context ids parameter_ne_first)
    caller result callerLocals callerTemps continuation

end CertiLean.EmitC.Clight1.LiteralExecution
