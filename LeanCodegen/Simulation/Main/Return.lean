/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.ReturnLowering

/-!
# Return paths of generated `main`

Execution resources for the three branches of the final result conditional of generated
`main`. Each family threads memories through its statements and ends in CompCert's
value-return state after the locals are freed. `ReturnResultExitCodeExecutionResources`
covers the success branch in which the Lean entry point returns a process exit code: the
condition, the declaration of `ret` from the nested runtime calls that read and unbox
the result, the decrement of `res`, and the return.
`ReturnResultNoExitExecutionResources` covers success without an exit code, where `ret`
is set to zero.

For the error branch, `ReturnResultErrorLoweringData` records the exact
checked-Clight shape and names its error-printing, decrement and return statements.
`ReturnResultErrorExecutionResources` executes that branch. Each resource family
provides per-statement and combined traces, a `branchExecution` theorem and a `steps`
theorem for the whole branch.
-/

namespace LeanCodegen.EmitC.GeneratedMainSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Semantic resources for the exact generated success branch when the Lean entry
point returns a process exit code. The two nested runtime calls and the store
into `ret` follow the exact left-associated `makeseq` emitted by the lowering.
-/
structure ReturnResultExitCodeExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate)
    (conditionEq : ReturnResultConditionLoweringData data)
    (exitEq : ReturnResultExitCodeLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  conditionMemory : model.Memory
  getValueMemory : model.Memory
  unboxCallMemory : model.Memory
  assignmentMemory : model.Memory
  decrementMemory : model.Memory
  finalMemory : model.Memory
  returnExpressionValue : model.Value
  returnedValue : model.Value
  condition :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.ifThenElse
          (.tempVariable conditionEq.resultTemporary
            ScalarClight.boolType)
          (.sequence exitEq.declarationStatement
            (.sequence exitEq.decrementStatement
              exitEq.returnStatement))
          data.returnResult.elseStatement)
        continuation)
      locals initialTemps initialMemory conditionMemory
      conditionEq.resultTemporary
      (resultIsOkFunction context conditionEq.functionIdentifier)
      [GeneratedMain.resultExpression context
        conditionEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      ScalarClight.boolType Clight.defaultCallingConvention
  conditionTrue :
    model.boolValue condition.resultValue ScalarClight.boolType
        conditionMemory =
      some true
  declaration :
    ResolvedSequentialCallAssignmentResources model functionEntry caller
      (.sequence
        (.sequence exitEq.decrementStatement
          exitEq.returnStatement)
        continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      conditionMemory getValueMemory unboxCallMemory assignmentMemory
      exitEq.getValueTemporary
      (ioResultGetValueFunction context
        exitEq.getValueFunctionIdentifier)
      [GeneratedMain.resultExpression context
        exitEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention
      exitEq.unboxTemporary
      (unboxUInt32Function context
        exitEq.unboxFunctionIdentifier)
      [.tempVariable exitEq.getValueTemporary
        (GeneratedMain.objectPointerType context)]
      [GeneratedMain.objectPointerType context]
      uint32Type Clight.defaultCallingConvention
      (.variable exitEq.returnIdentifier
        EntryAdapter.signedIntType)
  decrement :
    ResolvedVoidCallResources model functionEntry caller
      (.sequence exitEq.returnStatement continuation)
      locals
      (((initialTemps.set conditionEq.resultTemporary
          condition.resultValue).set
        exitEq.getValueTemporary
          declaration.first.resultValue).set
        exitEq.unboxTemporary
          declaration.second.resultValue)
      assignmentMemory decrementMemory
      (voidObjectArgumentFunction context
        exitEq.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        exitEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention
  returnEvaluation :
    ClightSemantics.EvalExpr model locals
      (((initialTemps.set conditionEq.resultTemporary
          condition.resultValue).set
        exitEq.getValueTemporary
          declaration.first.resultValue).set
        exitEq.unboxTemporary
          declaration.second.resultValue)
      decrementMemory
      (.variable exitEq.returnIdentifier
        EntryAdapter.signedIntType)
      returnExpressionValue
  returnCast :
    model.cast returnExpressionValue
        EntryAdapter.signedIntType caller.returnType decrementMemory =
      some returnedValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      decrementMemory finalMemory

/-- The traces of the `lean_io_result_is_ok(res)` condition call on the exit-code path: three empty traces followed by
the callee traces. -/
def ReturnResultExitCodeExecutionResources.conditionTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {exitEq : ReturnResultExitCodeLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultExitCodeExecutionResources data conditionEq exitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.condition.calleeTraces

/-- The traces of the declaration of `ret` from `lean_unbox_uint32(lean_io_result_get_value(res))`. -/
def ReturnResultExitCodeExecutionResources.declarationTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {exitEq : ReturnResultExitCodeLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultExitCodeExecutionResources data conditionEq exitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  resources.declaration.traces

/-- The traces of the `lean_dec_ref(res)` call on the exit-code path: three empty traces followed by the callee
traces. -/
def ReturnResultExitCodeExecutionResources.decrementTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {exitEq : ReturnResultExitCodeLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultExitCodeExecutionResources data conditionEq exitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.decrement.calleeTraces

/-- The traces of the exit-code branch: the declaration and decrement traces with the empty traces of the sequencing
steps, then three empty traces for the return. -/
def ReturnResultExitCodeExecutionResources.branchTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {exitEq : ReturnResultExitCodeLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultExitCodeExecutionResources data conditionEq exitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.declarationTraces ++
    model.emptyTrace ::
      (model.emptyTrace :: resources.decrementTraces ++
        model.emptyTrace :: [model.emptyTrace, model.emptyTrace, model.emptyTrace])

/-- The traces of the final result conditional on the exit-code path: an empty trace, the condition traces, two empty
traces, then the branch traces. -/
def ReturnResultExitCodeExecutionResources.traces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {exitEq : ReturnResultExitCodeLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultExitCodeExecutionResources data conditionEq exitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.conditionTraces ++
    model.emptyTrace :: model.emptyTrace :: resources.branchTraces

section ExitCode

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
  {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
  {executable :
    Program.ExecutableCertificate moduleName declarationNames output resolved runtime context
      header main}
  {occurrence : EntryAdapter.MainOccurrence executable}
  {certificate : GeneratedMain.Certificate occurrence}
  {data : InitializationPrefixLoweringData certificate}
  {conditionEq : ReturnResultConditionLoweringData data}
  {exitEq : ReturnResultExitCodeLoweringData data}
  {model : ClightSemantics.Model} {functionEntry : ClightSemantics.FunctionEntry model}
  {caller : Clight.Function} {continuation : ClightSemantics.Continuation model}
  {locals : ClightSemantics.LocalEnvironment model}
  {initialTemps : ClightSemantics.TempEnvironment model} {initialMemory : model.Memory}

/-- The exit-code branch statements, started with the condition result in its temporary and the condition memory, step
through `branchTraces` to the state returning `returnedValue` with `finalMemory`. -/
theorem ReturnResultExitCodeExecutionResources.branchExecution
    (resources :
      ReturnResultExitCodeExecutionResources data conditionEq exitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence exitEq.declarationStatement
          (.sequence exitEq.decrementStatement
            exitEq.returnStatement))
        continuation locals
        (initialTemps.set conditionEq.resultTemporary
          resources.condition.resultValue)
        resources.conditionMemory)
      resources.branchTraces
      (.returning resources.returnedValue
        continuation.callContinuation resources.finalMemory) := by
  clight_steps [resources.declaration.steps, resources.decrement.steps,
    resources.returnEvaluation, resources.returnCast, resources.freeLocals]

/-- On the exit-code path, `data.returnResultStatement` steps through `resources.traces` to the state returning
`returnedValue` to the caller continuation with `finalMemory`. -/
theorem ReturnResultExitCodeExecutionResources.steps
    (resources :
      ReturnResultExitCodeExecutionResources data conditionEq exitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.returnResultStatement
        continuation locals initialTemps initialMemory)
      resources.traces
      (.returning resources.returnedValue
        continuation.callContinuation resources.finalMemory) := by
  rw [data.returnResult.statement_eq,
    conditionEq.lowered_eq,
    exitEq.thenStatement_eq_named]
  clight_steps [resources.condition.steps, resources.conditionTrue,
    resources.branchExecution]

end ExitCode

/--
Semantic resources for the exact generated success branch when the Lean entry
point does not provide a process exit code.
-/
structure ReturnResultNoExitExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate)
    (conditionEq : ReturnResultConditionLoweringData data)
    (noExitEq : ReturnResultNoExitLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  conditionMemory : model.Memory
  assignmentMemory : model.Memory
  decrementMemory : model.Memory
  finalMemory : model.Memory
  returnBlock : model.Block
  zeroConverted : model.Value
  returnExpressionValue : model.Value
  returnedValue : model.Value
  condition :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.ifThenElse
          (.tempVariable conditionEq.resultTemporary
            ScalarClight.boolType)
          (.sequence noExitEq.assignmentStatement
            (.sequence noExitEq.decrementStatement
              noExitEq.returnStatement))
          data.returnResult.elseStatement)
        continuation)
      locals initialTemps initialMemory conditionMemory
      conditionEq.resultTemporary
      (resultIsOkFunction context conditionEq.functionIdentifier)
      [GeneratedMain.resultExpression context
        conditionEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      ScalarClight.boolType Clight.defaultCallingConvention
  conditionTrue :
    model.boolValue condition.resultValue ScalarClight.boolType
        conditionMemory =
      some true
  returnLookup :
    locals noExitEq.returnIdentifier =
      some (returnBlock, EntryAdapter.signedIntType)
  zeroCast :
    model.cast
        (model.intValue (UInt32.ofNat 0))
        integerZeroExpression.typeOf
        EntryAdapter.signedIntType conditionMemory =
      some zeroConverted
  assignZero :
    model.assign EntryAdapter.signedIntType conditionMemory
      returnBlock model.zeroOffset model.fullBitfield
      zeroConverted assignmentMemory
  decrement :
    ResolvedVoidCallResources model functionEntry caller
      (.sequence noExitEq.returnStatement continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      assignmentMemory decrementMemory
      (voidObjectArgumentFunction context
        noExitEq.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        noExitEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention
  returnEvaluation :
    ClightSemantics.EvalExpr model locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      decrementMemory
      (.variable noExitEq.returnIdentifier
        EntryAdapter.signedIntType)
      returnExpressionValue
  returnCast :
    model.cast returnExpressionValue
        EntryAdapter.signedIntType caller.returnType decrementMemory =
      some returnedValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      decrementMemory finalMemory

/-- The traces of the `lean_io_result_is_ok(res)` condition call on the no-exit path: three empty traces followed by the
callee traces. -/
def ReturnResultNoExitExecutionResources.conditionTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {noExitEq : ReturnResultNoExitLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultNoExitExecutionResources data conditionEq noExitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.condition.calleeTraces

/-- The traces of the `lean_dec_ref(res)` call on the no-exit path: three empty traces followed by the callee traces. -/
def ReturnResultNoExitExecutionResources.decrementTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {noExitEq : ReturnResultNoExitLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultNoExitExecutionResources data conditionEq noExitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.decrement.calleeTraces

/-- The traces of the no-exit branch: the empty traces of `ret = 0` and of the sequencing steps, the decrement traces,
then three empty traces for the return. -/
def ReturnResultNoExitExecutionResources.branchTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {noExitEq : ReturnResultNoExitLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultNoExitExecutionResources data conditionEq noExitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  model.emptyTrace :: [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    model.emptyTrace ::
      (model.emptyTrace :: resources.decrementTraces ++
        model.emptyTrace :: [model.emptyTrace, model.emptyTrace, model.emptyTrace])

/-- The traces of the final result conditional on the no-exit path: an empty trace, the condition traces, two empty
traces, then the branch traces. -/
def ReturnResultNoExitExecutionResources.traces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {noExitEq : ReturnResultNoExitLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultNoExitExecutionResources data conditionEq noExitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.conditionTraces ++
    model.emptyTrace :: model.emptyTrace :: resources.branchTraces

section NoExit

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
  {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
  {executable :
    Program.ExecutableCertificate moduleName declarationNames output resolved runtime context
      header main}
  {occurrence : EntryAdapter.MainOccurrence executable}
  {certificate : GeneratedMain.Certificate occurrence}
  {data : InitializationPrefixLoweringData certificate}
  {conditionEq : ReturnResultConditionLoweringData data}
  {noExitEq : ReturnResultNoExitLoweringData data}
  {model : ClightSemantics.Model} {functionEntry : ClightSemantics.FunctionEntry model}
  {caller : Clight.Function} {continuation : ClightSemantics.Continuation model}
  {locals : ClightSemantics.LocalEnvironment model}
  {initialTemps : ClightSemantics.TempEnvironment model} {initialMemory : model.Memory}

/-- The no-exit branch statements, started with the condition result in its temporary and the condition memory, step
through `branchTraces` to the state returning `returnedValue` with `finalMemory`. -/
theorem ReturnResultNoExitExecutionResources.branchExecution
    (resources :
      ReturnResultNoExitExecutionResources data conditionEq noExitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence noExitEq.assignmentStatement
          (.sequence noExitEq.decrementStatement
            noExitEq.returnStatement))
        continuation locals
        (initialTemps.set conditionEq.resultTemporary
          resources.condition.resultValue)
        resources.conditionMemory)
      resources.branchTraces
      (.returning resources.returnedValue
        continuation.callContinuation resources.finalMemory) := by
  clight_steps [ClightSemantics.EvalLValue.local resources.returnLookup,
    resources.zeroCast, resources.assignZero, resources.decrement.steps,
    resources.returnEvaluation, resources.returnCast, resources.freeLocals]

/-- On the no-exit path, `data.returnResultStatement` steps through `resources.traces` to the state returning
`returnedValue` to the caller continuation with `finalMemory`. -/
theorem ReturnResultNoExitExecutionResources.steps
    (resources :
      ReturnResultNoExitExecutionResources data conditionEq noExitEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.returnResultStatement
        continuation locals initialTemps initialMemory)
      resources.traces
      (.returning resources.returnedValue
        continuation.callContinuation resources.finalMemory) := by
  rw [data.returnResult.statement_eq,
    conditionEq.lowered_eq,
    noExitEq.thenStatement_eq_named]
  clight_steps [resources.condition.steps, resources.conditionTrue,
    resources.branchExecution]

end NoExit

/--
Checked-Clight shape of the generated final error branch.
-/
structure ReturnResultErrorLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) where
  resultIdentifier : Clight.Ident
  showErrorFunctionIdentifier : Clight.Ident
  decrementFunctionIdentifier : Clight.Ident
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  showErrorFunctionIdentifier_eq :
    context.identifier "lean_io_result_show_error" =
      some showErrorFunctionIdentifier
  decrementFunctionIdentifier_eq :
    context.identifier "lean_dec_ref" =
      some decrementFunctionIdentifier
  elseStatement_eq :
    data.returnResult.elseStatement =
      Clight.Statement.sourceSeq [
        .sequence .skip
          (.call none
            (voidObjectArgumentFunction context
              showErrorFunctionIdentifier)
            [GeneratedMain.resultExpression context
              resultIdentifier]),
        .sequence .skip
          (.call none
            (voidObjectArgumentFunction context
              decrementFunctionIdentifier)
            [GeneratedMain.resultExpression context
              resultIdentifier]),
        .sequence .skip
          (.return (some ScalarClight.one))
      ]

/-- Exact error-branch lowering data `ReturnResultErrorLoweringData` exists for `data`. -/
theorem
    InitializationPrefixLoweringData.returnResultError_nonempty
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    Nonempty (ReturnResultErrorLoweringData data) := by
  obtain ⟨afterReturnDeclaration, afterSuccessDecrement,
      afterSuccessReturn, afterShowError, afterErrorDecrement,
      afterErrorReturn, returnDeclarationStatement,
      successDecrementStatement, successReturnStatement,
      showErrorStatement, errorDecrementStatement,
      errorReturnStatement, returnDeclarationLowering,
      successDecrementLowering, successReturnLowering,
      thenStatement_eq, thenState_eq, showErrorLowering,
      errorDecrementLowering, errorReturnLowering,
      elseStatement_eq, finalState_eq⟩ :=
    data.returnResultBlocks
  have showError :
      ObjectVoidCallLowering context
        "lean_io_result_show_error"
        data.returnResult.thenState showErrorStatement
        afterShowError :=
    ObjectVoidCallLowering.ofLowering
      data.entryBindings_returnResultThenState showErrorLowering
  obtain ⟨resultIdentifier, showErrorFunctionIdentifier,
      resultIdentifier_eq, showErrorFunctionIdentifier_eq,
      afterShowError_eq, showErrorStatement_eq⟩ :=
    showError
  rw [data.resultIdentifier_eq] at resultIdentifier_eq
  injection resultIdentifier_eq with resultIdentifier_eq'
  subst resultIdentifier
  subst afterShowError
  have decrement :
      ObjectVoidCallLowering context "lean_dec_ref"
        data.returnResult.thenState errorDecrementStatement
        afterErrorDecrement :=
    ObjectVoidCallLowering.ofLowering
      data.entryBindings_returnResultThenState
      errorDecrementLowering
  obtain ⟨resultIdentifier, decrementFunctionIdentifier,
      resultIdentifier_eq, decrementFunctionIdentifier_eq,
      afterErrorDecrement_eq, errorDecrementStatement_eq⟩ :=
    decrement
  rw [data.resultIdentifier_eq] at resultIdentifier_eq
  injection resultIdentifier_eq with resultIdentifier_eq'
  subst resultIdentifier
  subst afterErrorDecrement
  have returnEq :
      IntegerOneReturnLowering context
        data.returnResult.thenState errorReturnStatement
        afterErrorReturn :=
    IntegerOneReturnLowering.ofLowering errorReturnLowering
  obtain ⟨afterErrorReturn_eq, errorReturnStatement_eq⟩ :=
    returnEq
  exact ⟨⟨data.resultIdentifier, showErrorFunctionIdentifier,
    decrementFunctionIdentifier, data.resultIdentifier_eq,
    showErrorFunctionIdentifier_eq,
    decrementFunctionIdentifier_eq, by
      rw [elseStatement_eq, showErrorStatement_eq,
        errorDecrementStatement_eq, errorReturnStatement_eq]⟩⟩

/-- The exact error-branch lowering data, chosen from `returnResultError_nonempty`. -/
noncomputable def
    InitializationPrefixLoweringData.returnResultError
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    ReturnResultErrorLoweringData data :=
  Classical.choice data.returnResultError_nonempty

/-- The lowered statement `lean_io_result_show_error(res)` of the error branch. -/
def ReturnResultErrorLoweringData.showErrorStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultErrorLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.call none
      (voidObjectArgumentFunction context
        exact.showErrorFunctionIdentifier)
      [GeneratedMain.resultExpression context
        exact.resultIdentifier])

/-- The lowered statement `lean_dec_ref(res)` of the error branch. -/
def ReturnResultErrorLoweringData.decrementStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultErrorLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.call none
      (voidObjectArgumentFunction context
        exact.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        exact.resultIdentifier])

/-- The lowered statement `return 1` of the error branch. -/
def ReturnResultErrorLoweringData.returnStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (_lowering : ReturnResultErrorLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.return (some ScalarClight.one))

/-- The lowered else branch of the result conditional is the right-nested sequence of `showErrorStatement`,
`decrementStatement` and `returnStatement`. -/
theorem ReturnResultErrorLoweringData.elseStatement_eq_named
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultErrorLoweringData data) :
    data.returnResult.elseStatement =
      .sequence exact.showErrorStatement
        (.sequence exact.decrementStatement
          exact.returnStatement) := by
  simpa [ReturnResultErrorLoweringData.showErrorStatement,
    ReturnResultErrorLoweringData.decrementStatement,
    ReturnResultErrorLoweringData.returnStatement,
    Clight.Statement.sourceSeq,
    Clight.Statement.sourceSequence] using exact.elseStatement_eq

/--
Semantic resources for the exact final error branch of generated `main`.
The branch prints the error payload, decrements the result object, and exits
the generated function through CompCert's value-return state.
-/
structure ReturnResultErrorExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate)
    (conditionEq : ReturnResultConditionLoweringData data)
    (errorEq : ReturnResultErrorLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  conditionMemory : model.Memory
  showErrorMemory : model.Memory
  decrementMemory : model.Memory
  finalMemory : model.Memory
  returnedValue : model.Value
  condition :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.ifThenElse
          (.tempVariable conditionEq.resultTemporary
            ScalarClight.boolType)
          data.returnResult.thenStatement
          (.sequence errorEq.showErrorStatement
            (.sequence errorEq.decrementStatement
              errorEq.returnStatement)))
        continuation)
      locals initialTemps initialMemory conditionMemory
      conditionEq.resultTemporary
      (resultIsOkFunction context conditionEq.functionIdentifier)
      [GeneratedMain.resultExpression context
        conditionEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      ScalarClight.boolType Clight.defaultCallingConvention
  conditionFalse :
    model.boolValue condition.resultValue ScalarClight.boolType
        conditionMemory =
      some false
  showError :
    ResolvedVoidCallResources model functionEntry caller
      (.sequence
        (.sequence errorEq.decrementStatement
          errorEq.returnStatement)
        continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      conditionMemory showErrorMemory
      (voidObjectArgumentFunction context
        errorEq.showErrorFunctionIdentifier)
      [GeneratedMain.resultExpression context
        errorEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention
  decrement :
    ResolvedVoidCallResources model functionEntry caller
      (.sequence errorEq.returnStatement continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      showErrorMemory decrementMemory
      (voidObjectArgumentFunction context
        errorEq.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        errorEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention
  returnCast :
    model.cast
        (model.intValue (UInt32.ofNat 1))
        ScalarClight.one.typeOf
        caller.returnType decrementMemory =
      some returnedValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      decrementMemory finalMemory

/-- The traces of the `lean_io_result_is_ok(res)` condition call on the error path: three empty traces followed by the
callee traces. -/
def ReturnResultErrorExecutionResources.conditionTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {errorEq : ReturnResultErrorLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultErrorExecutionResources data conditionEq errorEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.condition.calleeTraces

/-- The traces of the `lean_io_result_show_error(res)` call: three empty traces followed by the callee traces. -/
def ReturnResultErrorExecutionResources.showErrorTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {errorEq : ReturnResultErrorLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultErrorExecutionResources data conditionEq errorEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.showError.calleeTraces

/-- The traces of the `lean_dec_ref(res)` call on the error path: three empty traces followed by the callee traces. -/
def ReturnResultErrorExecutionResources.decrementTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {errorEq : ReturnResultErrorLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultErrorExecutionResources data conditionEq errorEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.decrement.calleeTraces

/-- The traces of the error branch: the error-printing and decrement traces with the empty traces of the sequencing
steps, then three empty traces for the return. -/
def ReturnResultErrorExecutionResources.branchTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {errorEq : ReturnResultErrorLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultErrorExecutionResources data conditionEq errorEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.showErrorTraces ++
    model.emptyTrace ::
      (model.emptyTrace :: resources.decrementTraces ++
        model.emptyTrace :: [model.emptyTrace, model.emptyTrace, model.emptyTrace])

/-- The traces of the final result conditional on the error path: an empty trace, the condition traces, two empty
traces, then the branch traces. -/
def ReturnResultErrorExecutionResources.traces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {conditionEq : ReturnResultConditionLoweringData data}
    {errorEq : ReturnResultErrorLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultErrorExecutionResources data conditionEq errorEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.conditionTraces ++
    model.emptyTrace :: model.emptyTrace :: resources.branchTraces

section Error

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
  {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
  {executable :
    Program.ExecutableCertificate moduleName declarationNames output resolved runtime context
      header main}
  {occurrence : EntryAdapter.MainOccurrence executable}
  {certificate : GeneratedMain.Certificate occurrence}
  {data : InitializationPrefixLoweringData certificate}
  {conditionEq : ReturnResultConditionLoweringData data}
  {errorEq : ReturnResultErrorLoweringData data}
  {model : ClightSemantics.Model} {functionEntry : ClightSemantics.FunctionEntry model}
  {caller : Clight.Function} {continuation : ClightSemantics.Continuation model}
  {locals : ClightSemantics.LocalEnvironment model}
  {initialTemps : ClightSemantics.TempEnvironment model} {initialMemory : model.Memory}

/-- The error branch statements, started with the condition result in its temporary and the condition memory, step
through `branchTraces` to the state returning `returnedValue` with `finalMemory`. -/
theorem ReturnResultErrorExecutionResources.branchExecution
    (resources :
      ReturnResultErrorExecutionResources data conditionEq errorEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence errorEq.showErrorStatement
          (.sequence errorEq.decrementStatement
            errorEq.returnStatement))
        continuation locals
        (initialTemps.set conditionEq.resultTemporary
          resources.condition.resultValue)
        resources.conditionMemory)
      resources.branchTraces
      (.returning resources.returnedValue
        continuation.callContinuation resources.finalMemory) := by
  clight_steps [resources.showError.steps, resources.decrement.steps,
    resources.returnCast, resources.freeLocals]

/-- On the error path, `data.returnResultStatement` steps through `resources.traces` to the state returning
`returnedValue` to the caller continuation with `finalMemory`. -/
theorem ReturnResultErrorExecutionResources.steps
    (resources :
      ReturnResultErrorExecutionResources data conditionEq errorEq
        model functionEntry caller continuation locals initialTemps
        initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.returnResultStatement
        continuation locals initialTemps initialMemory)
      resources.traces
      (.returning resources.returnedValue
        continuation.callContinuation resources.finalMemory) := by
  rw [data.returnResult.statement_eq,
    conditionEq.lowered_eq,
    errorEq.elseStatement_eq_named]
  clight_steps [resources.condition.steps, resources.conditionFalse,
    resources.branchExecution]

end Error

end LeanCodegen.EmitC.GeneratedMainSimulation
