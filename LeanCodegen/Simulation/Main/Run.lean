/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.Lowering

/-!
# Running the program after module initialization

Clight executions of the generated `main` once module initialization has returned.
`markEndInitializationFundef` is the external fundef that `lean.h` contributes for
`lean_io_mark_end_initialization`, and `CompCertV318GeneratedMainHeaderLaws` records
that the header boundary retains it at the identifier chosen by checked lowering.

`RunAfterInitializationSuccessExecutionResources` bundles the semantic resources of the
successful branch: the test of the initialization result, its decrement, task-manager
initialization and the call that runs the program's `main` on the process arguments,
together with their traces, final temporaries, `branchExecution` and step theorem.
`RunAfterInitializationSkippedExecutionResources` covers the path where the test fails
and those calls are skipped. Finally, `FinalizeTaskManagerLoweringData` is the exact
lowering of the `lean_finalize_task_manager` call,
`FinalizeTaskManagerExecutionResources` its execution, and
`entryBindings_afterFinalizeTaskManager` shows that the entry bindings survive both
lowerings.
-/

namespace LeanCodegen.EmitC.GeneratedMainSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
The exact external fundef contributed by pinned `lean/lean.h` for the
runtime notification emitted immediately after module initialization.
-/
def markEndInitializationFundef
    (context : ToClight.Context) : Clight.Fundef :=
  .external
    (ToClight.externalFunction context
      "lean_io_mark_end_initialization"
      (ToClight.externalSignature [] .void
        Clight.defaultCallingConvention))
    [] .void Clight.defaultCallingConvention

/--
The reconstructed preprocessed-header boundary retains the exact
`lean_io_mark_end_initialization(void)` declaration at the identifier chosen
by checked lowering.
-/
structure CompCertV318GeneratedMainHeaderLaws
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (markIdentifier : Clight.Ident) : Prop where
  markIdentifier_eq :
    context.identifier "lean_io_mark_end_initialization" =
      some markIdentifier
  markEndInitializationMember :
    (markIdentifier,
      .function (markEndInitializationFundef context)) ∈
        header.definitions

/--
Semantic resources for the successful generated branch after module
initialization. The condition result and call-result temporaries are threaded
exactly through the checked-Clight statements.
-/
structure RunAfterInitializationSuccessExecutionResources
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
    (conditionEq : ResultIsOkLoweringWitness data)
    (successEq : RunAfterInitializationLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  conditionMemory : model.Memory
  decrementMemory : model.Memory
  taskMemory : model.Memory
  runMainCallMemory : model.Memory
  finalMemory : model.Memory
  condition :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.ifThenElse
          (.tempVariable conditionEq.resultTemporary
            ScalarClight.boolType)
          (.sequence successEq.decrementStatement
            (.sequence successEq.taskStatement
              successEq.runMainStatement))
          data.runAfterInitialization.elseStatement)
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
  decrement :
    ResolvedVoidCallResources model functionEntry caller
      (.sequence
        (.sequence successEq.taskStatement
          successEq.runMainStatement)
        continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      conditionMemory decrementMemory
      (voidObjectArgumentFunction context
        successEq.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        successEq.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention
  initializeTaskManager :
    ResolvedVoidCallResources model functionEntry caller
      (.sequence successEq.runMainStatement continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      decrementMemory taskMemory
      (GeneratedMain.voidNoArgumentFunction
        successEq.taskFunctionIdentifier)
      [] [] .void Clight.defaultCallingConvention
  runMain :
    ResolvedCallAssignmentResources model functionEntry caller
      continuation locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      taskMemory runMainCallMemory finalMemory
      successEq.resultTemporary
      (leanRunMainFunction context context.target.charSignedness
        successEq.runMainFunctionIdentifier)
      [
        runMainPointerExpression context
          context.target.charSignedness successEq.runMainIdentifier,
        GeneratedMain.argcExpression successEq.argcIdentifier,
        GeneratedMain.argvExpression context.target.charSignedness
          successEq.argvIdentifier
      ]
      [
        runMainPointerType context context.target.charSignedness,
        EntryAdapter.signedIntType,
        GeneratedMain.argumentVectorType context.target.charSignedness
      ]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention
      (GeneratedMain.resultExpression context
        successEq.resultIdentifier)

/-- The traces of the `lean_io_result_is_ok(res)` condition call on the success path: three empty traces followed by the
callee traces. -/
def RunAfterInitializationSuccessExecutionResources.conditionTraces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {successEq : RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.condition.calleeTraces

/-- The traces of the `lean_dec_ref(res)` call: three empty traces followed by the callee traces. -/
def RunAfterInitializationSuccessExecutionResources.decrementTraces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {successEq : RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.decrement.calleeTraces

/-- The traces of the `lean_init_task_manager()` call: three empty traces followed by the callee traces. -/
def RunAfterInitializationSuccessExecutionResources.taskTraces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {successEq : RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.initializeTaskManager.calleeTraces

/-- The traces of `res = lean_run_main(&run_main, argc, argv)`: an empty trace, the call's three empty traces and callee
traces, then two empty traces for the assignment. -/
def RunAfterInitializationSuccessExecutionResources.runMainTraces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {successEq : RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  model.emptyTrace ::
    ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
      resources.runMain.calleeTraces) ++
    [model.emptyTrace, model.emptyTrace]

/-- The traces of the success block: the decrement, task-manager and `lean_run_main` traces with the empty traces of the
sequencing steps. -/
def RunAfterInitializationSuccessExecutionResources.branchTraces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {successEq : RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.decrementTraces ++
    model.emptyTrace ::
      (model.emptyTrace :: resources.taskTraces ++
        model.emptyTrace :: resources.runMainTraces)

/-- The traces of the post-initialization conditional on the success path: an empty trace, the condition traces, two
empty traces, then the branch traces. -/
def RunAfterInitializationSuccessExecutionResources.traces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {successEq : RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.conditionTraces ++
    model.emptyTrace :: model.emptyTrace :: resources.branchTraces

/-- The temporaries after the success path: `initialTemps` with the condition temporary and then the `lean_run_main`
result temporary set to the returned values. -/
def RunAfterInitializationSuccessExecutionResources.finalTemps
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {successEq : RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    ClightSemantics.TempEnvironment model :=
  (initialTemps.set conditionEq.resultTemporary
    resources.condition.resultValue).set successEq.resultTemporary
      resources.runMain.resultValue

section SuccessSteps

variable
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
  {conditionEq : ResultIsOkLoweringWitness data}
  {successEq : RunAfterInitializationLoweringData data}
  {model : ClightSemantics.Model}
  {functionEntry : ClightSemantics.FunctionEntry model}
  {caller : Clight.Function}
  {continuation : ClightSemantics.Continuation model}
  {locals : ClightSemantics.LocalEnvironment model}
  {initialTemps : ClightSemantics.TempEnvironment model}
  {initialMemory : model.Memory}

/-- The success block statements, started with the condition result in its temporary and the condition memory, step
through `branchTraces` to `skip` with `finalTemps` and `finalMemory`. -/
theorem
    RunAfterInitializationSuccessExecutionResources.branchExecution
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence successEq.decrementStatement
          (.sequence successEq.taskStatement
            successEq.runMainStatement))
        continuation locals
        (initialTemps.set conditionEq.resultTemporary
          resources.condition.resultValue)
        resources.conditionMemory)
      resources.branchTraces
      (.executing caller .skip continuation locals
        resources.finalTemps resources.finalMemory) := by
  clight_steps [resources.decrement.steps,
    resources.initializeTaskManager.steps, resources.runMain.steps]

/-- On the success path, `data.runAfterInitializationStatement` steps through `resources.traces` to `skip` with
`finalTemps` and `finalMemory`. -/
theorem RunAfterInitializationSuccessExecutionResources.steps
    (resources :
      RunAfterInitializationSuccessExecutionResources data
        conditionEq successEq model functionEntry caller
        continuation locals initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.runAfterInitializationStatement
        continuation locals initialTemps initialMemory)
      resources.traces
      (.executing caller .skip continuation locals
        resources.finalTemps resources.finalMemory) := by
  rw [data.runAfterInitialization.statement_eq,
    conditionEq.lowered_eq,
    successEq.thenStatement_eq_named]
  clight_steps [resources.condition.steps, resources.conditionTrue,
    resources.branchExecution]

end SuccessSteps

/--
Semantic resources for the generated path that skips the successful
post-initialization calls.
-/
structure RunAfterInitializationSkippedExecutionResources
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
    (conditionEq : ResultIsOkLoweringWitness data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  conditionMemory : model.Memory
  condition :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.ifThenElse
          (.tempVariable conditionEq.resultTemporary
            ScalarClight.boolType)
          data.runAfterInitialization.thenStatement .skip)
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

/-- The traces of the `lean_io_result_is_ok(res)` condition call on the skipped path: three empty traces followed by the
callee traces. -/
def RunAfterInitializationSkippedExecutionResources.conditionTraces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSkippedExecutionResources data
        conditionEq model functionEntry caller continuation locals
        initialTemps initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.condition.calleeTraces

/-- The traces of the post-initialization conditional on the skipped path: an empty trace, the condition traces, then
two empty traces. -/
def RunAfterInitializationSkippedExecutionResources.traces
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSkippedExecutionResources data
        conditionEq model functionEntry caller continuation locals
        initialTemps initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.conditionTraces ++
    [model.emptyTrace, model.emptyTrace]

/-- The temporaries after the skipped path: `initialTemps` with the condition temporary set to the result of
`lean_io_result_is_ok`. -/
def RunAfterInitializationSkippedExecutionResources.finalTemps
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSkippedExecutionResources data
        conditionEq model functionEntry caller continuation locals
        initialTemps initialMemory) :
    ClightSemantics.TempEnvironment model :=
  initialTemps.set conditionEq.resultTemporary
    resources.condition.resultValue

/-- On the skipped path, `data.runAfterInitializationStatement` steps through `resources.traces` to `skip` with
`finalTemps` and the condition memory. -/
theorem RunAfterInitializationSkippedExecutionResources.steps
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
    {conditionEq : ResultIsOkLoweringWitness data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationSkippedExecutionResources data
        conditionEq model functionEntry caller continuation locals
        initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.runAfterInitializationStatement
        continuation locals initialTemps initialMemory)
      resources.traces
      (.executing caller .skip continuation locals
        resources.finalTemps resources.conditionMemory) := by
  rw [data.runAfterInitialization.statement_eq,
    conditionEq.lowered_eq,
    data.runAfterInitialization.elseStatement_eq_skip]
  clight_steps [resources.condition.steps, resources.conditionFalse]

/--
Proof-relevant exact lowering of the generated task-manager finalization call.
-/
structure FinalizeTaskManagerLoweringData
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
  functionIdentifier : Clight.Ident
  functionIdentifier_eq :
    context.identifier "lean_finalize_task_manager" =
      some functionIdentifier
  finalState_eq :
    data.afterFinalizeTaskManager = data.afterRunAfterInitialization
  statement_eq :
    data.finalizeTaskManagerStatement =
      .sequence .skip
        (.call none
          (GeneratedMain.voidNoArgumentFunction
            functionIdentifier) [])

/-- Exact `lean_finalize_task_manager()` lowering data `FinalizeTaskManagerLoweringData` exists for `data`. -/
theorem
    InitializationPrefixLoweringData.finalizeTaskManager_nonempty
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
    Nonempty (FinalizeTaskManagerLoweringData data) := by
  have exact :
      GeneratedMain.VoidNoArgumentCallLowering context
        "lean_finalize_task_manager"
        data.afterRunAfterInitialization
        data.finalizeTaskManagerStatement
        data.afterFinalizeTaskManager :=
    GeneratedMain.VoidNoArgumentCallLowering.ofLowering <| by
      simpa [GeneratedMain.finalizeTaskManager,
        Direct.runtimeCall,
        GeneratedMain.voidNoArgumentSurfaceFunction] using
        data.finalizeTaskManagerLowering
  obtain ⟨functionIdentifier, functionIdentifier_eq,
      finalState_eq, statement_eq⟩ :=
    exact
  exact ⟨⟨functionIdentifier, functionIdentifier_eq,
    finalState_eq, statement_eq⟩⟩

/-- The exact lowering data of the `lean_finalize_task_manager()` call, chosen from `finalizeTaskManager_nonempty`. -/
noncomputable def
    InitializationPrefixLoweringData.finalizeTaskManager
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
    FinalizeTaskManagerLoweringData data :=
  Classical.choice data.finalizeTaskManager_nonempty

/--
Semantic resources for the exact generated task-manager finalization call.
-/
structure FinalizeTaskManagerExecutionResources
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
    (exact : FinalizeTaskManagerLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  finalMemory : model.Memory
  call :
    ResolvedVoidCallResources model functionEntry caller continuation
      locals temps initialMemory finalMemory
      (GeneratedMain.voidNoArgumentFunction
        exact.functionIdentifier)
      [] [] .void Clight.defaultCallingConvention

/-- The traces of the `lean_finalize_task_manager()` call: three empty traces followed by the callee traces. -/
def FinalizeTaskManagerExecutionResources.traces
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
    {exact : FinalizeTaskManagerLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      FinalizeTaskManagerExecutionResources data exact model
        functionEntry caller continuation locals temps initialMemory) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
    resources.call.calleeTraces

/-- `data.finalizeTaskManagerStatement` steps through `resources.traces` to `skip` with the temporaries unchanged and
`finalMemory`. -/
theorem FinalizeTaskManagerExecutionResources.steps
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
    {exact : FinalizeTaskManagerLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      FinalizeTaskManagerExecutionResources data exact model
        functionEntry caller continuation locals temps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.finalizeTaskManagerStatement
        continuation locals temps initialMemory)
      resources.traces
      (.executing caller .skip continuation locals temps
        resources.finalMemory) := by
  rw [exact.statement_eq]
  simpa [FinalizeTaskManagerExecutionResources.traces] using
    resources.call.steps

/-- The entry bindings of `argc`, `argv` and `res` still hold in the lowering state after the
`lean_finalize_task_manager()` call. -/
theorem
    InitializationPrefixLoweringData.entryBindings_afterFinalizeTaskManager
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
    GeneratedMain.EntryBindings context context.target.charSignedness
      data.afterFinalizeTaskManager := by
  obtain ⟨successEq⟩ :=
    data.runAfterInitializationLoweringData_nonempty
  obtain ⟨finalizeLowering⟩ :=
    data.finalizeTaskManager_nonempty
  have afterRunMainLocals_eq :
      successEq.afterRunMain.locals =
        data.runAfterInitialization.conditionState.locals :=
    ToClight.freshTemporary_preserves_locals context
      (GeneratedMain.objectPointerType context)
      data.runAfterInitialization.conditionState
      successEq.afterRunMain successEq.resultTemporary
      successEq.freshLowering
  have afterRunLocals_eq :
      data.afterRunAfterInitialization.locals =
        data.runAfterInitialization.conditionState.locals := by
    calc
      data.afterRunAfterInitialization.locals =
          data.runAfterInitialization.thenState.locals :=
        congrArg (fun state : ToClight.State => state.locals)
          data.runAfterInitialization.finalState_eq_thenState
      _ = successEq.afterRunMain.locals :=
        congrArg (fun state : ToClight.State => state.locals)
          successEq.thenState_eq
      _ = data.runAfterInitialization.conditionState.locals :=
        afterRunMainLocals_eq
  have afterFinalizeLocals_eq :
      data.afterFinalizeTaskManager.locals =
        data.runAfterInitialization.conditionState.locals := by
    calc
      data.afterFinalizeTaskManager.locals =
          data.afterRunAfterInitialization.locals :=
        congrArg (fun state : ToClight.State => state.locals)
          finalizeLowering.finalState_eq
      _ = data.runAfterInitialization.conditionState.locals :=
        afterRunLocals_eq
  simpa only [GeneratedMain.EntryBindings,
    afterFinalizeLocals_eq] using data.entryBindings_conditionState

end LeanCodegen.EmitC.GeneratedMainSimulation
