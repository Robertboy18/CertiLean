/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Block.Prefix
import CertiLean.Simulation.Main.Return

/-!
# Execution of the generated-main body

The checked-Clight execution of Lean's generated `main` body from its first statement to
the CompCert return state. `RunAfterInitializationPathResources` and
`ReturnResultPathResources` give the exact executions of the post-initialization
conditional (two paths) and of the final result conditional (exit code, no exit code, or
error report), with their final memories, temporaries, traces and steps.
`InitializationPrefixExecutionResources` threads memories and temporaries through the
three calls of the initialization prefix, since the runtime initializer is now called
inside the module initializer. `generatedMainExecution` runs the body through that
prefix up to the retained suffix.

`GeneratedMainSuffixExecutionResources` and `GeneratedMainBodyExecutionResources`
assemble the suffix and the whole body. The remaining lemmas are static. The generated
statements contain no automatic declarations, and the module initializer lowers to an
internal function of type `uint8_t -> lean_object*`. `GeneratedMainVariableLoweringData`
recovers the automatic-variable layout (`res` and `ret`) and the parameters, and shows
that the allocation names are pairwise distinct.
-/

namespace CertiLean.EmitC.GeneratedMainSimulation

open Lean

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
One of the two exact checked-Clight executions of the generated
post-initialization conditional.
-/
inductive RunAfterInitializationPathResources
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
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  | success
      {conditionEq : ResultIsOkLoweringWitness data}
      {successEq : RunAfterInitializationLoweringData data}
      (resources :
        RunAfterInitializationSuccessExecutionResources data
          conditionEq successEq model functionEntry caller
          continuation locals initialTemps initialMemory)
  | skipped
      {conditionEq : ResultIsOkLoweringWitness data}
      (resources :
        RunAfterInitializationSkippedExecutionResources data
          conditionEq model functionEntry caller continuation locals
          initialTemps initialMemory)

/-- The temporary environment after the post-initialization conditional: that of the success path or of the skipped
path. -/
def RunAfterInitializationPathResources.finalTemps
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    ClightSemantics.TempEnvironment model :=
  match resources with
  | .success resources => resources.finalTemps
  | .skipped resources => resources.finalTemps

/-- The memory after the post-initialization conditional: the success path's final memory, or the condition memory when
the branch is skipped. -/
def RunAfterInitializationPathResources.finalMemory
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    model.Memory :=
  match resources with
  | .success resources => resources.finalMemory
  | .skipped resources => resources.conditionMemory

/-- The traces of the post-initialization conditional along the success path or the skipped path. -/
def RunAfterInitializationPathResources.traces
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  match resources with
  | .success resources =>
    callBranchTraces model resources.condition.calleeTraces resources.branchTraces
  | .skipped resources => callBranchTraces model resources.condition.calleeTraces []

/-- `data.runAfterInitializationStatement` steps through `resources.traces` to `skip` with `resources.finalTemps` and
`resources.finalMemory`, on either path. -/
theorem RunAfterInitializationPathResources.steps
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RunAfterInitializationPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.runAfterInitializationStatement
        continuation locals initialTemps initialMemory)
      resources.traces
      (.executing caller .skip continuation locals
        resources.finalTemps resources.finalMemory) := by
  cases resources with
  | success resources =>
      exact resources.steps
  | skipped resources =>
      exact resources.steps

/--
One of the three exact checked-Clight executions of the generated final
result conditional: success with an exit code, success without one, or the
error-reporting branch.
-/
inductive ReturnResultPathResources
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
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  | exitCode
      {conditionEq : ReturnResultConditionLoweringData data}
      {exitEq : ReturnResultExitCodeLoweringData data}
      (resources :
        ReturnResultExitCodeExecutionResources data conditionEq
          exitEq model functionEntry caller continuation locals
          initialTemps initialMemory)
  | noExit
      {conditionEq : ReturnResultConditionLoweringData data}
      {noExitEq : ReturnResultNoExitLoweringData data}
      (resources :
        ReturnResultNoExitExecutionResources data conditionEq
          noExitEq model functionEntry caller continuation locals
          initialTemps initialMemory)
  | error
      {conditionEq : ReturnResultConditionLoweringData data}
      {errorEq : ReturnResultErrorLoweringData data}
      (resources :
        ReturnResultErrorExecutionResources data conditionEq errorEq
          model functionEntry caller continuation locals initialTemps
          initialMemory)

/-- The memory at the return of the final result conditional on its exit-code, no-exit or error path. -/
def ReturnResultPathResources.finalMemory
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    model.Memory :=
  match resources with
  | .exitCode resources => resources.finalMemory
  | .noExit resources => resources.finalMemory
  | .error resources => resources.finalMemory

/-- The value returned by the final result conditional on its exit-code, no-exit or error path. -/
def ReturnResultPathResources.returnedValue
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    model.Value :=
  match resources with
  | .exitCode resources => resources.returnedValue
  | .noExit resources => resources.returnedValue
  | .error resources => resources.returnedValue

/-- The traces of the final result conditional on its exit-code, no-exit or error path. -/
def ReturnResultPathResources.traces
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  match resources with
  | .exitCode resources =>
    callBranchTraces model resources.condition.calleeTraces resources.branchTraces
  | .noExit resources =>
    callBranchTraces model resources.condition.calleeTraces resources.branchTraces
  | .error resources =>
    callBranchTraces model resources.condition.calleeTraces resources.branchTraces

/-- `data.returnResultStatement` steps through `resources.traces` to the state returning `resources.returnedValue` to
the caller continuation with `resources.finalMemory`, on each of the three paths. -/
theorem ReturnResultPathResources.steps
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      ReturnResultPathResources data model functionEntry caller
        continuation locals initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller data.returnResultStatement
        continuation locals initialTemps initialMemory)
      resources.traces
      (.returning resources.returnedValue
        continuation.callContinuation resources.finalMemory) := by
  cases resources with
  | exitCode resources =>
      exact resources.steps
  | noExit resources =>
      exact resources.steps
  | error resources =>
      exact resources.steps

/-- The three checked-Clight statements retained after initialization. -/
def InitializationPrefixLoweringData.suffix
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
    List Clight.Statement := [
  data.runAfterInitializationStatement,
  data.finalizeTaskManagerStatement,
  data.returnResultStatement
]

/-- The Clight statements after the module-initializer call: the `lean_io_mark_end_initialization` statement followed by
the suffix. -/
def InitializationPrefixLoweringData.afterModule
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
    List Clight.Statement :=
  data.markStatement :: data.suffix

/-- The Clight statements after the `lean_setup_args` call: the module-initializer statement followed by
`afterModule`. -/
def InitializationPrefixLoweringData.afterSetup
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
    List Clight.Statement :=
  data.initializeModuleStatement :: data.afterModule

/--
All concrete semantic resources needed to execute the exact three calls in
the initialization prefix. Memories and temporary environments are threaded
in emission order. The runtime initializer is no longer called here: Lean
4.35 moved that external call into the selected module initializer.
-/
structure InitializationPrefixExecutionResources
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
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  setupCallMemory : model.Memory
  setupAssignmentMemory : model.Memory
  moduleCallMemory : model.Memory
  moduleAssignmentMemory : model.Memory
  finalMemory : model.Memory
  setup :
    ResolvedCallAssignmentResources model functionEntry caller
      (.sequence
        (Clight.Statement.sourceSeq data.afterSetup)
        continuation)
      locals initialTemps initialMemory setupCallMemory
      setupAssignmentMemory data.setupResultTemporary
      (GeneratedMain.setupArgumentsFunction
        context.target.charSignedness data.setupFunctionIdentifier)
      [GeneratedMain.argcExpression data.argcIdentifier,
        GeneratedMain.argvExpression
          context.target.charSignedness data.argvIdentifier]
      [EntryAdapter.signedIntType,
        GeneratedMain.argumentVectorType
          context.target.charSignedness]
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      Clight.defaultCallingConvention
      (GeneratedMain.argvExpression
        context.target.charSignedness data.argvIdentifier)
  initializeModule :
    ResolvedCallAssignmentResources model functionEntry caller
      (.sequence
        (Clight.Statement.sourceSeq data.afterModule)
        continuation)
      locals
      (initialTemps.set data.setupResultTemporary
        setup.resultValue)
      setupAssignmentMemory moduleCallMemory moduleAssignmentMemory
      data.moduleResultTemporary
      (GeneratedMain.initializationFunction context
        data.moduleFunctionIdentifier)
      [ScalarClight.one]
      [ScalarClight.uint8Type]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention
      (GeneratedMain.resultExpression context
        data.resultIdentifier)
  markEndInitialization :
    ResolvedVoidCallResources model functionEntry caller
      (.sequence
        (Clight.Statement.sourceSeq data.suffix)
        continuation)
      locals
      ((initialTemps.set data.setupResultTemporary
        setup.resultValue).set data.moduleResultTemporary
          initializeModule.resultValue)
      moduleAssignmentMemory finalMemory
      (GeneratedMain.voidNoArgumentFunction
        data.markFunctionIdentifier)
      [] [] .void Clight.defaultCallingConvention

/-- The temporaries after the initialization prefix: `initialTemps` with the `lean_setup_args` result temporary and then
the module-initializer result temporary set to the returned values. -/
def InitializationPrefixExecutionResources.finalTemps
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      InitializationPrefixExecutionResources data model functionEntry
        caller continuation locals initialTemps initialMemory) :
    ClightSemantics.TempEnvironment model :=
  (initialTemps.set data.setupResultTemporary
    resources.setup.resultValue).set
      data.moduleResultTemporary
      resources.initializeModule.resultValue

/-- The lowered `lean_setup_args` statement is not `skip`. -/
theorem InitializationPrefixLoweringData.setupStatement_ne_skip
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
    data.setupStatement ≠ .skip := by
  rw [data.setupStatement_eq]
  intro equality
  cases equality

/-- The lowered module-initializer statement is not `skip`. -/
theorem InitializationPrefixLoweringData.initializeModuleStatement_ne_skip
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
    data.initializeModuleStatement ≠ .skip := by
  rw [data.initializeModuleStatement_eq]
  intro equality
  cases equality

/-- The lowered `lean_io_mark_end_initialization` statement is not `skip`. -/
theorem InitializationPrefixLoweringData.markStatement_ne_skip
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
    data.markStatement ≠ .skip := by
  rw [data.markStatement_eq]
  intro equality
  cases equality

/--
Execute the exact checked-Clight initialization prefix emitted by Lean's
generated `main`, stopping at the retained success/failure,
task-manager-finalization, and result-return suffix.
-/
def InitializationPrefixExecutionResources.statementPrefix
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      InitializationPrefixExecutionResources data model functionEntry
        caller continuation locals initialTemps initialMemory) :
    SemanticBridge.StatementPrefixExecution model context
      certificate.parameterState data.afterInitializeModule
      functionEntry caller continuation
      locals initialTemps initialMemory
      locals resources.finalTemps resources.finalMemory
      [
        GeneratedMain.resultDeclaration,
        GeneratedMain.setupArguments context.target.charSignedness,
        GeneratedMain.initializeModule executable.entryPoint,
        GeneratedMain.markEndInitialization
      ]
      data.suffix := by
  let tail :=
    SemanticBridge.StatementPrefixExecution.nil context
      data.afterInitializeModule functionEntry caller continuation
      locals resources.finalTemps resources.finalMemory data.suffix
  let markTail :=
    SemanticBridge.StatementPrefixExecution.cons tail
      data.markLowering
      (by
        dsimp only [tail,
          SemanticBridge.StatementPrefixExecution.nil]
        rw [data.markStatement_eq]
        exact resources.markEndInitialization.steps)
      data.markStatement_ne_skip
      (Clight.Statement.sourceSeq_append_ne_skip_of_right
        tail.clightStatements data.suffix data.suffix_ne_skip)
  let moduleTail :=
    SemanticBridge.StatementPrefixExecution.cons markTail
      data.initializeModuleLowering
      (by
        dsimp only [markTail,
          SemanticBridge.StatementPrefixExecution.cons, tail,
          SemanticBridge.StatementPrefixExecution.nil]
        rw [data.initializeModuleStatement_eq]
        simpa only [
          InitializationPrefixLoweringData.afterModule,
          List.cons_append, List.nil_append,
          InitializationPrefixExecutionResources.finalTemps] using
          resources.initializeModule.steps)
      data.initializeModuleStatement_ne_skip
      (Clight.Statement.sourceSeq_append_ne_skip_of_right
        markTail.clightStatements data.suffix data.suffix_ne_skip)
  let setupTail :=
    SemanticBridge.StatementPrefixExecution.cons moduleTail
      data.setupLowering
      (by
        dsimp only [moduleTail,
          SemanticBridge.StatementPrefixExecution.cons, markTail,
          tail, SemanticBridge.StatementPrefixExecution.nil]
        rw [data.setupStatement_eq]
        simpa only [
          InitializationPrefixLoweringData.afterModule,
          InitializationPrefixLoweringData.afterSetup,
          List.cons_append, List.nil_append] using
          resources.setup.steps)
      data.setupStatement_ne_skip
      (Clight.Statement.sourceSeq_append_ne_skip_of_right
        moduleTail.clightStatements data.suffix data.suffix_ne_skip)
  exact SemanticBridge.StatementPrefixExecution.prependSkip
    setupTail data.declarationLowering

/-- The Clight statements of the executed prefix are `skip` (the result declaration), the `lean_setup_args` statement,
the module-initializer statement and the mark statement. -/
theorem InitializationPrefixExecutionResources.statementPrefix_clightStatements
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      InitializationPrefixExecutionResources data model functionEntry
        caller continuation locals initialTemps initialMemory) :
    resources.statementPrefix.clightStatements = [
      .skip,
      data.setupStatement,
      data.initializeModuleStatement,
      data.markStatement
    ] :=
  rfl

/-- The body of the lowered generated `main` is `Clight.Statement.sourceSeq` of the prefix statements followed by
`data.suffix`. -/
theorem InitializationPrefixExecutionResources.functionBody_eq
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      InitializationPrefixExecutionResources data model functionEntry
        caller continuation locals initialTemps initialMemory) :
    occurrence.loweredFunction.function.body =
      Clight.Statement.sourceSeq
        (resources.statementPrefix.clightStatements ++ data.suffix) := by
  rw [certificate.functionBody, data.body_eq,
    resources.statementPrefix_clightStatements]
  rfl

/--
Execute the selected generated `main` body itself through the complete
initialization prefix. The terminal statement is the exact checked-Clight
suffix beginning with Lean's success/failure conditional.
-/
theorem InitializationPrefixExecutionResources.generatedMainExecution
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      InitializationPrefixExecutionResources data model functionEntry
        occurrence.loweredFunction.function continuation
        locals initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        occurrence.loweredFunction.function.body
        continuation locals initialTemps initialMemory)
      resources.statementPrefix.traces
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq data.suffix)
        continuation locals resources.finalTemps
        resources.finalMemory) := by
  rw [resources.functionBody_eq]
  exact resources.statementPrefix.execution

/--
`Cutil.sseq` retains an ordinary Clight sequence whenever neither side is
`skip`.
-/
theorem sourceSequence_eq_sequence_of_ne_skip
    (left right : Clight.Statement)
    (left_ne_skip : left ≠ .skip)
    (right_ne_skip : right ≠ .skip) :
    Clight.Statement.sourceSequence left right =
      .sequence left right := by
  cases left <;> cases right <;>
    simp_all [Clight.Statement.sourceSequence]

/-- The lowered post-initialization conditional is not `skip`. -/
theorem InitializationPrefixLoweringData.runAfterInitializationStatement_ne_skip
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
    data.runAfterInitializationStatement ≠ .skip := by
  apply lowerBlockSkipIfThenElse_ne_skip
  simpa [GeneratedMain.runAfterInitialization] using
    data.runAfterInitializationLowering

/-- Given its exact lowering data, the lowered `lean_finalize_task_manager` statement is not `skip`. -/
theorem InitializationPrefixLoweringData.finalizeTaskManagerStatement_ne_skip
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
    (exact : FinalizeTaskManagerLoweringData data) :
    data.finalizeTaskManagerStatement ≠ .skip := by
  rw [exact.statement_eq]
  intro equality
  cases equality

/-- The lowered final result conditional is not `skip`. -/
theorem InitializationPrefixLoweringData.returnResultStatement_ne_skip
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
    data.returnResultStatement ≠ .skip := by
  rw [data.returnResult.statement_eq]
  intro equality
  cases equality

/-- Given the task-manager finalization lowering data, `sourceSeq data.suffix` is the right-nested sequence of the
post-initialization, finalization and result statements. -/
theorem InitializationPrefixLoweringData.suffix_eq_nested_sequence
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
    (finalizeLowering : FinalizeTaskManagerLoweringData data) :
    Clight.Statement.sourceSeq data.suffix =
      .sequence data.runAfterInitializationStatement
        (.sequence data.finalizeTaskManagerStatement
          data.returnResultStatement) := by
  have run_ne_skip :=
    data.runAfterInitializationStatement_ne_skip
  have finalize_ne_skip :=
    data.finalizeTaskManagerStatement_ne_skip finalizeLowering
  have return_ne_skip :=
    data.returnResultStatement_ne_skip
  have finalAndReturn_ne_skip :
      Clight.Statement.sequence
          data.finalizeTaskManagerStatement
          data.returnResultStatement ≠
        .skip := by
    intro equality
    cases equality
  change
    Clight.Statement.sourceSequence
        data.runAfterInitializationStatement
        (Clight.Statement.sourceSequence
          data.finalizeTaskManagerStatement
          (Clight.Statement.sourceSeq
            [data.returnResultStatement])) =
      .sequence data.runAfterInitializationStatement
        (.sequence data.finalizeTaskManagerStatement
          data.returnResultStatement)
  rw [Clight.Statement.sourceSeq_singleton]
  rw [sourceSequence_eq_sequence_of_ne_skip
      data.finalizeTaskManagerStatement data.returnResultStatement
      finalize_ne_skip return_ne_skip]
  exact sourceSequence_eq_sequence_of_ne_skip
    data.runAfterInitializationStatement
    (.sequence data.finalizeTaskManagerStatement
      data.returnResultStatement)
    run_ne_skip finalAndReturn_ne_skip

/--
Execution resources for the retained three-statement suffix of
generated `main`.
-/
structure GeneratedMainSuffixExecutionResources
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
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  runAfter :
    RunAfterInitializationPathResources data model functionEntry caller
      (.sequence
        (.sequence data.finalizeTaskManagerStatement
          data.returnResultStatement)
        continuation)
      locals initialTemps initialMemory
  finalizeLowering : FinalizeTaskManagerLoweringData data
  finalize :
    FinalizeTaskManagerExecutionResources data finalizeLowering model
      functionEntry caller
      (.sequence data.returnResultStatement continuation)
      locals runAfter.finalTemps runAfter.finalMemory
  returnResult :
    ReturnResultPathResources data model functionEntry caller
      continuation locals runAfter.finalTemps finalize.finalMemory

/-- The traces of the generated-main suffix: the post-initialization, task-manager finalization and result-conditional
traces, with the empty traces of the four sequencing steps before and between them. -/
def GeneratedMainSuffixExecutionResources.traces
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainSuffixExecutionResources data model functionEntry
        caller continuation locals initialTemps initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.runAfter.traces ++
    model.emptyTrace ::
      (model.emptyTrace :: resources.finalize.traces ++
        model.emptyTrace :: resources.returnResult.traces)

/-- `sourceSeq data.suffix` steps through `resources.traces` to the state returning the result conditional's value to
the caller continuation with its final memory. -/
theorem GeneratedMainSuffixExecutionResources.steps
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainSuffixExecutionResources data model functionEntry
        caller continuation locals initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (Clight.Statement.sourceSeq data.suffix)
        continuation locals initialTemps initialMemory)
      resources.traces
      (.returning resources.returnResult.returnedValue
        continuation.callContinuation
          resources.returnResult.finalMemory) := by
  rw [data.suffix_eq_nested_sequence resources.finalizeLowering]
  clight_steps [resources.runAfter.steps, resources.finalize.steps,
    resources.returnResult.steps]

/--
All concrete branch and runtime resources needed to execute the selected
generated `main` body from its first checked-Clight statement through its
CompCert return state.
-/
structure GeneratedMainBodyExecutionResources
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
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  initialization :
    InitializationPrefixExecutionResources data model functionEntry
      occurrence.loweredFunction.function continuation locals
      initialTemps initialMemory
  suffix :
    GeneratedMainSuffixExecutionResources data model functionEntry
      occurrence.loweredFunction.function continuation locals
      initialization.finalTemps initialization.finalMemory

/-- The traces of the generated-main body: the initialization-prefix traces followed by the suffix traces. -/
def GeneratedMainBodyExecutionResources.traces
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainBodyExecutionResources data model functionEntry
        continuation locals initialTemps initialMemory) :
    List model.Trace :=
  resources.initialization.statementPrefix.traces ++
    resources.suffix.traces

/-- The body of the lowered generated `main` steps through `resources.traces` to the state returning the result
conditional's value to the caller continuation with its final memory. -/
theorem GeneratedMainBodyExecutionResources.steps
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
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainBodyExecutionResources data model functionEntry
        continuation locals initialTemps initialMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        occurrence.loweredFunction.function.body
        continuation locals initialTemps initialMemory)
      resources.traces
      (.returning resources.suffix.returnResult.returnedValue
        continuation.callContinuation
          resources.suffix.returnResult.finalMemory) := by
  have whole :=
    ClightSemantics.Steps.trans
      resources.initialization.generatedMainExecution
      resources.suffix.steps
  simpa [GeneratedMainBodyExecutionResources.traces] using whole

/--
The generated argument-setup assignment contains no automatic declaration.
-/
theorem setupArguments_declarationFree
    (signedness : Clight.Signedness) :
    ToClight.DeclarationFreeStatement
      (GeneratedMain.setupArguments signedness) := by
  unfold GeneratedMain.setupArguments
  exact .assign _ _

/--
The generated module-initialization assignment contains no automatic
declaration.
-/
theorem initializeModule_declarationFree
    (program : EntryPointClight.Program) :
    ToClight.DeclarationFreeStatement
      (GeneratedMain.initializeModule program) := by
  unfold GeneratedMain.initializeModule
  exact .assign _ _

/--
The generated end-of-initialization marker contains no automatic declaration.
-/
theorem markEndInitialization_declarationFree :
    ToClight.DeclarationFreeStatement
      GeneratedMain.markEndInitialization := by
  unfold GeneratedMain.markEndInitialization
  exact .expression _

/--
The optional generated task-manager path contains calls and an assignment but
no automatic declaration.
-/
theorem runAfterInitialization_declarationFree
    (signedness : Clight.Signedness) :
    ToClight.DeclarationFreeStatement
      (GeneratedMain.runAfterInitialization signedness) := by
  unfold GeneratedMain.runAfterInitialization
  apply ToClight.DeclarationFreeStatement.ifThenElse
  · apply ToClight.DeclarationFreeStatement.block
    exact .cons (.expression _)
      (.cons (.expression _)
        (.cons (.assign _ _) .nil))
  · exact .skip

/--
The generated task-manager finalizer contains no automatic declaration.
-/
theorem finalizeTaskManager_declarationFree :
    ToClight.DeclarationFreeStatement
      GeneratedMain.finalizeTaskManager := by
  unfold GeneratedMain.finalizeTaskManager
  exact .expression _

/--
The module initializer lowers to an internal Clight function with
the exact `uint8_t -> lean_object*` type used by generated `main`.
-/
theorem initializationSection_loweredFunctionType
    {context : ToClight.Context}
    (selectedSection : InitializationClight.Section)
    {inputStringTable : ToClight.StringTable}
    {loweredFunction : ToClight.LoweredFunction}
    (lowering :
      ToClight.lowerFunction context selectedSection.functionDefinition
          inputStringTable =
        .ok loweredFunction) :
    ClightSemantics.functionType loweredFunction.function =
      GeneratedMain.initializationFunctionType context := by
  obtain ⟨parameters, parameterState, body, finalState, resultType,
      parameterLowering, _, resultLowering, lowered_eq⟩ :=
    GeneratedMain.lowerFunction_decompose lowering
  have parameterTypes :
      parameters.map Prod.snd =
        [ScalarClight.uint8Type] := by
    exact ToClight.lowerParameters_singleton_result_type
      (parameter := {
        type := .uint8
        name := some "builtin"
      })
      (initialState := { stringTable := inputStringTable })
      (finalState := parameterState)
      (by
        simp [ToClight.ofType,
          ScalarClight.uint8Type,
          Pure.pure, Except.pure])
      (by
        simpa [InitializationClight.Section.functionDefinition] using
          parameterLowering)
  have expectedResultType :
      ToClight.ofType context InitializationClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [InitializationClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      GeneratedMain.objectPointerType, ToClight.pointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have resultTypeEq :
      ToClight.ofType context InitializationClight.objectPointer =
        .ok resultType := by
    simpa [InitializationClight.Section.functionDefinition] using
      resultLowering
  rw [expectedResultType] at resultTypeEq
  have resultType_eq :
      resultType = GeneratedMain.objectPointerType context :=
    (Except.ok.inj resultTypeEq).symm
  rw [lowered_eq]
  simp only [ClightSemantics.functionType]
  rw [parameterTypes, resultType_eq]
  rfl

/--
Lowering generated `main`'s two parameters leaves the automatic-variable
list empty. Parameters occupy their own Clight function field.
-/
theorem certificate_parameterState_variables_eq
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
    (certificate : GeneratedMain.Certificate occurrence) :
    certificate.parameterState.variables = [] := by
  obtain ⟨argcIdentifier, argvIdentifier, afterArgc,
      argcIdentifier_eq, argvIdentifier_eq, argcLowering, argvLowering,
      parameters_eq⟩ :=
    certificate.parametersLowering
  have argcVariables :=
    ToClight.addParameter_preservesVariables context {
      type := EntryPointClight.signedInt
      name := some "argc"
    } { stringTable := occurrence.inputStringTable }
      (argcIdentifier, EntryAdapter.signedIntType) afterArgc argcLowering
  have argvVariables :=
    ToClight.addParameter_preservesVariables context {
      type :=
        EntryPointClight.argumentVector context.target.charSignedness
      name := some "argv"
    } afterArgc
      (argvIdentifier,
        GeneratedMain.argumentVectorType
          context.target.charSignedness)
      certificate.parameterState argvLowering
  calc
    certificate.parameterState.variables =
        afterArgc.variables :=
      argvVariables
    _ = ({ stringTable := occurrence.inputStringTable } :
          ToClight.State).variables :=
      argcVariables
    _ = [] := rfl

/--
Immediately before generated `main` tests its final result, `res` is the only
Clight automatic variable accumulated so far.
-/
theorem InitializationPrefixLoweringData.afterFinalizeTaskManager_variables_eq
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
    data.afterFinalizeTaskManager.variables = [
      (data.resultIdentifier,
        GeneratedMain.objectPointerType context)
    ] := by
  have resultType :
      ToClight.ofType context EntryPointClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      GeneratedMain.objectPointerType, ToClight.pointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have declarationVariables :=
    ToClight.lower_declaration_without_initializer_variables_eq
      data.resultIdentifier_eq resultType data.declarationLowering
  have setupVariables :=
    (setupArguments_declarationFree
      context.target.charSignedness).lowering_preservesVariables context
      data.afterDeclaration data.setupStatement
      data.afterSetupArguments data.setupLowering
  have moduleVariables :=
    (initializeModule_declarationFree
      executable.entryPoint).lowering_preservesVariables context
      data.afterSetupArguments data.initializeModuleStatement
      data.afterInitializeModule data.initializeModuleLowering
  have markVariables :=
    markEndInitialization_declarationFree.lowering_preservesVariables
      context data.afterInitializeModule data.markStatement
      data.afterInitializeModule data.markLowering
  have runVariables :=
    (runAfterInitialization_declarationFree
      context.target.charSignedness).lowering_preservesVariables context
      data.afterInitializeModule data.runAfterInitializationStatement
      data.afterRunAfterInitialization
      data.runAfterInitializationLowering
  have finalizeVariables :=
    finalizeTaskManager_declarationFree.lowering_preservesVariables
      context data.afterRunAfterInitialization
      data.finalizeTaskManagerStatement data.afterFinalizeTaskManager
      data.finalizeTaskManagerLowering
  calc
    data.afterFinalizeTaskManager.variables =
        data.afterRunAfterInitialization.variables :=
      finalizeVariables
    _ = data.afterInitializeModule.variables :=
      runVariables
    _ = data.afterSetupArguments.variables :=
      moduleVariables
    _ = data.afterDeclaration.variables :=
      setupVariables
    _ = ToClight.addVariable (data.resultIdentifier,
          GeneratedMain.objectPointerType context)
        certificate.parameterState.variables :=
      declarationVariables
    _ = [
        (data.resultIdentifier,
          GeneratedMain.objectPointerType context)
      ] := by rw [certificate_parameterState_variables_eq certificate]; rfl

/--
Automatic-variable layout recovered from the complete generated-main
lowering. The final lowering state is stored in reverse declaration order,
while the selected Clight function exposes source declaration order.
-/
structure GeneratedMainVariableLoweringData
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
  returnIdentifier : Clight.Ident
  returnIdentifier_eq :
    context.identifier "ret" = some returnIdentifier
  finalState_variables_eq :
    certificate.finalState.variables = [
      (returnIdentifier, EntryAdapter.signedIntType),
      (data.resultIdentifier,
        GeneratedMain.objectPointerType context)
    ]
  functionVariables_eq :
    occurrence.loweredFunction.function.variables = [
      (data.resultIdentifier,
        GeneratedMain.objectPointerType context),
      (returnIdentifier, EntryAdapter.signedIntType)
    ]

/--
The exact generated-main variable layout is determined by the two
declarations `res` and `ret`.
-/
theorem GeneratedMainVariableLoweringData.nonempty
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
    Nonempty (GeneratedMainVariableLoweringData data) := by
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
  have returnDeclarationType :
      ToClight.declarationType context
          EntryPointClight.signedInt
          (some (.expression <|
            GeneratedMain.successfulReturn
              executable.entryPoint)) =
        .ok
          (EntryPointClight.signedInt,
            EntryAdapter.signedIntType,
            .variable) := by
    simp [ToClight.declarationType,
      EntryPointClight.signedInt, ToClight.ofType,
      ToClight.intType,
      EntryAdapter.signedIntType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  obtain ⟨completeType, clightType, kind, returnIdentifier,
      identifierState, addedState, loweredValue,
      declarationTypeLowering, identifierLowering,
      addLocalLowering, valueLowering, statement_eq⟩ :=
    ToClight.lower_declaration_expression_decompose
      returnDeclarationLowering
  rw [returnDeclarationType] at declarationTypeLowering
  have declarationTriple_eq :=
    Except.ok.inj declarationTypeLowering
  cases declarationTriple_eq
  obtain ⟨returnIdentifier_eq, identifierState_eq⟩ :=
    ToClight.resolveIdentifier_success identifierLowering
  have conditionVariables :=
    ToClight.lowerExpr_preservesVariables context
      GeneratedMain.resultIsOk data.afterFinalizeTaskManager
      data.returnResult.conditionResult
      data.returnResult.conditionState
      data.returnResult.conditionLowering
  have returnVariables :=
    ToClight.lower_declaration_expression_variables_eq
      returnDeclarationType returnIdentifier_eq
      returnDeclarationLowering
  have successDecrementVariables :=
    (ToClight.DeclarationFreeStatement.expression
      (Direct.runtimeCall "lean_dec_ref" .void
        [EntryPointClight.resultValue])).lowering_preservesVariables context
        afterReturnDeclaration successDecrementStatement
        afterSuccessDecrement successDecrementLowering
  have successReturnVariables :=
    (ToClight.DeclarationFreeStatement.returnSome
      (EntryPointClight.localExpr "ret"
        EntryPointClight.signedInt)).lowering_preservesVariables context
        afterSuccessDecrement successReturnStatement
        afterSuccessReturn successReturnLowering
  have thenStateVariables :
      data.returnResult.thenState.variables =
        afterSuccessReturn.variables := by
    simpa using
      congrArg (fun state : ToClight.State => state.variables)
        thenState_eq
  have showErrorVariables :=
    (ToClight.DeclarationFreeStatement.expression
      (Direct.runtimeCall "lean_io_result_show_error" .void
        [EntryPointClight.resultValue])).lowering_preservesVariables context
        data.returnResult.thenState showErrorStatement
        afterShowError showErrorLowering
  have errorDecrementVariables :=
    (ToClight.DeclarationFreeStatement.expression
      (Direct.runtimeCall "lean_dec_ref" .void
        [EntryPointClight.resultValue])).lowering_preservesVariables context
        afterShowError errorDecrementStatement
        afterErrorDecrement errorDecrementLowering
  have errorReturnVariables :=
    (ToClight.DeclarationFreeStatement.returnSome
      (EntryPointClight.integer 1)).lowering_preservesVariables context
        afterErrorDecrement errorReturnStatement
        afterErrorReturn errorReturnLowering
  have finalStateVariables :
      certificate.finalState.variables =
        afterErrorReturn.variables := by
    simpa using
      congrArg (fun state : ToClight.State => state.variables)
        finalState_eq
  have finalStateVariablesEq :
      certificate.finalState.variables = [
        (returnIdentifier, EntryAdapter.signedIntType),
        (data.resultIdentifier,
          GeneratedMain.objectPointerType context)
      ] := by
    calc
      certificate.finalState.variables =
          afterErrorReturn.variables :=
        finalStateVariables
      _ = afterErrorDecrement.variables :=
        errorReturnVariables
      _ = afterShowError.variables :=
        errorDecrementVariables
      _ = data.returnResult.thenState.variables :=
        showErrorVariables
      _ = afterSuccessReturn.variables :=
        thenStateVariables
      _ = afterSuccessDecrement.variables :=
        successReturnVariables
      _ = afterReturnDeclaration.variables :=
        successDecrementVariables
      _ = ToClight.addVariable (returnIdentifier, EntryAdapter.signedIntType)
          data.returnResult.conditionState.variables :=
        returnVariables
      _ = ToClight.addVariable (returnIdentifier, EntryAdapter.signedIntType)
          data.afterFinalizeTaskManager.variables := by
        rw [conditionVariables]
      _ = [
          (returnIdentifier, EntryAdapter.signedIntType),
          (data.resultIdentifier,
            GeneratedMain.objectPointerType context)
        ] := by
        rw [data.afterFinalizeTaskManager_variables_eq]
        exact ToClight.addVariable_of_not_mem fun member => by
          cases congrArg Prod.snd (List.mem_singleton.mp member)
  have functionVariables :
      occurrence.loweredFunction.function.variables = [
        (data.resultIdentifier,
          GeneratedMain.objectPointerType context),
        (returnIdentifier, EntryAdapter.signedIntType)
      ] := by
    calc
      occurrence.loweredFunction.function.variables =
          certificate.finalState.variables.reverse := by
        rw [certificate.lowered_eq]
      _ = [
          (data.resultIdentifier,
            GeneratedMain.objectPointerType context),
          (returnIdentifier, EntryAdapter.signedIntType)
        ] := by simp [finalStateVariablesEq]
  exact ⟨{
    returnIdentifier := returnIdentifier
    returnIdentifier_eq := returnIdentifier_eq
    finalState_variables_eq := finalStateVariablesEq
    functionVariables_eq := functionVariables
  }⟩

/-- A chosen `GeneratedMainVariableLoweringData` for `data`, obtained from
`GeneratedMainVariableLoweringData.nonempty`. -/
noncomputable def InitializationPrefixLoweringData.variableLowering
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
    GeneratedMainVariableLoweringData data :=
  Classical.choice (GeneratedMainVariableLoweringData.nonempty data)

/--
The two checked parameters of the selected generated `main` use the exact
identifiers already recovered by the statement-level lowering certificate.
-/
theorem InitializationPrefixLoweringData.functionParameters_eq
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
    occurrence.loweredFunction.function.parameters = [
      (data.argcIdentifier, EntryAdapter.signedIntType),
      (data.argvIdentifier,
        GeneratedMain.argumentVectorType
          context.target.charSignedness)
    ] := by
  rw [certificate.functionParameters]
  obtain ⟨argcIdentifier, argvIdentifier, afterArgc,
      argcIdentifier_eq, argvIdentifier_eq, argcLowering, argvLowering,
      parameters_eq⟩ :=
    certificate.parametersLowering
  rw [data.argcIdentifier_eq] at argcIdentifier_eq
  injection argcIdentifier_eq with argcIdentifier_eq'
  subst argcIdentifier
  rw [data.argvIdentifier_eq] at argvIdentifier_eq
  injection argvIdentifier_eq with argvIdentifier_eq'
  subst argvIdentifier
  exact parameters_eq

/--
The four named generated-main allocation entries are pairwise distinct
because they arise from four distinct source spellings through the checked
identifier table.
-/
theorem GeneratedMainVariableLoweringData.allocationNamesNodup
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
    (variables : GeneratedMainVariableLoweringData data)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective) :
    ((occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables).map
      Prod.fst).Nodup := by
  have argc_ne_argv :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      sourceIdentifiersInjective (by decide)
      data.argcIdentifier_eq data.argvIdentifier_eq
  have argc_ne_res :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      sourceIdentifiersInjective (by decide)
      data.argcIdentifier_eq data.resultIdentifier_eq
  have argc_ne_ret :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      sourceIdentifiersInjective (by decide)
      data.argcIdentifier_eq variables.returnIdentifier_eq
  have argv_ne_res :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      sourceIdentifiersInjective (by decide)
      data.argvIdentifier_eq data.resultIdentifier_eq
  have argv_ne_ret :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      sourceIdentifiersInjective (by decide)
      data.argvIdentifier_eq variables.returnIdentifier_eq
  have res_ne_ret :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      sourceIdentifiersInjective (by decide)
      data.resultIdentifier_eq variables.returnIdentifier_eq
  rw [data.functionParameters_eq, variables.functionVariables_eq]
  simp [List.nodup_cons, argc_ne_argv, argc_ne_res, argc_ne_ret,
    argv_ne_res, argv_ne_ret, res_ne_ret]

end CertiLean.EmitC.GeneratedMainSimulation
