/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.Entry

/-!
# The process-entry adapter for generated `main`

Resources that connect the verified zero-argument process adapter to generated `main`.
`GeneratedMainInternalExecutionResources` links an actual CompCert internal call of the
selected `main` to the execution of its checked-Clight body, with the function entry
built from the concrete memory laws, and provides its traces and steps.
`wrapperCallContinuation` is the continuation the adapter installs while `main` runs.

`CompCertV318ProcessEntryLaws` records the CompCert 3.18 computations the standard-entry
wrapper relies on: structural function classification, identity signed 32-bit casts, the
LP64 null `char **`, and freeing the empty wrapper environment. `AdapterInvocationLaws`
holds the three that invoke `main`: `classifyMainType`, `signedZeroCast` and
`argvZeroCast`. `AdaptedProgramExecutionResources` replaces the adapter's opaque
whole-call premise with the exact `function_entry1` allocation and parameter binding,
the derivation of the generated-main body, and the return transition.
`standardWholeProgramExecution` concludes that the adapted program reaches CompCert's
standard final state.
-/

namespace LeanCodegen.EmitC.GeneratedMainSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Function-entry resources connecting an actual CompCert internal call of the
selected generated `main` to its complete checked-Clight body execution. The
entry itself is constructed from the concrete memory laws rather than
supplied as an independent witness.
-/
structure GeneratedMainInternalExecutionResources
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
    (allocator : ClightSemantics.LocalAllocator model)
    (continuation : ClightSemantics.Continuation model)
    (argvValue : model.Value)
    (initialMemory : model.Memory) where
  sourceIdentifiersInjective :
    context.SourceIdentifiersInjective
  memoryLaws :
    ClightSemantics.FunctionEntry1MemoryLaws model allocator
  body :
    let functionEntry :=
      GeneratedMainFunctionEntryResources.ofMemoryLaws
        data model allocator argvValue initialMemory
        sourceIdentifiersInjective memoryLaws
    GeneratedMainBodyExecutionResources data model
        (ClightSemantics.functionEntry1 model allocator)
        continuation functionEntry.allocationResources.locals
        (ClightSemantics.createUndefinedTemps model
          occurrence.loweredFunction.function.temporaries)
        functionEntry.entryMemory

/-- The function-entry resources of generated `main`, built by `GeneratedMainFunctionEntryResources.ofMemoryLaws` from
the recorded source-identifier injectivity and `function_entry1` memory laws. -/
noncomputable def GeneratedMainInternalExecutionResources.functionEntry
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
    {allocator : ClightSemantics.LocalAllocator model}
    {continuation : ClightSemantics.Continuation model}
    {argvValue : model.Value}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainInternalExecutionResources data model allocator
        continuation argvValue initialMemory) :
    GeneratedMainFunctionEntryResources data model allocator
      argvValue initialMemory :=
  GeneratedMainFunctionEntryResources.ofMemoryLaws
    data model allocator argvValue initialMemory
    resources.sourceIdentifiersInjective resources.memoryLaws

/-- The traces of the internal call of generated `main`: one empty trace for the function-entry step followed by the
body traces. -/
noncomputable def GeneratedMainInternalExecutionResources.traces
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
    {allocator : ClightSemantics.LocalAllocator model}
    {continuation : ClightSemantics.Continuation model}
    {argvValue : model.Value}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainInternalExecutionResources data model allocator
        continuation argvValue initialMemory) :
    List model.Trace :=
  model.emptyTrace :: resources.body.traces

/-- Under `functionEntry1`, the internal call of generated `main` with arguments `intValue 0` and `argvValue` steps
through `resources.traces` to the state returning the body's returned value and final memory to the caller
continuation. -/
theorem GeneratedMainInternalExecutionResources.steps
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
    {allocator : ClightSemantics.LocalAllocator model}
    {continuation : ClightSemantics.Continuation model}
    {argvValue : model.Value}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainInternalExecutionResources data model allocator
        continuation argvValue initialMemory) :
    ClightSemantics.Steps model
      (ClightSemantics.functionEntry1 model allocator)
      (.calling
        (.internal occurrence.loweredFunction.function)
        [model.intValue 0, argvValue] continuation initialMemory)
      resources.traces
      (.returning resources.body.suffix.returnResult.returnedValue
        continuation.callContinuation
        resources.body.suffix.returnResult.finalMemory) := by
  exact ClightSemantics.Steps.internal_function
    occurrence.loweredFunction.function [model.intValue 0, argvValue]
    continuation initialMemory resources.functionEntry.entryMemory
    resources.functionEntry.allocationResources.locals
    (ClightSemantics.createUndefinedTemps model
      occurrence.loweredFunction.function.temporaries)
    resources.body.traces
    (.returning resources.body.suffix.returnResult.returnedValue
      continuation.callContinuation
      resources.body.suffix.returnResult.finalMemory)
    resources.functionEntry.entry resources.body.steps

/--
The exact continuation installed by the verified zero-argument adapter while
the selected generated `main` is running.
-/
def wrapperCallContinuation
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
    (adapter : EntryAdapter.Certificate executable)
    (model : ClightSemantics.Model) :
    ClightSemantics.Continuation model :=
  .call (some adapter.resultIdentifier)
    adapter.wrapper
    (ClightSemantics.emptyLocalEnvironment model)
    (ClightSemantics.createUndefinedTemps model
      adapter.wrapper.temporaries)
    (.sequence
      (.return
        (some
          (.tempVariable adapter.resultIdentifier
            EntryAdapter.signedIntType)))
      .stop)

/--
The exact CompCert 3.18 computations used by the standard-entry wrapper.

The corresponding Rocq theorem is `lean_process_entry_laws_checked`: function classification is
structural, signed 32-bit same-type casts are identity, LP64 converts integer
zero to the `Vlong` null representation for `char **`, and freeing the empty
wrapper-local environment leaves memory unchanged.
-/
structure CompCertV318ProcessEntryLaws
    (model : ClightSemantics.Model) : Prop where
  classifyGeneratedMain :
    ∀ (charSignedness : Surface.Signedness),
      model.classifyFunction
          (.function [
              EntryAdapter.signedIntType,
              GeneratedMain.argumentVectorType charSignedness
            ]
            EntryAdapter.signedIntType
            Clight.defaultCallingConvention) =
        some
          ([
              EntryAdapter.signedIntType,
              GeneratedMain.argumentVectorType charSignedness
            ],
            EntryAdapter.signedIntType,
            Clight.defaultCallingConvention)
  signedIntSameTypeCast :
    ∀ (bits : UInt32) (memory : model.Memory),
      model.cast (model.intValue bits)
          EntryAdapter.signedIntType EntryAdapter.signedIntType
          memory =
        some (model.intValue bits)
  argvZeroCast :
    ∀ (charSignedness : Surface.Signedness)
      (memory : model.Memory),
      model.cast (model.intValue 0)
          EntryAdapter.signedIntType
          (GeneratedMain.argumentVectorType charSignedness)
          memory =
        some (model.longValue 0)
  wrapperBlocksEmpty :
    model.blocksOfLocals
        (ClightSemantics.emptyLocalEnvironment model) = []
  freeEmptyWrapperLocals :
    ∀ (memory : model.Memory),
      model.freeLocals
          (model.blocksOfLocals
            (ClightSemantics.emptyLocalEnvironment model))
          memory memory

/--
The three concrete CompCert computations needed to invoke generated `main`
from the verified process adapter.

The generated function type and the two argument expressions are fixed by the
checked lowering certificate. `classifyMainType`, `signedZeroCast`, and
`argvZeroCast` are therefore the complete remaining model-specific boundary.
-/
structure AdapterInvocationLaws
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (initialMemory : model.Memory) where
  argvValue : model.Value
  classifyMainType :
    model.classifyFunction
        (.function [
            EntryAdapter.signedIntType,
            GeneratedMain.argumentVectorType
              context.target.charSignedness
          ]
          EntryAdapter.signedIntType
          Clight.defaultCallingConvention) =
      some
        ([
            EntryAdapter.signedIntType,
            GeneratedMain.argumentVectorType
              context.target.charSignedness
          ],
          EntryAdapter.signedIntType,
          Clight.defaultCallingConvention)
  signedZeroCast :
    model.cast (model.intValue 0)
        EntryAdapter.signedIntType EntryAdapter.signedIntType
        initialMemory =
      some (model.intValue 0)
  argvZeroCast :
    model.cast (model.intValue 0)
        EntryAdapter.signedIntType
        (GeneratedMain.argumentVectorType
          context.target.charSignedness)
        initialMemory =
      some argvValue

/-- The `AdapterInvocationLaws` at `initialMemory` obtained from the CompCert 3.18 process-entry laws, with
`longValue 0` as the `argv` value. -/
def CompCertV318ProcessEntryLaws.invocation
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    (laws : CompCertV318ProcessEntryLaws model)
    (initialMemory : model.Memory) :
    AdapterInvocationLaws context model initialMemory where
  argvValue := model.longValue 0
  classifyMainType :=
    laws.classifyGeneratedMain context.target.charSignedness
  signedZeroCast :=
    laws.signedIntSameTypeCast 0 initialMemory
  argvZeroCast :=
    laws.argvZeroCast context.target.charSignedness initialMemory

/-- The argument values passed to generated `main`: `intValue 0` for `argc` followed by `laws.argvValue` for `argv`. -/
def AdapterInvocationLaws.argumentValues
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {initialMemory : model.Memory}
    (laws : AdapterInvocationLaws context model initialMemory) :
    List model.Value :=
  [model.intValue 0, laws.argvValue]

/-- `model.classifyFunction` classifies the function type of generated `main` as its parameter types, return type and
calling convention. -/
theorem AdapterInvocationLaws.classifyMain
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {model : ClightSemantics.Model}
    {initialMemory : model.Memory}
    (laws : AdapterInvocationLaws context model initialMemory) :
    model.classifyFunction
        (ClightSemantics.functionType
          adapter.occurrence.loweredFunction.function) =
      some
        (adapter.occurrence.loweredFunction.function.parameters.map
          Prod.snd,
        adapter.occurrence.loweredFunction.function.returnType,
        adapter.occurrence.loweredFunction.function.callingConvention) := by
  rw [certificate.functionType, certificate.parameterTypes,
    certificate.returnType, certificate.callingConvention]
  exact laws.classifyMainType

/-- The wrapper's `EntryAdapter.callArguments` evaluate, in the empty local environment and the wrapper's undefined
temporaries at `initialMemory`, to `laws.argumentValues` at the parameter types of generated `main`. -/
theorem AdapterInvocationLaws.evaluateArguments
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {model : ClightSemantics.Model}
    {initialMemory : model.Memory}
    (laws : AdapterInvocationLaws context model initialMemory) :
    ClightSemantics.EvalExprList model
      (ClightSemantics.emptyLocalEnvironment model)
      (ClightSemantics.createUndefinedTemps model
        adapter.wrapper.temporaries)
      initialMemory EntryAdapter.callArguments
        (adapter.occurrence.loweredFunction.function.parameters.map
          Prod.snd)
        laws.argumentValues :=
  certificate.evaluateWrapperArguments
    (ClightSemantics.emptyLocalEnvironment model)
    (ClightSemantics.createUndefinedTemps model
      adapter.wrapper.temporaries)
    initialMemory laws.argvValue laws.signedZeroCast laws.argvZeroCast

/--
Concrete resources that replace the process adapter's broad generated-entry
execution premise. They retain the exact `function_entry1` allocation and
parameter binding, the complete generated-main body derivation, and the one
CompCert return-to-caller transition.
-/
structure AdaptedProgramExecutionResources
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
    (adapter : EntryAdapter.Certificate executable)
    (certificate : GeneratedMain.Certificate adapter.occurrence)
    (data : InitializationPrefixLoweringData certificate)
    (model : ClightSemantics.Model)
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory) where
  initialMemory_eq :
    model.initialMemory adapter.program = some initialMemory
  globalLaws :
    LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
      model adapter.program
  runtimeDeclarationSeparation :
    Program.ExecutableRuntimeDeclarationSeparation executable
  functionClassification :
    CompCertV318FunctionClassificationLaws model
  processEntryLaws : CompCertV318ProcessEntryLaws model
  parameterLaws :
    CompCertV318GeneratedMainParameterLaws model allocator
  internalExecution :
    GeneratedMainInternalExecutionResources data model allocator
      (wrapperCallContinuation adapter model)
      (model.longValue 0) initialMemory
  resultBits : UInt32
  returnedValue_eq :
    internalExecution.body.suffix.returnResult.returnedValue =
      model.intValue resultBits

/-- The adapter invocation laws obtained from the recorded CompCert process-entry laws at `initialMemory`. -/
def AdaptedProgramExecutionResources.invocationLaws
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      AdaptedProgramExecutionResources adapter certificate data model
        allocator initialMemory) :
    AdapterInvocationLaws context model initialMemory :=
  resources.processEntryLaws.invocation initialMemory

/-- The traces of the whole call of generated `main`: the internal-execution traces followed by one empty trace for the
return to the wrapper. -/
noncomputable def AdaptedProgramExecutionResources.mainTraces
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      AdaptedProgramExecutionResources adapter certificate data model
        allocator initialMemory) :
    List model.Trace :=
  resources.internalExecution.traces ++ [model.emptyTrace]

/-- Under `functionEntry1`, the call of generated `main` with `invocationLaws.argumentValues` steps through `mainTraces`
to the wrapper executing `skip` before returning its result temporary, which now holds `intValue resultBits`, in the
body's final memory. -/
theorem AdaptedProgramExecutionResources.executeMain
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      AdaptedProgramExecutionResources adapter certificate data model
        allocator initialMemory) :
    ClightSemantics.Steps model
      (ClightSemantics.functionEntry1 model allocator)
      (.calling
        (.internal adapter.occurrence.loweredFunction.function)
        resources.invocationLaws.argumentValues
        (wrapperCallContinuation adapter model)
        initialMemory)
      resources.mainTraces
      (.executing adapter.wrapper .skip
        (.sequence
          (.return
            (some
              (.tempVariable adapter.resultIdentifier
                EntryAdapter.signedIntType)))
          .stop)
        (ClightSemantics.emptyLocalEnvironment model)
        ((ClightSemantics.createUndefinedTemps model
            adapter.wrapper.temporaries).set
          adapter.resultIdentifier
          (model.intValue resources.resultBits))
        resources.internalExecution.body.suffix.returnResult.finalMemory) := by
  have internal := resources.internalExecution.steps
  rw [resources.returnedValue_eq] at internal
  have returned :=
    internal.trans
      (.cons ClightSemantics.Step.returnState
        (.refl
          (.executing adapter.wrapper .skip
            (.sequence
              (.return
                (some
                  (.tempVariable adapter.resultIdentifier
                    EntryAdapter.signedIntType)))
              .stop)
            (ClightSemantics.emptyLocalEnvironment model)
            ((ClightSemantics.createUndefinedTemps model
                adapter.wrapper.temporaries).set
              adapter.resultIdentifier
              (model.intValue resources.resultBits))
            resources.internalExecution.body.suffix.returnResult.finalMemory)))
  simpa [AdaptedProgramExecutionResources.mainTraces,
    AdaptedProgramExecutionResources.invocationLaws,
    CompCertV318ProcessEntryLaws.invocation,
    AdapterInvocationLaws.argumentValues,
    wrapperCallContinuation, ClightSemantics.setOptionalTemp] using returned

/-- The `EntryAdapter.ExecutionResources` of the process adapter built from these concrete resources, with `executeMain`
as the generated-entry execution. -/
noncomputable def AdaptedProgramExecutionResources.toEntryAdapter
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      AdaptedProgramExecutionResources adapter certificate data model
        allocator initialMemory) :
    EntryAdapter.ExecutionResources adapter allocator initialMemory where
  initialMemory_eq := resources.initialMemory_eq
  globalLaws := resources.globalLaws.atMemory initialMemory
  argumentValues := resources.invocationLaws.argumentValues
  classifyMain :=
    AdapterInvocationLaws.classifyMain
      (certificate := certificate) resources.invocationLaws
  evaluateArguments :=
    AdapterInvocationLaws.evaluateArguments
      (certificate := certificate) resources.invocationLaws
  resultBits := resources.resultBits
  mainMemory :=
    resources.internalExecution.body.suffix.returnResult.finalMemory
  mainTraces := resources.mainTraces
  executeMain := resources.executeMain
  returnCast :=
    resources.processEntryLaws.signedIntSameTypeCast
      resources.resultBits
      resources.internalExecution.body.suffix.returnResult.finalMemory
  finalMemory :=
    resources.internalExecution.body.suffix.returnResult.finalMemory
  freeWrapperLocals :=
    resources.processEntryLaws.freeEmptyWrapperLocals
      resources.internalExecution.body.suffix.returnResult.finalMemory

/--
The adapted program now reaches CompCert's standard final state through the
proved generated-main lowering and body execution, rather than through an
opaque whole-call premise.
-/
theorem AdaptedProgramExecutionResources.standardWholeProgramExecution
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      AdaptedProgramExecutionResources adapter certificate data model
        allocator initialMemory) :
    ∃ initialState finalState traces,
      ClightSemantics.InitialState model adapter.program initialState ∧
      ClightSemantics.Steps model
        (ClightSemantics.functionEntry1 model allocator)
        initialState traces finalState ∧
      ClightSemantics.FinalState model finalState resources.resultBits :=
  by
    simpa [AdaptedProgramExecutionResources.toEntryAdapter] using
      adapter.standardWholeProgramExecution allocator initialMemory
        resources.toEntryAdapter

end LeanCodegen.EmitC.GeneratedMainSimulation
