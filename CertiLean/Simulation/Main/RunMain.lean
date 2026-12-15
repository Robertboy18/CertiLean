/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Extern
import CertiLean.Simulation.Main.Entry

/-!
# `lean_run_main`

The `lean_run_main` statement of generated `main` and the execution boundary of the
generated `run_main` callback.
-/

/-!
## Execution boundary for generated `run_main`

The generated process entry passes the address of its exact internal
`run_main` function to the external runtime function `lean_run_main`.
CompCert's Clight semantics treats that runtime call atomically, while the
callback itself is an ordinary internal Clight execution.

This module keeps both facts visible. A callback certificate proves execution
of the selected generated `run_main` occurrence. A runtime refinement law
then turns that certificate into the exact external-call fact consumed by
generated `main`. The callback result is preserved exactly. A separate
post-callback memory relation records runtime administration performed around
the callback, including thread finalization.
-/

namespace CertiLean.EmitC.RunMainCallbackExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The Clight parameter types of `lean_run_main`: the `run_main` function pointer, `signed int` and `char **`. -/
def argumentTypes
    (context : ToClight.Context) :
    List Clight.CType :=
  [GeneratedMainSimulation.runMainPointerType
      context context.target.charSignedness,
    EntryAdapter.signedIntType,
    GeneratedMain.argumentVectorType context.target.charSignedness]

/-- The header fundef of `lean_run_main` has the function type `lean_object * (argumentTypes context)` with the default
calling convention. -/
theorem fundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType
        (RuntimeHeaderClight.externalFundef context (RunMainHeaderClight.spec context)) =
      .function (argumentTypes context) (GeneratedMain.objectPointerType context)
        Clight.defaultCallingConvention := by
  rfl

/-- The Clight function designator of `lean_run_main` at the identifier fixed by the header-boundary certificate. -/
def functionExpression
    (context : ToClight.Context)
    {header : Program.HeaderBoundary}
    (certificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header) :
    Clight.Expr :=
  GeneratedMainSimulation.leanRunMainFunction
    context context.target.charSignedness certificate.identifier

/-- The Clight expression `&run_main` for the adapter's selected `run_main` occurrence. -/
def callbackExpression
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
    (adapter : EntryAdapter.Certificate executable) :
    Clight.Expr :=
  GeneratedMainSimulation.runMainPointerExpression
    context context.target.charSignedness
    adapter.runMainOccurrence.identifier

/--
The exact external `lean_run_main` declaration resolved in the adapted
whole-program environment.
-/
structure ResolvedTarget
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
    (headerCertificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory headerCertificate.identifier (argumentTypes context)
      (GeneratedMain.objectPointerType context) Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef context (RunMainHeaderClight.spec context)

/-- Resolve the exact runtime target through the adapted program. -/
noncomputable def resolvedTarget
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
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (adapter : EntryAdapter.Certificate executable)
    (headerCertificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model adapter.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent :
      locals headerCertificate.identifier = none) :
    ResolvedTarget adapter headerCertificate model locals temps memory := by
  let resolution :=
    adapter.headerFunctionResolution globalLaws headerCertificate.member
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (fundef_type context)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Execution of the exact selected internal callback on the two values supplied
by `lean_run_main`.
-/
structure CallbackExecution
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
    {model : ClightSemantics.Model}
    (adapter : EntryAdapter.Certificate executable)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (argcValue argvValue : model.Value)
    (initialMemory : model.Memory) : Type where
  globalLaws :
    LeanObjectTagClight.ProgramGlobalEnvironmentLaws
      model adapter.program initialMemory
  traces : List model.Trace
  resultValue : model.Value
  callbackMemory : model.Memory
  steps :
    ClightSemantics.Steps model functionEntry
      (.calling
        (.internal
          adapter.runMainOccurrence.loweredFunction.function)
        [argcValue, argvValue] .stop initialMemory)
      traces
      (.returning resultValue .stop callbackMemory)

/-- The resolution of the selected `run_main` identifier to its internal Clight definition, obtained from the
execution's global-environment laws. -/
noncomputable def CallbackExecution.resolution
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    (execution :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory) :
    LeanObjectTagClight.InternalDefinitionResolution model
      adapter.runMainOccurrence.identifier
      adapter.runMainOccurrence.loweredFunction.function :=
  adapter.runMainResolution execution.globalLaws

/-- The pointer value of the selected `run_main` callback: its resolved block at offset zero. -/
noncomputable def CallbackExecution.pointerValue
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    (execution :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory) :
    model.Value :=
  model.pointerValue execution.resolution.block model.zeroOffset

/-- The generated address expression denotes the selected callback block. -/
theorem CallbackExecution.evaluatePointer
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    (execution :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (localAbsent :
      locals adapter.runMainOccurrence.identifier = none) :
    ClightSemantics.EvalExpr model locals temps initialMemory
      (callbackExpression adapter) execution.pointerValue := by
  exact .addressOf (.global localAbsent execution.resolution.symbol)

/--
Evaluation and canonical casts for the exact three arguments passed by
generated `main` to `lean_run_main`.
-/
structure ArgumentExecution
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    (callback :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (argcIdentifier argvIdentifier : Clight.Ident) : Type where
  callbackLocalAbsent :
    locals adapter.runMainOccurrence.identifier = none
  argcBlock : model.Block
  argvBlock : model.Block
  argcLookup :
    locals argcIdentifier =
      some (argcBlock, EntryAdapter.signedIntType)
  argvLookup :
    locals argvIdentifier =
      some
        (argvBlock,
          GeneratedMain.argumentVectorType
            context.target.charSignedness)
  argcDereference :
    model.dereference EntryAdapter.signedIntType initialMemory
      argcBlock model.zeroOffset model.fullBitfield argcValue
  argvDereference :
    model.dereference
      (GeneratedMain.argumentVectorType context.target.charSignedness)
      initialMemory argvBlock model.zeroOffset model.fullBitfield
      argvValue
  callbackCasted :
    ClightSemantics.CastedValue model
      (GeneratedMainSimulation.runMainPointerType
        context context.target.charSignedness)
      callback.pointerValue
  argcCasted :
    ClightSemantics.CastedValue model EntryAdapter.signedIntType
      argcValue
  argvCasted :
    ClightSemantics.CastedValue model
      (GeneratedMain.argumentVectorType context.target.charSignedness)
      argvValue

/-- The argument certificate supplies the complete Clight argument derivation. -/
theorem ArgumentExecution.evaluate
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    {callback :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {argcIdentifier argvIdentifier : Clight.Ident}
    (execution :
      ArgumentExecution callback locals temps argcIdentifier
        argvIdentifier) :
    ClightSemantics.EvalExprList model locals temps initialMemory
      [
        callbackExpression adapter,
        GeneratedMain.argcExpression argcIdentifier,
        GeneratedMain.argvExpression context.target.charSignedness
          argvIdentifier
      ]
      (argumentTypes context)
      [callback.pointerValue, argcValue, argvValue] := by
  exact
    .cons
      (callback.evaluatePointer locals temps
        execution.callbackLocalAbsent)
      (execution.callbackCasted.cast initialMemory) <|
    .cons
      (.lvalue (.local execution.argcLookup)
        execution.argcDereference)
      (execution.argcCasted.cast initialMemory) <|
    .cons
      (.lvalue (.local execution.argvLookup)
        execution.argvDereference)
      (execution.argvCasted.cast initialMemory) <|
    .nil

/--
The two generated process arguments remain readable at the run-main call from
their actual defining memories.

`argc` is initialized by function entry. `argv` is subsequently overwritten
by the result of `lean_setup_args`, so its preservation chain starts only
after that assignment.
-/
structure GeneratedMainArgumentPreservation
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (setupAssignmentMemory memory : model.Memory) : Prop where
  argc :
    ClightSemantics.DereferencePreservation model
      EntryAdapter.signedIntType
      resources.allocationResources.argcBlock model.zeroOffset
      model.fullBitfield resources.entryMemory memory
  argv :
    ClightSemantics.DereferencePreservation model
      (GeneratedMain.argumentVectorType context.target.charSignedness)
      resources.allocationResources.argvBlock model.zeroOffset
      model.fullBitfield setupAssignmentMemory memory

/--
The exact values readable from generated `main`'s two process-argument locals
at the `lean_run_main` call.
-/
structure GeneratedMainArgumentReadiness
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (argvValue : model.Value)
    (memory : model.Memory) : Prop where
  argcDereference :
    model.dereference EntryAdapter.signedIntType memory
      resources.allocationResources.argcBlock model.zeroOffset
      model.fullBitfield (model.intValue 0)
  argvDereference :
    model.dereference
      (GeneratedMain.argumentVectorType context.target.charSignedness)
      memory resources.allocationResources.argvBlock model.zeroOffset
      model.fullBitfield argvValue
  argcCasted :
    ClightSemantics.CastedValue model EntryAdapter.signedIntType
      (model.intValue 0)
  argvCasted :
    ClightSemantics.CastedValue model
      (GeneratedMain.argumentVectorType context.target.charSignedness)
      argvValue

/--
Read back the value stored by `argv = lean_setup_args(argc, argv)` and carry
both generated-main arguments to the later run-main call.
-/
theorem GeneratedMainArgumentReadiness.ofSetupAssignment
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory setupCallMemory setupAssignmentMemory memory :
      model.Memory}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    {argvValue : model.Value}
    (argvCasted :
      ClightSemantics.CastedValue model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        argvValue)
    (assignArgv :
      model.assign
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        setupCallMemory resources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield argvValue
        setupAssignmentMemory)
    (preservation :
      GeneratedMainArgumentPreservation resources setupAssignmentMemory
        memory) :
    GeneratedMainArgumentReadiness resources argvValue memory := by
  have entry := resources.entry
  have blocksInjective :
      resources.allocationResources.locals.BlocksInjective :=
    parameterLaws.entryLocalBlocksInjective entry
  have argcMember :
      ClightSemantics.ParameterValueMember
        data.argcIdentifier EntryAdapter.signedIntType
        (model.intValue 0)
        adapter.occurrence.loweredFunction.function.parameters
        [model.intValue 0, model.longValue 0] := by
    rw [data.functionParameters_eq]
    exact .head _ _
  obtain ⟨argcBlock, argcLookup, argcDereference⟩ :=
    entry.parameterDereference parameterLaws.assignmentSeparation
      blocksInjective argcMember
      parameterLaws.signedZeroAssignmentReadback
  have argcBlock_eq :
      argcBlock = resources.allocationResources.argcBlock := by
    have pair_eq :=
      Option.some.inj
        (argcLookup.symm.trans
          resources.allocationResources.argcLookup)
    exact congrArg Prod.fst pair_eq
  subst argcBlock
  have argvByValue :
      ClightSemantics.ByValueType
        (GeneratedMain.argumentVectorType
          context.target.charSignedness) := by
    change
      ClightSemantics.ByValueType
        (.pointer
          (ToClight.pointerType
            (ToClight.charType context.target.charSignedness))
          Clight.noAttr)
    exact .pointer _ _
  have argvDereferenceAtAssignment :
      model.dereference
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        setupAssignmentMemory resources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield argvValue :=
    assignmentLaws.byValueReadback argvByValue argvCasted assignArgv
  exact {
    argcDereference := preservation.argc argcDereference
    argvDereference := preservation.argv argvDereferenceAtAssignment
    argcCasted := parameterLaws.signedZeroCasted
    argvCasted
  }

/--
Derive generated-main argument readiness directly from the exact four-call
initialization-prefix execution. The value indexed here is the converted value
actually stored into the `argv` local by the setup call's assignment.
-/
theorem GeneratedMainArgumentReadiness.ofInitializationPrefix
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory memory : model.Memory}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    (initialization :
      GeneratedMainSimulation.InitializationPrefixExecutionResources data
        model functionEntry adapter.occurrence.loweredFunction.function
        continuation resources.allocationResources.locals initialTemps
        resources.entryMemory)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    (preservation :
      GeneratedMainArgumentPreservation resources
        initialization.setupAssignmentMemory memory) :
    GeneratedMainArgumentReadiness resources
      initialization.setup.convertedValue
      memory := by
  have argvCasted :
      ClightSemantics.CastedValue model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        initialization.setup.convertedValue := by
    simpa [GeneratedMain.argvExpression, Clight.Expr.typeOf] using
      (assignmentLaws.castedAfterCast initialization.setup.castResult)
  have assignArgv :
      model.assign
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        initialization.setupCallMemory
        resources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        initialization.setup.convertedValue
        initialization.setupAssignmentMemory := by
    obtain ⟨block_eq, offset_eq, bitfield_eq⟩ :=
      initialization.setup.evaluateLeft.variable_location_of_local
        resources.allocationResources.argvLookup
    simpa [GeneratedMain.argvExpression, Clight.Expr.typeOf, block_eq,
      offset_eq, bitfield_eq] using initialization.setup.assignResult
  exact
    .ofSetupAssignment resources parameterLaws assignmentLaws argvCasted
      assignArgv preservation

/--
Recover the exact generated-main argument evaluation from the values readable
at the run-main call.
-/
theorem ArgumentExecution.ofGeneratedMain_nonempty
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory memory : model.Memory}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (pointerLaws : ClightSemantics.PointerMemoryLaws model)
    {argvValue : model.Value}
    (readiness :
      GeneratedMainArgumentReadiness resources argvValue memory)
    {functionEntry : ClightSemantics.FunctionEntry model}
    (callback :
      CallbackExecution adapter functionEntry (model.intValue 0)
        argvValue memory)
    (temps : ClightSemantics.TempEnvironment model) :
    Nonempty
      (ArgumentExecution callback resources.allocationResources.locals temps
        data.argcIdentifier data.argvIdentifier) := by
  exact ⟨{
    callbackLocalAbsent :=
      resources.allocationResources.localAbsentOfSourceName
        adapter.runMainOccurrence.identifierLookup
        (by decide) (by decide) (by decide) (by decide)
    argcBlock := resources.allocationResources.argcBlock
    argvBlock := resources.allocationResources.argvBlock
    argcLookup := resources.allocationResources.argcLookup
    argvLookup := resources.allocationResources.argvLookup
    argcDereference := readiness.argcDereference
    argvDereference := readiness.argvDereference
    callbackCasted := by
      simpa [CallbackExecution.pointerValue,
        GeneratedMainSimulation.runMainPointerType,
        ToClight.pointerType] using
        (pointerLaws.pointerCasted
          (GeneratedMainSimulation.runMainFunctionType
            context context.target.charSignedness)
          Clight.noAttr callback.resolution.block model.zeroOffset)
    argcCasted := readiness.argcCasted
    argvCasted := readiness.argvCasted
  }⟩

/--
Administrative memory relation after the callback has returned. The pinned
runtime preserves the callback's returned object exactly, while thread
finalization and related runtime work are recorded by this relation.
-/
abbrev PostCallbackMemoryRelation
    (model : ClightSemantics.Model) :=
  model.Memory → model.Memory → Prop

/-- One external execution obtained from the runtime refinement law. -/
structure ExternalExecution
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    (postCallback : PostCallbackMemoryRelation model)
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    (callback :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory) : Type where
  trace : model.Trace
  finalMemory : model.Memory
  externalCall :
    model.externalCall (RunMainHeaderClight.external context)
      [callback.pointerValue, argcValue, argvValue]
      initialMemory trace callback.resultValue finalMemory
  postCallbackMemory :
    postCallback callback.callbackMemory finalMemory

/--
Runtime adequacy for the pinned `lean_run_main` implementation.

For every proved execution of the exact callback, the external Clight call
returns the same object. Its final memory is connected to the callback memory
by the explicit administrative relation.
-/
structure RefinementLaw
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
    {model : ClightSemantics.Model}
    (adapter : EntryAdapter.Certificate executable)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (postCallback : PostCallbackMemoryRelation model) : Type where
  runMain :
    ∀ {argcValue argvValue initialMemory}
        (callback :
          CallbackExecution adapter functionEntry argcValue argvValue
            initialMemory),
      ExternalExecution postCallback callback

/--
The runtime refinement supplies the exact two Clight transitions of an
external callback call followed by return to its caller.
-/
theorem ExternalExecution.calleeSteps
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {postCallback : PostCallbackMemoryRelation model}
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    {callback :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory}
    (execution : ExternalExecution postCallback callback)
    (result : Clight.Ident)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (RuntimeHeaderClight.externalFundef context (RunMainHeaderClight.spec context))
        [callback.pointerValue, argcValue, argvValue]
        (.call (some result) caller locals temps continuation)
        initialMemory)
      [execution.trace, model.emptyTrace]
      (.executing caller .skip continuation locals
        (temps.set result callback.resultValue)
        execution.finalMemory) := by
  rw [RunMainHeaderClight.fundef_eq_external]
  clight_steps [execution.externalCall]

/--
Turn the callback refinement into the exact non-void call-and-assignment
resource consumed by generated `main`.
-/
noncomputable def ExternalExecution.assignmentResources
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
    {model : ClightSemantics.Model}
    {adapter : EntryAdapter.Certificate executable}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {postCallback : PostCallbackMemoryRelation model}
    {argcValue argvValue : model.Value}
    {initialMemory : model.Memory}
    {callback :
      CallbackExecution adapter functionEntry argcValue argvValue
        initialMemory}
    (execution : ExternalExecution postCallback callback)
    (headerCertificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {argcIdentifier argvIdentifier result : Clight.Ident}
    (arguments :
      ArgumentExecution callback locals temps argcIdentifier
        argvIdentifier)
    (targetLocalAbsent :
      locals headerCertificate.identifier = none)
    {finalMemory : model.Memory}
    {left : Clight.Expr}
    (castResult :
      model.cast callback.resultValue (GeneratedMain.objectPointerType context) left.typeOf
        execution.finalMemory =
      some callback.resultValue)
    (block : model.Block)
    (offset : model.Offset)
    (bitfield : model.Bitfield)
    (evaluateLeft :
      ClightSemantics.EvalLValue model locals
        (temps.set result callback.resultValue)
        execution.finalMemory left block offset bitfield)
    (assignResult :
      model.assign left.typeOf execution.finalMemory block offset
        bitfield callback.resultValue finalMemory) :
    GeneratedMainSimulation.ResolvedCallAssignmentResources model
      functionEntry caller continuation locals temps initialMemory
      execution.finalMemory finalMemory result
      (functionExpression context headerCertificate)
      [
        callbackExpression adapter,
        GeneratedMain.argcExpression argcIdentifier,
        GeneratedMain.argvExpression context.target.charSignedness
          argvIdentifier
      ]
      (argumentTypes context) (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention left := by
  let target :=
    resolvedTarget (temps := temps) adapter headerCertificate
      callback.globalLaws classification targetLocalAbsent
  apply
    GeneratedMainSimulation.ResolvedCallAssignmentResources.ofGlobalTarget
      target.target callback.resultValue callback.resultValue
      [callback.pointerValue, argcValue, argvValue]
      [execution.trace, model.emptyTrace] block offset bitfield
      arguments.evaluate
  · rw [target.calledFunction_eq]
    exact
      execution.calleeSteps result caller locals temps
        (.sequence
          (.assign left (.tempVariable result (GeneratedMain.objectPointerType context)))
          continuation)
  · exact evaluateLeft
  · exact castResult
  · exact assignResult

end CertiLean.EmitC.RunMainCallbackExecution

/-!
## `lean_run_main` statement in generated `main`

This module specializes the callback/runtime boundary to the exact checked
Clight statement emitted in generated `main`. It derives the three argument
evaluations from the generated function-entry allocation, the exact
post-`lean_setup_args` assignment, and explicit preservation of the `argc` and
`argv` stack locations.
-/

namespace CertiLean.EmitC.GeneratedMainRunMainExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

open RunMainCallbackExecution

/--
The exact call-and-assignment resource retains the callback value both as the
callee result and as the value converted for storage in generated `res`.
-/
structure ResultAgreement
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {left : Clight.Expr}
    (resources :
      GeneratedMainSimulation.ResolvedCallAssignmentResources model
        functionEntry caller continuation locals temps initialMemory
        callMemory finalMemory result functionExpression arguments
        argumentTypes resultType convention left)
    (expected : model.Value) : Prop where
  resultValue_eq : resources.resultValue = expected
  convertedValue_eq : resources.convertedValue = expected

/--
The exact identifiers recovered independently from generated-main lowering,
the selected callback occurrence, and the runtime header agree.
-/
structure IdentifierAgreement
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (headerCertificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header) :
    Prop where
  result :
    successEq.resultIdentifier = data.resultIdentifier
  argc :
    successEq.argcIdentifier = data.argcIdentifier
  argv :
    successEq.argvIdentifier = data.argvIdentifier
  callback :
    successEq.runMainIdentifier =
      adapter.runMainOccurrence.identifier
  runtimeFunction :
    successEq.runMainFunctionIdentifier =
      headerCertificate.identifier

/-- Identifier agreement follows from injectivity of successful lookup. -/
theorem IdentifierAgreement.ofCertificates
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (headerCertificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header) :
    IdentifierAgreement successEq headerCertificate := by
  have headerLookup :
      context.identifier "lean_run_main" =
        some headerCertificate.identifier := by
    simpa [RunMainHeaderClight.spec, RunMainHeaderClight.name] using
      headerCertificate.identifier_eq
  exact {
    result :=
      Option.some.inj
        (successEq.resultIdentifier_eq.symm.trans
          data.resultIdentifier_eq)
    argc :=
      Option.some.inj
        (successEq.argcIdentifier_eq.symm.trans
          data.argcIdentifier_eq)
    argv :=
      Option.some.inj
        (successEq.argvIdentifier_eq.symm.trans
          data.argvIdentifier_eq)
    callback :=
      Option.some.inj
        (successEq.runMainIdentifier_eq.symm.trans
          adapter.runMainOccurrence.identifierLookup)
    runtimeFunction :=
      Option.some.inj
        (successEq.runMainFunctionIdentifier_eq.symm.trans
          headerLookup)
  }

/--
Construct the exact call-and-assignment resource for
`res = lean_run_main(&run_main, argc, argv)`.

The setup-result store is recovered from the exact initialization-prefix
execution. Only the final store to `res`, callback execution, runtime
refinement, and the two argument-location preservation chains remain as
semantic inputs beyond that prefix.
-/
theorem assignmentWithResultResources_nonempty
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory callMemory finalMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    (pointerLaws : ClightSemantics.PointerMemoryLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initializationContinuation :
      ClightSemantics.Continuation model}
    (initialization :
      GeneratedMainSimulation.InitializationPrefixExecutionResources data
        model functionEntry adapter.occurrence.loweredFunction.function
        initializationContinuation
        functionEntryResources.allocationResources.locals initialTemps
        functionEntryResources.entryMemory)
    (runMainContinuation : ClightSemantics.Continuation model)
    (preservation :
      RunMainCallbackExecution.GeneratedMainArgumentPreservation
        functionEntryResources initialization.setupAssignmentMemory
        callMemory)
    (callback :
      RunMainCallbackExecution.CallbackExecution adapter functionEntry
        (model.intValue 0) initialization.setup.convertedValue callMemory)
    {postCallback :
      RunMainCallbackExecution.PostCallbackMemoryRelation model}
    (externalExecution :
      RunMainCallbackExecution.ExternalExecution postCallback callback)
    (headerCertificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    (temps : ClightSemantics.TempEnvironment model)
    (resultCasted :
      ClightSemantics.CastedValue model
        (GeneratedMain.objectPointerType context)
        callback.resultValue)
    (assignResult :
      model.assign (GeneratedMain.objectPointerType context)
        externalExecution.finalMemory
        functionEntryResources.allocationResources.resultBlock
        model.zeroOffset model.fullBitfield callback.resultValue
        finalMemory) :
    Nonempty
      { resources :
          GeneratedMainSimulation.ResolvedCallAssignmentResources model
            functionEntry adapter.occurrence.loweredFunction.function
            runMainContinuation
            functionEntryResources.allocationResources.locals
            temps callMemory externalExecution.finalMemory finalMemory
            successEq.resultTemporary
            (GeneratedMainSimulation.leanRunMainFunction context
              context.target.charSignedness
              successEq.runMainFunctionIdentifier)
            [
              GeneratedMainSimulation.runMainPointerExpression context
                context.target.charSignedness successEq.runMainIdentifier,
              GeneratedMain.argcExpression successEq.argcIdentifier,
              GeneratedMain.argvExpression context.target.charSignedness
                successEq.argvIdentifier
            ]
            [
              GeneratedMainSimulation.runMainPointerType context
                context.target.charSignedness,
              EntryAdapter.signedIntType,
              GeneratedMain.argumentVectorType context.target.charSignedness
            ]
            (GeneratedMain.objectPointerType context)
            Clight.defaultCallingConvention
            (GeneratedMain.resultExpression context
              successEq.resultIdentifier) //
        ResultAgreement resources callback.resultValue } := by
  let readiness :=
    RunMainCallbackExecution.GeneratedMainArgumentReadiness.ofInitializationPrefix
      functionEntryResources initialization parameterLaws assignmentLaws
      preservation
  obtain ⟨arguments⟩ :=
    RunMainCallbackExecution.ArgumentExecution.ofGeneratedMain_nonempty
      functionEntryResources pointerLaws readiness callback temps
  let agreement :=
    IdentifierAgreement.ofCertificates successEq headerCertificate
  have targetLocalAbsent :
      functionEntryResources.allocationResources.locals
          headerCertificate.identifier =
        none :=
    functionEntryResources.allocationResources.localAbsentOfSourceName
      (by
        simpa [RunMainHeaderClight.spec, RunMainHeaderClight.name] using
          headerCertificate.identifier_eq)
      (by decide) (by decide) (by decide) (by decide)
  have castResult :
      model.cast callback.resultValue
          (GeneratedMain.objectPointerType context)
          (GeneratedMain.resultExpression context
            data.resultIdentifier).typeOf
          externalExecution.finalMemory =
        some callback.resultValue := by
    simpa [GeneratedMain.resultExpression, Clight.Expr.typeOf] using
      resultCasted.cast externalExecution.finalMemory
  let resources :=
    externalExecution.assignmentResources
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := runMainContinuation)
      (locals := functionEntryResources.allocationResources.locals)
      (temps := temps)
      (argcIdentifier := data.argcIdentifier)
      (argvIdentifier := data.argvIdentifier)
      (result := successEq.resultTemporary)
      (left := GeneratedMain.resultExpression context data.resultIdentifier)
      headerCertificate classification arguments targetLocalAbsent castResult
      functionEntryResources.allocationResources.resultBlock
      model.zeroOffset model.fullBitfield
      (.local functionEntryResources.allocationResources.resultLookup)
      assignResult
  have resourcesResultValue_eq :
      resources.resultValue = callback.resultValue := by
    rfl
  let resourcesEq :
      GeneratedMainSimulation.ResolvedCallAssignmentResources model
        functionEntry adapter.occurrence.loweredFunction.function
        runMainContinuation
        functionEntryResources.allocationResources.locals
        temps callMemory externalExecution.finalMemory finalMemory
        successEq.resultTemporary
        (GeneratedMainSimulation.leanRunMainFunction context
          context.target.charSignedness
          successEq.runMainFunctionIdentifier)
        [
          GeneratedMainSimulation.runMainPointerExpression context
            context.target.charSignedness successEq.runMainIdentifier,
          GeneratedMain.argcExpression successEq.argcIdentifier,
          GeneratedMain.argvExpression context.target.charSignedness
            successEq.argvIdentifier
        ]
        [
          GeneratedMainSimulation.runMainPointerType context
            context.target.charSignedness,
          EntryAdapter.signedIntType,
          GeneratedMain.argumentVectorType context.target.charSignedness
        ]
        (GeneratedMain.objectPointerType context)
        Clight.defaultCallingConvention
        (GeneratedMain.resultExpression context
          successEq.resultIdentifier) := by
    exact {
      calledFunction := resources.calledFunction
      functionValue := resources.functionValue
      resultValue := callback.resultValue
      convertedValue := callback.resultValue
      argumentValues := resources.argumentValues
      calleeTraces := resources.calleeTraces
      block := resources.block
      offset := resources.offset
      bitfield := resources.bitfield
      classify := by
        simpa [RunMainCallbackExecution.functionExpression,
          RunMainCallbackExecution.argumentTypes,
          agreement.runtimeFunction] using resources.classify
      evaluateFunction := by
        simpa [RunMainCallbackExecution.functionExpression,
          agreement.runtimeFunction] using resources.evaluateFunction
      evaluateArguments := by
        simpa [RunMainCallbackExecution.callbackExpression,
          RunMainCallbackExecution.argumentTypes,
          agreement.argc, agreement.argv, agreement.callback] using
          resources.evaluateArguments
      findFunction := resources.findFunction
      functionType := by
        simpa [RunMainCallbackExecution.argumentTypes] using resources.functionType
      executeCallee := by
        simpa [resourcesResultValue_eq, agreement.result] using
          resources.executeCallee
      evaluateLeft := by
        simpa [resourcesResultValue_eq, agreement.result] using
          resources.evaluateLeft
      castResult := by
        simpa [GeneratedMain.resultExpression, Clight.Expr.typeOf] using castResult
      assignResult := assignResult
    }
  exact ⟨⟨resourcesEq, by
    refine {
      resultValue_eq := ?_
      convertedValue_eq := ?_
    }
    · rfl
    · rfl⟩⟩

end CertiLean.EmitC.GeneratedMainRunMainExecution
