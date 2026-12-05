/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.Body

/-!
# Function entry of generated `main`

How generated `main` is entered and how its three initialization calls are constructed.
`GeneratedMainAllocationResources` is the CompCert allocation traversal for the
parameters `argc` and `argv` and the automatics `res` and `ret`. It is constructed from
the concrete memory laws and its names are duplicate-free. Identifiers outside that
list, including every generated module-initialization name, are absent from the local
environment, and it exposes the block and lookup of each local. From it come the call
target of `lean_setup_args`, in the program and after the process-entry wrapper is
prepended, and that of `lean_io_mark_end_initialization` after the wrapper is prepended.

`GeneratedMainFunctionEntryResources` adds the two parameter stores of
`function_entry1`, and `CompCertV318GeneratedMainParameterLaws` supplies the readback
facts for the incoming values. With these the module evaluates the arguments of the
`lean_setup_args` call and of the module-initializer call, and builds the
`lean_setup_args` and `lean_io_mark_end_initialization` calls in the adapted program.
`initializationPrefixWithSelectedModuleInAdapter` (`Simulation/Init/Run.lean`) builds
the module-initializer call and assembles the three calls into the prefix resource.
-/

namespace LeanCodegen.EmitC.GeneratedMainSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
The exact CompCert allocation traversal for every generated-main parameter
and automatic variable. The selected parameter blocks and duplicate-free
identifier list are consequences of that traversal and the checked source
identifier table.
-/
structure GeneratedMainAllocationResources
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
    (initialMemory : model.Memory) where
  locals : ClightSemantics.LocalEnvironment model
  allocatedMemory : model.Memory
  sourceIdentifiersInjective :
    context.SourceIdentifiersInjective
  allocation :
    ClightSemantics.AllocateVariables model allocator
      (ClightSemantics.emptyLocalEnvironment model) initialMemory
      (occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables)
      locals allocatedMemory

/-- The names of the parameters followed by the automatic variables of the lowered generated `main` are pairwise
distinct. -/
theorem GeneratedMainAllocationResources.namesNodup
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    ((occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables).map
      Prod.fst).Nodup :=
  data.variableLowering.allocationNamesNodup
    resources.sourceIdentifiersInjective

/--
Any identifier outside generated `main`'s exact parameter-and-variable list
is absent from its allocated local environment.
-/
theorem GeneratedMainAllocationResources.localAbsent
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory)
    {identifier : Clight.Ident}
    (absent :
      identifier ∉
        (occurrence.loweredFunction.function.parameters ++
          occurrence.loweredFunction.function.variables).map
            Prod.fst) :
    resources.locals identifier = none :=
  resources.allocation.preservesLookup rfl absent

/--
An allocated source identifier distinct from `argc`, `argv`, `res`, and
`ret` is absent from generated `main`'s local environment.
-/
theorem GeneratedMainAllocationResources.localAbsentOfSourceName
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory)
    {name : String}
    {identifier : Clight.Ident}
    (identifier_eq :
      context.identifier name = some identifier)
    (name_ne_argc : name ≠ "argc")
    (name_ne_argv : name ≠ "argv")
    (name_ne_result : name ≠ "res")
    (name_ne_return : name ≠ "ret") :
    resources.locals identifier = none := by
  have identifier_ne_argc :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.sourceIdentifiersInjective name_ne_argc
      identifier_eq data.argcIdentifier_eq
  have identifier_ne_argv :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.sourceIdentifiersInjective name_ne_argv
      identifier_eq data.argvIdentifier_eq
  have identifier_ne_result :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.sourceIdentifiersInjective name_ne_result
      identifier_eq data.resultIdentifier_eq
  have identifier_ne_return :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.sourceIdentifiersInjective name_ne_return
      identifier_eq data.variableLowering.returnIdentifier_eq
  apply resources.localAbsent
  rw [data.functionParameters_eq,
    data.variableLowering.functionVariables_eq]
  simp [identifier_ne_argc, identifier_ne_argv,
    identifier_ne_result, identifier_ne_return]

/--
Every phase-specific module-initialization name generated by pinned Lean starts
with a fixed initialization prefix, so it cannot shadow a local of generated
`main`.
-/
theorem moduleInitializationFunctionName_ne_generatedMainLocals
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (phases : IRPhases) :
    Initialization.moduleInitializationFunctionName
          moduleName environment phases ≠ "argc" ∧
      Initialization.moduleInitializationFunctionName
          moduleName environment phases ≠ "argv" ∧
      Initialization.moduleInitializationFunctionName
          moduleName environment phases ≠ "res" ∧
      Initialization.moduleInitializationFunctionName
          moduleName environment phases ≠ "ret" := by
  have prefix_ne
      (namePrefix suffix localName : String)
      (shorter : localName.length < namePrefix.length) :
      namePrefix ++ suffix ≠ localName := by
    intro equal
    have lengths := congrArg String.length equal
    simp only [String.length_append] at lengths
    omega
  cases phases <;>
    simp only [Initialization.moduleInitializationFunctionName,
      Mangle.moduleInitializationFunctionName,
      mkModuleInitializationPrefix]
  all_goals
    constructor
    · apply prefix_ne
      decide
    constructor
    · apply prefix_ne
      decide
    constructor <;>
      apply prefix_ne <;>
      decide

/--
The initializer selected by a complete executable is the exact generated
phase-specific module-initialization name and therefore is distinct from every
local allocated by generated `main`.
-/
theorem executableInitializationFunction_ne_generatedMainLocals
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main) :
    executable.entryPoint.initializationFunction ≠ "argc" ∧
      executable.entryPoint.initializationFunction ≠ "argv" ∧
      executable.entryPoint.initializationFunction ≠ "res" ∧
      executable.entryPoint.initializationFunction ≠ "ret" := by
  obtain ⟨declaration, _, entryPointBuild⟩ :=
    executable.assembled.clight.entryPointBuild_eq
      executable.entryPoint_eq
  rw [EntryPointClight.build_initializationFunction entryPointBuild]
  exact
    moduleInitializationFunctionName_ne_generatedMainLocals
      moduleName
      resolved.environment
      (if
        resolved.environment.isModule then
        .runtime
      else
        .all)

/--
Program assembly, memory-uniform CompCert global lookup, exact declaration
lowering, and generated-main allocation construct the direct
`lean_setup_args` call target at any current memory.
-/
noncomputable def GeneratedMainAllocationResources.setupArgumentsTarget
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator initialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model executable.assembled.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ResolvedGlobalCallTarget model resources.locals temps memory
      data.setupFunctionIdentifier
      [EntryAdapter.signedIntType,
        GeneratedMain.argumentVectorType
          context.target.charSignedness]
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      Clight.defaultCallingConvention := by
  let declarationResolution :=
    executable.setupArgumentsResolution
      (globalLaws.atMemory memory) declarationSeparation
  have arguments_eq :
      (EntryPointClight.setupArgumentsDeclaration
          context.target.charSignedness).parameters.mapM
          (fun parameter => ToClight.ofType context parameter.type) =
        .ok
          [EntryAdapter.signedIntType,
            GeneratedMain.argumentVectorType
              context.target.charSignedness] := by
    simp [EntryPointClight.setupArgumentsDeclaration,
      EntryPointClight.signedInt, EntryPointClight.argumentVector,
      EntryPointClight.charPointer, ToClight.ofType,
      ToClight.intType, ToClight.pointerType, ToClight.charType,
      ToClight.ofSignedness, EntryAdapter.signedIntType,
      GeneratedMain.argumentVectorType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have result_eq :
      ToClight.ofType context
          (EntryPointClight.setupArgumentsDeclaration
            context.target.charSignedness).result =
        .ok
          (GeneratedMain.argumentVectorType
            context.target.charSignedness) := by
    simp [EntryPointClight.setupArgumentsDeclaration,
      EntryPointClight.argumentVector, EntryPointClight.charPointer,
      ToClight.ofType, ToClight.pointerType, ToClight.charType,
      ToClight.ofSignedness, GeneratedMain.argumentVectorType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have shape :=
    declarationResolution.callShape
      data.setupFunctionIdentifier_eq arguments_eq result_eq
  let programResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        data.setupFunctionIdentifier declarationResolution.function :=
    shape.1 ▸ declarationResolution.resolution
  exact
    ResolvedGlobalCallTarget.ofProgramResolution programResolution
      (resources.localAbsentOfSourceName
        data.setupFunctionIdentifier_eq
        (by decide) (by decide) (by decide) (by decide))
      shape.2
      (classification.classifyFunctionType _ _ _)

/--
The setup-arguments target resolved in the actual final program after the
standard process-entry wrapper has been prepended.
-/
noncomputable def GeneratedMainAllocationResources.setupArgumentsTargetInAdapter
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
      GeneratedMainAllocationResources data model allocator initialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ResolvedGlobalCallTarget model resources.locals temps memory
      data.setupFunctionIdentifier
      [EntryAdapter.signedIntType,
        GeneratedMain.argumentVectorType
          context.target.charSignedness]
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      Clight.defaultCallingConvention := by
  let declarationResolution :=
    adapter.originalFunctionDeclarationResolution
      (globalLaws.atMemory memory)
      (executable.setupArgumentsAssembledDeclaration_mem
        declarationSeparation)
  have arguments_eq :
      (EntryPointClight.setupArgumentsDeclaration
          context.target.charSignedness).parameters.mapM
          (fun parameter => ToClight.ofType context parameter.type) =
        .ok
          [EntryAdapter.signedIntType,
            GeneratedMain.argumentVectorType
              context.target.charSignedness] := by
    simp [EntryPointClight.setupArgumentsDeclaration,
      EntryPointClight.signedInt, EntryPointClight.argumentVector,
      EntryPointClight.charPointer, ToClight.ofType,
      ToClight.intType, ToClight.pointerType, ToClight.charType,
      ToClight.ofSignedness, EntryAdapter.signedIntType,
      GeneratedMain.argumentVectorType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have result_eq :
      ToClight.ofType context
          (EntryPointClight.setupArgumentsDeclaration
            context.target.charSignedness).result =
        .ok
          (GeneratedMain.argumentVectorType
            context.target.charSignedness) := by
    simp [EntryPointClight.setupArgumentsDeclaration,
      EntryPointClight.argumentVector, EntryPointClight.charPointer,
      ToClight.ofType, ToClight.pointerType, ToClight.charType,
      ToClight.ofSignedness, GeneratedMain.argumentVectorType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have shape :=
    declarationResolution.callShape
      data.setupFunctionIdentifier_eq arguments_eq result_eq
  let programResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        data.setupFunctionIdentifier declarationResolution.function :=
    shape.1 ▸ declarationResolution.resolution
  exact
    ResolvedGlobalCallTarget.ofProgramResolution programResolution
      (resources.localAbsentOfSourceName
        data.setupFunctionIdentifier_eq
        (by decide) (by decide) (by decide) (by decide))
      shape.2
      (classification.classifyFunctionType _ _ _)

/--
The exact `lean_io_mark_end_initialization` declaration supplied by
`lean/lean.h` resolves as an external direct-call target in the final adapted
program.
-/
def GeneratedMainAllocationResources.markEndInitializationTargetInAdapter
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
      GeneratedMainAllocationResources data model allocator initialMemory)
    (headerLaws :
      CompCertV318GeneratedMainHeaderLaws
        context header data.markFunctionIdentifier)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ResolvedGlobalCallTarget model resources.locals temps memory
      data.markFunctionIdentifier [] .void
      Clight.defaultCallingConvention := by
  have assembledMember :
      (data.markFunctionIdentifier,
        .function (markEndInitializationFundef context)) ∈
          executable.assembled.program.definitions :=
    executable.assembled.headerDefinition_mem
      headerLaws.markEndInitializationMember
  have adaptedMember :
      (data.markFunctionIdentifier,
        .function (markEndInitializationFundef context)) ∈
          adapter.program.definitions :=
    adapter.originalDefinition_mem assembledMember
  let programResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        data.markFunctionIdentifier
        (markEndInitializationFundef context) :=
    (globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
      adapter.definitionNamesNodup adaptedMember
  exact
    ResolvedGlobalCallTarget.ofProgramResolution programResolution
      (resources.localAbsentOfSourceName
        data.markFunctionIdentifier_eq
        (by decide) (by decide) (by decide) (by decide))
      rfl
      (classification.classifyFunctionType _ _ _)

/--
The concrete CompCert memory laws construct the complete four-entry
generated-main allocation from any incoming memory.
-/
theorem GeneratedMainAllocationResources.nonempty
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
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    Nonempty
      (GeneratedMainAllocationResources data model allocator
        initialMemory) := by
  obtain ⟨locals, allocatedMemory, allocation⟩ :=
    ClightSemantics.AllocateVariables.nonempty
      memoryLaws.allocatorTotal
      (ClightSemantics.emptyLocalEnvironment model)
      initialMemory
      (occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables)
  exact ⟨{
    locals := locals
    allocatedMemory := allocatedMemory
    sourceIdentifiersInjective := sourceIdentifiersInjective
    allocation := allocation
  }⟩

/-- A chosen allocation resource for generated `main` at `initialMemory`, which exists given source-identifier
injectivity and the `function_entry1` memory laws. -/
noncomputable def GeneratedMainAllocationResources.ofMemoryLaws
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
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    GeneratedMainAllocationResources data model allocator initialMemory :=
  Classical.choice <|
    GeneratedMainAllocationResources.nonempty data model allocator
      initialMemory sourceIdentifiersInjective memoryLaws

/-- The local environment binds `argc` to some block at type `signed int`. -/
theorem GeneratedMainAllocationResources.argcBlock_nonempty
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    ∃ block,
      resources.locals data.argcIdentifier =
        some (block, EntryAdapter.signedIntType) :=
  resources.allocation.lookupOfMember resources.namesNodup <| by
    simp [data.functionParameters_eq]

/-- The block that the local environment binds to `argc`. -/
noncomputable def GeneratedMainAllocationResources.argcBlock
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    model.Block :=
  Classical.choose resources.argcBlock_nonempty

/-- The local environment binds `argc` to `argcBlock` at type `signed int`. -/
theorem GeneratedMainAllocationResources.argcLookup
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    resources.locals data.argcIdentifier =
      some (resources.argcBlock, EntryAdapter.signedIntType) :=
  Classical.choose_spec resources.argcBlock_nonempty

/-- The local environment binds `argv` to some block at the argument-vector type `char **`. -/
theorem GeneratedMainAllocationResources.argvBlock_nonempty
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    ∃ block,
      resources.locals data.argvIdentifier =
        some
          (block,
            GeneratedMain.argumentVectorType
              context.target.charSignedness) :=
  resources.allocation.lookupOfMember resources.namesNodup <| by
    simp [data.functionParameters_eq]

/-- The block that the local environment binds to `argv`. -/
noncomputable def GeneratedMainAllocationResources.argvBlock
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    model.Block :=
  Classical.choose resources.argvBlock_nonempty

/-- The local environment binds `argv` to `argvBlock` at the argument-vector type `char **`. -/
theorem GeneratedMainAllocationResources.argvLookup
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    resources.locals data.argvIdentifier =
      some
        (resources.argvBlock,
          GeneratedMain.argumentVectorType
            context.target.charSignedness) :=
  Classical.choose_spec resources.argvBlock_nonempty

/--
The `res` automatic has an allocated block with the exact
`lean_object*` type recovered from generated-main lowering.
-/
theorem GeneratedMainAllocationResources.resultBlock_nonempty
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    ∃ block,
      resources.locals data.resultIdentifier =
        some
          (block,
            GeneratedMain.objectPointerType context) :=
  resources.allocation.lookupOfMember resources.namesNodup <| by
    rw [data.functionParameters_eq,
      data.variableLowering.functionVariables_eq]
    simp

/-- The block that the local environment binds to the automatic variable `res`. -/
noncomputable def GeneratedMainAllocationResources.resultBlock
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    model.Block :=
  Classical.choose resources.resultBlock_nonempty

/-- The local environment binds `res` to `resultBlock` at type `lean_object *`. -/
theorem GeneratedMainAllocationResources.resultLookup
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    resources.locals data.resultIdentifier =
      some
        (resources.resultBlock,
          GeneratedMain.objectPointerType context) :=
  Classical.choose_spec resources.resultBlock_nonempty

/--
The `ret` automatic has an allocated block with the exact signed
integer type recovered from generated-main lowering.
-/
theorem GeneratedMainAllocationResources.returnBlock_nonempty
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    ∃ block,
      resources.locals data.variableLowering.returnIdentifier =
        some (block, EntryAdapter.signedIntType) :=
  resources.allocation.lookupOfMember resources.namesNodup <| by
    rw [data.functionParameters_eq,
      data.variableLowering.functionVariables_eq]
    simp

/-- The allocated block of generated `main`'s signed return local. -/
noncomputable def GeneratedMainAllocationResources.returnBlock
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    model.Block :=
  Classical.choose resources.returnBlock_nonempty

/-- Local-environment lookup for generated `main`'s return local. -/
theorem GeneratedMainAllocationResources.returnLookup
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator
        initialMemory) :
    resources.locals data.variableLowering.returnIdentifier =
      some (resources.returnBlock, EntryAdapter.signedIntType) :=
  Classical.choose_spec resources.returnBlock_nonempty

/--
The two exact parameter stores performed after allocation by CompCert
`function_entry1`.
-/
structure GeneratedMainFunctionEntryResources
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
    (argvValue : model.Value)
    (initialMemory : model.Memory) where
  allocationResources :
    GeneratedMainAllocationResources data model allocator initialMemory
  afterArgcMemory : model.Memory
  entryMemory : model.Memory
  argcAssignment :
    model.assign EntryAdapter.signedIntType
      allocationResources.allocatedMemory
      allocationResources.argcBlock model.zeroOffset
      model.fullBitfield (model.intValue 0) afterArgcMemory
  argvAssignment :
    model.assign
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      afterArgcMemory allocationResources.argvBlock model.zeroOffset
      model.fullBitfield argvValue entryMemory

/--
Allocation writability and preservation across the first parameter store
construct the exact two-store generated-main parameter binding.
-/
theorem GeneratedMainFunctionEntryResources.nonempty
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
    (argvValue : model.Value)
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    Nonempty
      (GeneratedMainFunctionEntryResources data model allocator
        argvValue initialMemory) := by
  let allocation :=
    GeneratedMainAllocationResources.ofMemoryLaws data model allocator
      initialMemory sourceIdentifiersInjective memoryLaws
  have storesAvailable :
      ClightSemantics.ByValueLocalStoreAvailable model
        allocation.locals allocation.allocatedMemory :=
    memoryLaws.allocatedStoresAvailable allocation.allocation
  obtain ⟨afterArgcMemory, argcAssignment⟩ :=
    storesAvailable.scalar
      (type := EntryAdapter.signedIntType)
      (value := model.intValue 0)
      (by exact .int .i32 .signed Clight.noAttr)
      allocation.argcLookup
  have storesAvailableAfterArgc :
      ClightSemantics.ByValueLocalStoreAvailable model
        allocation.locals afterArgcMemory :=
    memoryLaws.assignmentPreservesStoresAvailable
      (locals := allocation.locals)
      (memory := allocation.allocatedMemory)
      (memory' := afterArgcMemory)
      (assignedType := EntryAdapter.signedIntType)
      (assignedBlock := allocation.argcBlock)
      (assignedOffset := model.zeroOffset)
      (assignedValue := model.intValue 0)
      (by exact .int .i32 .signed Clight.noAttr)
      storesAvailable argcAssignment
  obtain ⟨entryMemory, argvAssignment⟩ :=
    storesAvailableAfterArgc.scalar
      (type :=
        GeneratedMain.argumentVectorType
          context.target.charSignedness)
      (value := argvValue)
      (by
        simp only [GeneratedMain.argumentVectorType,
          ToClight.pointerType]
        exact .pointer _ _)
      allocation.argvLookup
  exact ⟨{
    allocationResources := allocation
    afterArgcMemory := afterArgcMemory
    entryMemory := entryMemory
    argcAssignment := argcAssignment
    argvAssignment := argvAssignment
  }⟩

/-- A chosen function-entry resource for generated `main` at `initialMemory` with incoming `argv` value `argvValue`,
which exists given source-identifier injectivity and the `function_entry1` memory laws. -/
noncomputable def GeneratedMainFunctionEntryResources.ofMemoryLaws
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
    (argvValue : model.Value)
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    GeneratedMainFunctionEntryResources data model allocator
      argvValue initialMemory :=
  Classical.choice <|
    GeneratedMainFunctionEntryResources.nonempty data model allocator
      argvValue initialMemory sourceIdentifiersInjective memoryLaws

/-- `function_entry1` of the lowered generated `main` with arguments `intValue 0` and `argvValue` at `initialMemory`
yields the resource locals, undefined temporaries and `entryMemory`. -/
theorem GeneratedMainFunctionEntryResources.entry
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
    {argvValue : model.Value}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainFunctionEntryResources data model allocator
        argvValue initialMemory) :
    ClightSemantics.FunctionEntry1 model allocator
      occurrence.loweredFunction.function
      [model.intValue 0, argvValue] initialMemory
      resources.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        occurrence.loweredFunction.function.temporaries)
      resources.entryMemory := by
  refine .intro resources.allocationResources.allocatedMemory
    resources.allocationResources.namesNodup
    resources.allocationResources.allocation ?_ rfl
  rw [data.functionParameters_eq]
  exact .cons
    resources.allocationResources.allocatedMemory
    data.argcIdentifier EntryAdapter.signedIntType
    [(data.argvIdentifier,
      GeneratedMain.argumentVectorType
        context.target.charSignedness)]
    (model.intValue 0) [argvValue]
    resources.allocationResources.argcBlock
    resources.afterArgcMemory resources.entryMemory
    resources.allocationResources.argcLookup
    resources.argcAssignment
    (.cons
      resources.afterArgcMemory data.argvIdentifier
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      [] argvValue []
      resources.allocationResources.argvBlock
      resources.entryMemory resources.entryMemory
      resources.allocationResources.argvLookup
      resources.argvAssignment
      (.nil resources.entryMemory))

/--
The concrete CompCert 3.18 facts needed to recover generated `main`'s two
incoming values after `function_entry1` has allocated and initialized all
automatic locals.

The law package is deliberately value- and type-specific at the readback
boundary. Its Rocq counterpart proves these facts for `Vint Int.zero` and
the LP64 `Vlong Int64.zero` null representation used by the process adapter.
-/
structure CompCertV318GeneratedMainParameterLaws
    (model : ClightSemantics.Model)
    (allocator : ClightSemantics.LocalAllocator model) : Prop where
  assignmentSeparation :
    ClightSemantics.AssignmentSeparation model
  entryLocalBlocksInjective :
    ClightSemantics.FunctionEntry1LocalBlocksInjective model allocator
  signedZeroCasted :
    ClightSemantics.CastedValue model EntryAdapter.signedIntType
      (model.intValue 0)
  initializationOneCast :
    ∀ memory,
      model.cast (model.intValue 1)
          EntryAdapter.signedIntType
          ScalarClight.uint8Type memory =
        some (model.intValue 1)
  initializationOneCasted :
    ClightSemantics.CastedValue model
      ScalarClight.uint8Type
      (model.intValue 1)
  initializationOneAssignmentReadback :
    ClightSemantics.AssignmentReadback model
      ScalarClight.uint8Type
      (model.intValue 1)
  signedZeroAssignmentReadback :
    ClightSemantics.AssignmentReadback model EntryAdapter.signedIntType
      (model.intValue 0)
  argvZeroCasted :
    ∀ signedness,
      ClightSemantics.CastedValue model
        (GeneratedMain.argumentVectorType signedness)
        (model.longValue 0)
  argvZeroAssignmentReadback :
    ∀ signedness,
      ClightSemantics.AssignmentReadback model
        (GeneratedMain.argumentVectorType signedness)
        (model.longValue 0)

/--
The two expressions passed to `lean_setup_args` read the exact parameter
values installed by the generated-main `function_entry1` transition.
-/
theorem GeneratedMainFunctionEntryResources.evaluateSetupArguments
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
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainFunctionEntryResources data model allocator
        (model.longValue 0) initialMemory)
    (laws :
      CompCertV318GeneratedMainParameterLaws model allocator) :
    ClightSemantics.EvalExprList model
      resources.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        occurrence.loweredFunction.function.temporaries)
      resources.entryMemory
      [GeneratedMain.argcExpression data.argcIdentifier,
        GeneratedMain.argvExpression
          context.target.charSignedness data.argvIdentifier]
      [EntryAdapter.signedIntType,
        GeneratedMain.argumentVectorType
          context.target.charSignedness]
      [model.intValue 0, model.longValue 0] := by
  have entry := resources.entry
  have blocksInjective :
      resources.allocationResources.locals.BlocksInjective :=
    laws.entryLocalBlocksInjective entry
  have argcMember :
      ClightSemantics.ParameterValueMember
        data.argcIdentifier EntryAdapter.signedIntType
        (model.intValue 0)
        occurrence.loweredFunction.function.parameters
        [model.intValue 0, model.longValue 0] := by
    rw [data.functionParameters_eq]
    exact .head _ _
  have argvMember :
      ClightSemantics.ParameterValueMember
        data.argvIdentifier
        (GeneratedMain.argumentVectorType
          context.target.charSignedness)
        (model.longValue 0)
        occurrence.loweredFunction.function.parameters
        [model.intValue 0, model.longValue 0] := by
    rw [data.functionParameters_eq]
    exact .tail _ _ _ (.head _ _)
  obtain ⟨argcBlock, argcLookup, argcDereference⟩ :=
    entry.parameterDereference laws.assignmentSeparation
      blocksInjective argcMember laws.signedZeroAssignmentReadback
  obtain ⟨argvBlock, argvLookup, argvDereference⟩ :=
    entry.parameterDereference laws.assignmentSeparation
      blocksInjective argvMember
      (laws.argvZeroAssignmentReadback
        context.target.charSignedness)
  exact .cons
    (.lvalue (.local argcLookup) argcDereference)
    (laws.signedZeroCasted.cast resources.entryMemory)
    (.cons
      (.lvalue (.local argvLookup) argvDereference)
      ((laws.argvZeroCasted
        context.target.charSignedness).cast resources.entryMemory)
      .nil)

/--
The literal argument to the generated module initializer evaluates as signed
integer `1` and is converted by CompCert to the initializer's `uint8_t`
parameter type.
-/
theorem GeneratedMainFunctionEntryResources.evaluateModuleInitializationArgument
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
      GeneratedMainFunctionEntryResources data model allocator
        (model.longValue 0) initialMemory)
    (laws :
      CompCertV318GeneratedMainParameterLaws model allocator)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ClightSemantics.EvalExprList model
      resources.allocationResources.locals temps memory
      [ScalarClight.one]
      [ScalarClight.uint8Type]
      [model.intValue 1] :=
  .cons .constInt (laws.initializationOneCast memory) .nil

/--
The exact `lean_setup_args` target in the adapted final program, specialized
to the locals, initial temporaries, and entry memory constructed for generated
`main`.
-/
noncomputable def
    GeneratedMainFunctionEntryResources.setupArgumentsTargetInAdapter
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
      GeneratedMainFunctionEntryResources data model allocator
        (model.longValue 0) initialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      CompCertV318FunctionClassificationLaws model) :
    ResolvedGlobalCallTarget model
      resources.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        adapter.occurrence.loweredFunction.function.temporaries)
      resources.entryMemory data.setupFunctionIdentifier
      [EntryAdapter.signedIntType,
        GeneratedMain.argumentVectorType
          context.target.charSignedness]
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      Clight.defaultCallingConvention :=
  resources.allocationResources.setupArgumentsTargetInAdapter
    globalLaws declarationSeparation classification
    (ClightSemantics.createUndefinedTemps model
      adapter.occurrence.loweredFunction.function.temporaries)
    resources.entryMemory

/--
The exact header-provided end-of-initialization target, specialized to the
temporary environment retained after the module result has been assigned.
-/
def
    GeneratedMainFunctionEntryResources.markEndInitializationTargetInAdapter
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
      GeneratedMainFunctionEntryResources data model allocator
        (model.longValue 0) initialMemory)
    (headerLaws :
      CompCertV318GeneratedMainHeaderLaws
        context header data.markFunctionIdentifier)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (setupResult moduleResult : model.Value)
    (memory : model.Memory) :
    ResolvedGlobalCallTarget model
      resources.allocationResources.locals
      (((ClightSemantics.createUndefinedTemps model
        adapter.occurrence.loweredFunction.function.temporaries).set
        data.setupResultTemporary setupResult).set
        data.moduleResultTemporary moduleResult)
      memory data.markFunctionIdentifier [] .void
      Clight.defaultCallingConvention :=
  resources.allocationResources.markEndInitializationTargetInAdapter
    headerLaws globalLaws classification
    (((ClightSemantics.createUndefinedTemps model
      adapter.occurrence.loweredFunction.function.temporaries).set
      data.setupResultTemporary setupResult).set
      data.moduleResultTemporary moduleResult)
    memory

/--
Construct the exact first call in generated `main` from program lookup,
parameter readback, and the concrete destination local.

The remaining premises state the selected runtime function's execution, the
canonical representation of its returned `char **`, and the resulting store.
Every expression- and target-resolution field is derived here.
-/
noncomputable def
    GeneratedMainFunctionEntryResources.setupArgumentsCallInAdapter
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
      GeneratedMainFunctionEntryResources data model allocator
        (model.longValue 0) initialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (parameterLaws :
      CompCertV318GeneratedMainParameterLaws model allocator)
    (continuation : ClightSemantics.Continuation model)
    (callMemory assignmentMemory : model.Memory)
    (resultValue : model.Value)
    (calleeTraces : List model.Trace)
    (executeCallee :
      ClightSemantics.Steps model
        (ClightSemantics.functionEntry1 model allocator)
        (.calling
          (resources.setupArgumentsTargetInAdapter
            globalLaws declarationSeparation
            classification).calledFunction
          [model.intValue 0, model.longValue 0]
          (.call (some data.setupResultTemporary)
            adapter.occurrence.loweredFunction.function
            resources.allocationResources.locals
            (ClightSemantics.createUndefinedTemps model
              adapter.occurrence.loweredFunction.function.temporaries)
            (.sequence
              (.assign
                (GeneratedMain.argvExpression
                  context.target.charSignedness data.argvIdentifier)
                (.tempVariable data.setupResultTemporary
                  (GeneratedMain.argumentVectorType
                    context.target.charSignedness)))
              (.sequence
                (Clight.Statement.sourceSeq data.afterSetup)
                continuation)))
          resources.entryMemory)
        calleeTraces
        (.executing adapter.occurrence.loweredFunction.function .skip
          (.sequence
            (.assign
              (GeneratedMain.argvExpression
                context.target.charSignedness data.argvIdentifier)
              (.tempVariable data.setupResultTemporary
                (GeneratedMain.argumentVectorType
                  context.target.charSignedness)))
            (.sequence
              (Clight.Statement.sourceSeq data.afterSetup)
              continuation))
          resources.allocationResources.locals
          ((ClightSemantics.createUndefinedTemps model
              adapter.occurrence.loweredFunction.function.temporaries).set
            data.setupResultTemporary resultValue)
          callMemory))
    (resultCasted :
      ClightSemantics.CastedValue model
        (GeneratedMain.argumentVectorType
          context.target.charSignedness)
        resultValue)
    (assignResult :
      model.assign
        (GeneratedMain.argumentVectorType
          context.target.charSignedness)
        callMemory resources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield resultValue
        assignmentMemory) :
    ResolvedCallAssignmentResources model
      (ClightSemantics.functionEntry1 model allocator)
      adapter.occurrence.loweredFunction.function
      (.sequence
        (Clight.Statement.sourceSeq data.afterSetup)
        continuation)
      resources.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        adapter.occurrence.loweredFunction.function.temporaries)
      resources.entryMemory callMemory assignmentMemory
      data.setupResultTemporary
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
        context.target.charSignedness data.argvIdentifier) :=
  ResolvedCallAssignmentResources.ofGlobalTarget
    (resources.setupArgumentsTargetInAdapter
      globalLaws declarationSeparation classification)
    resultValue resultValue
    [model.intValue 0, model.longValue 0]
    calleeTraces resources.allocationResources.argvBlock
    model.zeroOffset model.fullBitfield
    (resources.evaluateSetupArguments parameterLaws)
    executeCallee
    (.local resources.allocationResources.argvLookup)
    (resultCasted.cast callMemory)
    assignResult

/--
Construct the exact third call in generated `main` from the
`lean_io_mark_end_initialization` declaration supplied by the pinned runtime
header boundary. Its argument evaluation is the empty derivation.
-/
def GeneratedMainFunctionEntryResources.markEndInitializationCallInAdapter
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
      GeneratedMainFunctionEntryResources data model allocator
        (model.longValue 0) initialMemory)
    (headerLaws :
      CompCertV318GeneratedMainHeaderLaws
        context header data.markFunctionIdentifier)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (continuation : ClightSemantics.Continuation model)
    (setupResult moduleResult : model.Value)
    (moduleMemory finalMemory : model.Memory)
    (calleeTraces : List model.Trace)
    (executeCallee :
      ClightSemantics.Steps model
        (ClightSemantics.functionEntry1 model allocator)
        (.calling
          (resources.markEndInitializationTargetInAdapter
            headerLaws globalLaws classification
            setupResult moduleResult moduleMemory).calledFunction
          []
          (.call none adapter.occurrence.loweredFunction.function
            resources.allocationResources.locals
            (((ClightSemantics.createUndefinedTemps model
              adapter.occurrence.loweredFunction.function.temporaries).set
              data.setupResultTemporary setupResult).set
              data.moduleResultTemporary moduleResult)
            (.sequence
              (Clight.Statement.sourceSeq data.suffix)
              continuation))
          moduleMemory)
        calleeTraces
        (.executing adapter.occurrence.loweredFunction.function .skip
          (.sequence
            (Clight.Statement.sourceSeq data.suffix)
            continuation)
          resources.allocationResources.locals
          (((ClightSemantics.createUndefinedTemps model
            adapter.occurrence.loweredFunction.function.temporaries).set
            data.setupResultTemporary setupResult).set
            data.moduleResultTemporary moduleResult)
          finalMemory)) :
    ResolvedVoidCallResources model
      (ClightSemantics.functionEntry1 model allocator)
      adapter.occurrence.loweredFunction.function
      (.sequence
        (Clight.Statement.sourceSeq data.suffix)
        continuation)
      resources.allocationResources.locals
      (((ClightSemantics.createUndefinedTemps model
        adapter.occurrence.loweredFunction.function.temporaries).set
        data.setupResultTemporary setupResult).set
        data.moduleResultTemporary moduleResult)
      moduleMemory finalMemory
      (GeneratedMain.voidNoArgumentFunction
        data.markFunctionIdentifier)
      [] [] .void Clight.defaultCallingConvention :=
  ResolvedVoidCallResources.ofGlobalTarget
    (resources.markEndInitializationTargetInAdapter
      headerLaws globalLaws classification
      setupResult moduleResult moduleMemory)
    [] calleeTraces .nil executeCallee

end LeanCodegen.EmitC.GeneratedMainSimulation
