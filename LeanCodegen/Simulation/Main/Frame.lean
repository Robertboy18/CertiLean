/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.RunMain

/-!
# Generated-main frame

Preservation of `argc`, `argv` and the `res` local while generated `main` runs.
-/

/-!
## Generated-main argument preservation

The exact generated process entry retains `argc` and the post-setup `argv`
value across initialization before calling `lean_run_main`. This module
isolates the caller-frame obligations of the intervening calls and combines
them with the two concrete generated assignments.
-/

namespace LeanCodegen.EmitC.GeneratedMainArgumentPreservation

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

open RunMainCallbackExecution

/--
The `argc`, `argv` and `res` automatic variables of generated `main` keep in
`memory'` every value they hold in `memory`: what one call made by generated
`main` must preserve of its caller's frame.
-/
structure CellPreservation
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
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (memory memory' : model.Memory) : Prop where
  argc :
    ClightSemantics.DereferencePreservation model EntryAdapter.signedIntType
      functionEntryResources.allocationResources.argcBlock
      model.zeroOffset model.fullBitfield memory memory'
  argv :
    ClightSemantics.DereferencePreservation model
      (GeneratedMain.argumentVectorType context.target.charSignedness)
      functionEntryResources.allocationResources.argvBlock
      model.zeroOffset model.fullBitfield memory memory'
  result :
    ClightSemantics.DereferencePreservation model
      (GeneratedMain.objectPointerType context)
      functionEntryResources.allocationResources.resultBlock
      model.zeroOffset model.fullBitfield memory memory'

/-- A memory transition that keeps every dereference keeps the three cells. -/
theorem CellPreservation.ofMemoryPreservesDereferences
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
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    {memory memory' : model.Memory}
    (preservation :
      ClightSemantics.MemoryPreservesDereferences model memory memory') :
    CellPreservation functionEntryResources memory memory' where
  argc := preservation
  argv := preservation
  result := preservation

/--
Caller-frame preservation for the three exact calls in the generated-main
initialization prefix: each keeps the `argc`, `argv` and `res` cells.
-/
structure InitializationCallFrames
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
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    (initialization :
      GeneratedMainSimulation.InitializationPrefixExecutionResources data
        model functionEntry adapter.occurrence.loweredFunction.function
        continuation
        functionEntryResources.allocationResources.locals initialTemps
        functionEntryResources.entryMemory) : Prop where
  setup :
    CellPreservation functionEntryResources
      functionEntryResources.entryMemory
      initialization.setupCallMemory
  initializeModule :
    CellPreservation functionEntryResources
      initialization.setupAssignmentMemory
      initialization.moduleCallMemory
  markEndInitialization :
    CellPreservation functionEntryResources
      initialization.moduleAssignmentMemory
      initialization.finalMemory

/--
Caller-frame preservation for the calls in the successful branch before the
exact `lean_run_main` statement: each keeps the `argc`, `argv` and `res`
cells.
-/
structure SuccessCallFrames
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
    {entryMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) entryMemory)
    (initialMemory conditionMemory decrementMemory taskMemory :
      model.Memory) : Prop where
  resultIsOk :
    CellPreservation functionEntryResources initialMemory conditionMemory
  decrement :
    CellPreservation functionEntryResources conditionMemory decrementMemory
  initializeTaskManager :
    CellPreservation functionEntryResources decrementMemory taskMemory

/--
The exact generated local blocks for `argc`, `argv`, and `res` are pairwise
distinct.
-/
structure LocalBlockSeparation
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
        model allocator (model.longValue 0) initialMemory) : Prop where
  argv_ne_argc :
    resources.allocationResources.argvBlock ≠
      resources.allocationResources.argcBlock
  result_ne_argc :
    resources.allocationResources.resultBlock ≠
      resources.allocationResources.argcBlock
  result_ne_argv :
    resources.allocationResources.resultBlock ≠
      resources.allocationResources.argvBlock

/-- Derive local-block separation from checked names and function entry. -/
theorem LocalBlockSeparation.ofFunctionEntry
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
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator) :
    LocalBlockSeparation resources := by
  have blocksInjective :
      resources.allocationResources.locals.BlocksInjective :=
    parameterLaws.entryLocalBlocksInjective resources.entry
  have argc_ne_argv :
      data.argcIdentifier ≠ data.argvIdentifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.allocationResources.sourceIdentifiersInjective
      (by decide) data.argcIdentifier_eq data.argvIdentifier_eq
  have argc_ne_result :
      data.argcIdentifier ≠ data.resultIdentifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.allocationResources.sourceIdentifiersInjective
      (by decide) data.argcIdentifier_eq data.resultIdentifier_eq
  have argv_ne_result :
      data.argvIdentifier ≠ data.resultIdentifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.allocationResources.sourceIdentifiersInjective
      (by decide) data.argvIdentifier_eq data.resultIdentifier_eq
  exact {
    argv_ne_argc := by
      intro blocks_eq
      exact argc_ne_argv <|
        blocksInjective
          resources.allocationResources.argcLookup
          resources.allocationResources.argvLookup blocks_eq.symm
    result_ne_argc := by
      intro blocks_eq
      exact argc_ne_result <|
        blocksInjective
          resources.allocationResources.argcLookup
          resources.allocationResources.resultLookup blocks_eq.symm
    result_ne_argv := by
      intro blocks_eq
      exact argv_ne_result <|
        blocksInjective
          resources.allocationResources.argvLookup
          resources.allocationResources.resultLookup blocks_eq.symm
  }

/--
Compose the exact call frames and generated assignments into the argument
preservation certificate consumed by the `lean_run_main` call theorem.
-/
theorem ofPrefix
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
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (assignmentSeparation :
      ClightSemantics.AssignmentSeparation model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {initializationContinuation :
      ClightSemantics.Continuation model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    (initialization :
      GeneratedMainSimulation.InitializationPrefixExecutionResources data
        model functionEntry adapter.occurrence.loweredFunction.function
        initializationContinuation
        functionEntryResources.allocationResources.locals initialTemps
        functionEntryResources.entryMemory)
    (initializationFrames :
      InitializationCallFrames functionEntryResources initialization)
    {conditionMemory decrementMemory taskMemory : model.Memory}
    (successFrames :
      SuccessCallFrames functionEntryResources initialization.finalMemory
        conditionMemory decrementMemory taskMemory) :
    RunMainCallbackExecution.GeneratedMainArgumentPreservation
      functionEntryResources initialization.setupAssignmentMemory
      taskMemory := by
  let blocks := LocalBlockSeparation.ofFunctionEntry
    functionEntryResources parameterLaws
  have setupAssignment :
      model.assign
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        initialization.setupCallMemory
        functionEntryResources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        initialization.setup.convertedValue
        initialization.setupAssignmentMemory := by
    obtain ⟨block_eq, offset_eq, bitfield_eq⟩ :=
      initialization.setup.evaluateLeft.variable_location_of_local
        functionEntryResources.allocationResources.argvLookup
    simpa [GeneratedMain.argvExpression, Clight.Expr.typeOf, block_eq,
      offset_eq, bitfield_eq] using initialization.setup.assignResult
  have moduleAssignment :
      model.assign
        (GeneratedMain.objectPointerType context)
        initialization.moduleCallMemory
        functionEntryResources.allocationResources.resultBlock
        model.zeroOffset model.fullBitfield
        initialization.initializeModule.convertedValue
        initialization.moduleAssignmentMemory := by
    obtain ⟨block_eq, offset_eq, bitfield_eq⟩ :=
      initialization.initializeModule.evaluateLeft.variable_location_of_local
        functionEntryResources.allocationResources.resultLookup
    simpa [GeneratedMain.resultExpression, Clight.Expr.typeOf, block_eq,
      offset_eq, bitfield_eq] using
      initialization.initializeModule.assignResult
  have setupAssignmentPreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        initialization.setupCallMemory
        initialization.setupAssignmentMemory := by
    exact assignmentSeparation.dereferencePreservation
      blocks.argv_ne_argc setupAssignment
  have moduleAssignmentPreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        initialization.moduleCallMemory
        initialization.moduleAssignmentMemory := by
    exact assignmentSeparation.dereferencePreservation
      blocks.result_ne_argc moduleAssignment
  have moduleAssignmentPreservesArgv :
      ClightSemantics.DereferencePreservation model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        functionEntryResources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        initialization.moduleCallMemory
        initialization.moduleAssignmentMemory := by
    exact assignmentSeparation.dereferencePreservation
      blocks.result_ne_argv moduleAssignment
  have setupPreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        functionEntryResources.entryMemory
        initialization.setupCallMemory :=
    initializationFrames.setup.argc
  have modulePreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        initialization.setupAssignmentMemory
        initialization.moduleCallMemory :=
    initializationFrames.initializeModule.argc
  have modulePreservesArgv :
      ClightSemantics.DereferencePreservation model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        functionEntryResources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        initialization.setupAssignmentMemory
        initialization.moduleCallMemory :=
    initializationFrames.initializeModule.argv
  have markPreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        initialization.moduleAssignmentMemory
        initialization.finalMemory :=
    initializationFrames.markEndInitialization.argc
  have markPreservesArgv :
      ClightSemantics.DereferencePreservation model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        functionEntryResources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        initialization.moduleAssignmentMemory
        initialization.finalMemory :=
    initializationFrames.markEndInitialization.argv
  have conditionPreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        initialization.finalMemory conditionMemory :=
    successFrames.resultIsOk.argc
  have conditionPreservesArgv :
      ClightSemantics.DereferencePreservation model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        functionEntryResources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        initialization.finalMemory conditionMemory :=
    successFrames.resultIsOk.argv
  have decrementPreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        conditionMemory decrementMemory :=
    successFrames.decrement.argc
  have decrementPreservesArgv :
      ClightSemantics.DereferencePreservation model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        functionEntryResources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        conditionMemory decrementMemory :=
    successFrames.decrement.argv
  have taskPreservesArgc :
      ClightSemantics.DereferencePreservation model
        EntryAdapter.signedIntType
        functionEntryResources.allocationResources.argcBlock
        model.zeroOffset model.fullBitfield
        decrementMemory taskMemory :=
    successFrames.initializeTaskManager.argc
  have taskPreservesArgv :
      ClightSemantics.DereferencePreservation model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        functionEntryResources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield
        decrementMemory taskMemory :=
    successFrames.initializeTaskManager.argv
  exact {
    argc :=
      ClightSemantics.DereferencePreservation.trans setupPreservesArgc <|
        ClightSemantics.DereferencePreservation.trans
          setupAssignmentPreservesArgc <|
          ClightSemantics.DereferencePreservation.trans
            modulePreservesArgc <|
            ClightSemantics.DereferencePreservation.trans
              moduleAssignmentPreservesArgc <|
              ClightSemantics.DereferencePreservation.trans
                markPreservesArgc <|
                ClightSemantics.DereferencePreservation.trans
                  conditionPreservesArgc <|
                  ClightSemantics.DereferencePreservation.trans
                    decrementPreservesArgc taskPreservesArgc
    argv :=
      ClightSemantics.DereferencePreservation.trans
        modulePreservesArgv <|
        ClightSemantics.DereferencePreservation.trans
          moduleAssignmentPreservesArgv <|
          ClightSemantics.DereferencePreservation.trans
            markPreservesArgv <|
            ClightSemantics.DereferencePreservation.trans
              conditionPreservesArgv <|
              ClightSemantics.DereferencePreservation.trans
                decrementPreservesArgv taskPreservesArgv
  }

end LeanCodegen.EmitC.GeneratedMainArgumentPreservation

/-!
## Generated-main result-local preservation

The generated process entry stores its current `lean_object *` result in the
automatic `res` local. This module packages the exact Clight read of that
local, its canonical pointer representation, assignment readback, and
preservation across calls whose caller-frame theorem retains dereferences.
-/

namespace LeanCodegen.EmitC.GeneratedMainResultPreservation

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/--
The exact generated `res` expression reads one canonical `lean_object *`
value in the selected memory.
-/
structure Readiness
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
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : model.Value) : Prop where
  evaluation :
    ClightSemantics.EvalExpr model locals temps memory
      (GeneratedMain.resultExpression context data.resultIdentifier) value
  casted :
    ClightSemantics.CastedValue model
      (GeneratedMain.objectPointerType context) value

/-- Every checked lookup of the generated `res` name selects its exact id. -/
theorem resultIdentifier_eq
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
    {identifier : Clight.Ident}
    (lookup : context.identifier "res" = some identifier) :
    identifier = data.resultIdentifier :=
  Option.some.inj (lookup.symm.trans data.resultIdentifier_eq)

/-- Read the same result value through any independently recovered `res` id. -/
theorem Readiness.evaluation_of_lookup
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
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {value : model.Value}
    (readiness : Readiness data model locals temps memory value)
    {identifier : Clight.Ident}
    (lookup : context.identifier "res" = some identifier) :
    ClightSemantics.EvalExpr model locals temps memory
      (GeneratedMain.resultExpression context identifier) value := by
  rw [resultIdentifier_eq lookup]
  exact readiness.evaluation

/-- The exact one-object call argument evaluates and converts identically. -/
theorem Readiness.objectArgument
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
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {value : model.Value}
    (readiness : Readiness data model locals temps memory value)
    {identifier : Clight.Ident}
    (lookup : context.identifier "res" = some identifier) :
    ClightSemantics.EvalExprList model locals temps memory
      [GeneratedMain.resultExpression context identifier]
      [GeneratedMain.objectPointerType context] [value] := by
  exact .cons
    (readiness.evaluation_of_lookup lookup)
    (readiness.casted.cast memory)
    .nil

/--
Caller-frame dereference preservation transports a result-local read across
one memory transition, independently of temporary-environment changes.
-/
theorem Readiness.preserve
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
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    {temps temps' : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {value : model.Value}
    (readiness :
      Readiness data model
        functionEntryResources.allocationResources.locals
        temps memory value)
    (preservation :
      ClightSemantics.MemoryPreservesDereferences model memory memory') :
    Readiness data model
      functionEntryResources.allocationResources.locals
      temps' memory' value := by
  exact {
    evaluation :=
      .lvalue
        (.local
          functionEntryResources.allocationResources.resultLookup)
        (preservation
          (ClightSemantics.EvalExpr.local_variable_dereference
            functionEntryResources.allocationResources.resultLookup
            readiness.evaluation))
    casted := readiness.casted
  }

/--
The exact assignment performed after module initialization makes its
converted result readable from `res`.
-/
theorem ofInitializationAssignment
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
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    (initialization :
      GeneratedMainSimulation.InitializationPrefixExecutionResources data
        model functionEntry adapter.occurrence.loweredFunction.function
        continuation
        functionEntryResources.allocationResources.locals initialTemps
        functionEntryResources.entryMemory)
    (temps : ClightSemantics.TempEnvironment model) :
    Readiness data model
      functionEntryResources.allocationResources.locals temps
      initialization.moduleAssignmentMemory
      initialization.initializeModule.convertedValue := by
  have assignment :
      model.assign
        (GeneratedMain.objectPointerType context)
        initialization.moduleCallMemory
        functionEntryResources.allocationResources.resultBlock
        model.zeroOffset model.fullBitfield
        initialization.initializeModule.convertedValue
        initialization.moduleAssignmentMemory := by
    obtain ⟨block_eq, offset_eq, bitfield_eq⟩ :=
      initialization.initializeModule.evaluateLeft.variable_location_of_local
        functionEntryResources.allocationResources.resultLookup
    simpa [GeneratedMain.resultExpression, Clight.Expr.typeOf, block_eq,
      offset_eq, bitfield_eq] using
      initialization.initializeModule.assignResult
  have casted :
      ClightSemantics.CastedValue model
        (GeneratedMain.objectPointerType context)
        initialization.initializeModule.convertedValue :=
    assignmentLaws.castedAfterCast
      initialization.initializeModule.castResult
  exact {
    evaluation :=
      .lvalue
        (.local
          functionEntryResources.allocationResources.resultLookup)
        (assignmentLaws.byValueReadback (.pointer _ _) casted assignment)
    casted
  }

/--
Any exact call-and-assignment resource targeting `res` supplies the new
readable canonical result value after its final store.
-/
theorem ofCallAssignment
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
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {temps : ClightSemantics.TempEnvironment model}
    {callInitialMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {targetIdentifier : Clight.Ident}
    (assignment :
      GeneratedMainSimulation.ResolvedCallAssignmentResources model
        functionEntry adapter.occurrence.loweredFunction.function
        continuation
        functionEntryResources.allocationResources.locals temps
        callInitialMemory callMemory finalMemory result
        functionExpression arguments argumentTypes resultType convention
        (GeneratedMain.resultExpression context targetIdentifier))
    (targetIdentifier_eq : targetIdentifier = data.resultIdentifier)
    (finalTemps : ClightSemantics.TempEnvironment model) :
    Readiness data model
      functionEntryResources.allocationResources.locals finalTemps
      finalMemory assignment.convertedValue := by
  subst targetIdentifier
  have assignmentEq :
      model.assign
        (GeneratedMain.objectPointerType context)
        callMemory functionEntryResources.allocationResources.resultBlock
        model.zeroOffset model.fullBitfield assignment.convertedValue
        finalMemory := by
    obtain ⟨block_eq, offset_eq, bitfield_eq⟩ :=
      assignment.evaluateLeft.variable_location_of_local
        functionEntryResources.allocationResources.resultLookup
    simpa [GeneratedMain.resultExpression, Clight.Expr.typeOf, block_eq,
      offset_eq, bitfield_eq] using assignment.assignResult
  have casted :
      ClightSemantics.CastedValue model
        (GeneratedMain.objectPointerType context)
        assignment.convertedValue :=
    assignmentLaws.castedAfterCast assignment.castResult
  exact {
    evaluation :=
      .lvalue
        (.local
          functionEntryResources.allocationResources.resultLookup)
        (assignmentLaws.byValueReadback (.pointer _ _) casted
          assignmentEq)
    casted
  }

end LeanCodegen.EmitC.GeneratedMainResultPreservation
