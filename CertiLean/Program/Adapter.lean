/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Executable

/-!
# Verified process-entry adapter

Standard CompCert 3.18 Clight semantics starts a zero-argument function that
returns a signed 32-bit integer. Lean's generated process entry is
the conventional two-argument C `main`. This module installs a fresh,
zero-argument internal Clight wrapper that calls the exact retained generated
`main(0, 0)` occurrence and returns its result.
-/

@[expose] public section

namespace CertiLean.EmitC.EntryAdapter

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType)

/--
The Clight integer constant `0` of type `signedIntType`.
-/
def zeroArgument : Clight.Expr :=
  .constInt 0 signedIntType

/--
The arguments of the wrapper's call of generated `main`: `zeroArgument` twice,
that is `main(0, 0)`.
-/
def callArguments : List Clight.Expr :=
  [zeroArgument, zeroArgument]

/--
The witness selected from the exact lowering of Lean's generated `run_main`
callback.
-/
structure RunMainOccurrence
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main) where
  identifier : Clight.Ident
  inputStringTable : ToClight.StringTable
  loweredFunction : ToClight.LoweredFunction
  identifier_eq :
    context.identifier
        (EntryPointClight.runMainDefinition certificate.entryPoint
          context.target.charSignedness).name =
      some identifier
  lowering_eq :
    ToClight.lowerFunction context
        (EntryPointClight.runMainDefinition certificate.entryPoint
          context.target.charSignedness)
        inputStringTable =
      .ok loweredFunction
  definitionMember :
    (identifier, .function (.internal loweredFunction.function)) ∈
      certificate.assembled.program.definitions

/--
Choose the exact checked callback occurrence already proved to survive
complete-program lowering and assembly.
-/
noncomputable def RunMainOccurrence.select
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main) :
    RunMainOccurrence certificate := by
  classical
  let selected := certificate.runMainAssembledFunction_mem
  let identifier := Classical.choose selected
  have selectedIdentifier := Classical.choose_spec selected
  let inputStringTable := Classical.choose selectedIdentifier
  have selectedInput := Classical.choose_spec selectedIdentifier
  let loweredFunction := Classical.choose selectedInput
  have selectedLowered := Classical.choose_spec selectedInput
  exact
    { identifier := identifier
      inputStringTable := inputStringTable
      loweredFunction := loweredFunction
      identifier_eq := selectedLowered.1
      lowering_eq := selectedLowered.2.1
      definitionMember := selectedLowered.2.2 }

/--
The identifier of a `RunMainOccurrence` is the identifier of the name `run_main`
in `context`.
-/
theorem RunMainOccurrence.identifierLookup
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certificate :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    (occurrence : RunMainOccurrence certificate) :
    context.identifier "run_main" = some occurrence.identifier := by
  simpa [EntryPointClight.runMainDefinition] using occurrence.identifier_eq

/--
The witness selected from the exact lowering of Lean's generated Surface-C
process entry.
-/
structure MainOccurrence
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main) where
  identifier : Clight.Ident
  inputStringTable : ToClight.StringTable
  loweredFunction : ToClight.LoweredFunction
  identifier_eq :
    context.identifier
        (EntryPointClight.mainDefinition certificate.entryPoint
          context.target.charSignedness).name =
      some identifier
  lowering_eq :
    ToClight.lowerFunction context
        (EntryPointClight.mainDefinition certificate.entryPoint
          context.target.charSignedness)
        inputStringTable =
      .ok loweredFunction
  definitionMember :
    (identifier, .function (.internal loweredFunction.function)) ∈
      certificate.assembled.program.definitions

/--
Choose the exact checked occurrence already proved to survive complete-program
lowering and assembly.
-/
noncomputable def MainOccurrence.select
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main) :
    MainOccurrence certificate := by
  classical
  let selected := certificate.mainAssembledFunction_mem
  let identifier := Classical.choose selected
  have selectedIdentifier := Classical.choose_spec selected
  let inputStringTable := Classical.choose selectedIdentifier
  have selectedInput := Classical.choose_spec selectedIdentifier
  let loweredFunction := Classical.choose selectedInput
  have selectedLowered := Classical.choose_spec selectedInput
  exact
    { identifier := identifier
      inputStringTable := inputStringTable
      loweredFunction := loweredFunction
      identifier_eq := selectedLowered.1
      lowering_eq := selectedLowered.2.1
      definitionMember := selectedLowered.2.2 }

/--
The lowered generated `main` of a `MainOccurrence` has two parameters.
-/
theorem MainOccurrence.parameterCount
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certificate :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    (occurrence : MainOccurrence certificate) :
    occurrence.loweredFunction.function.parameters.length = 2 := by
  have count :=
    Program.lowerFunction_parameterCount occurrence.lowering_eq
  simpa [EntryPointClight.mainDefinition] using count

/--
Post-SimplExpr Clight wrapper corresponding to a call of the generated
two-argument C entry followed by return of its signed integer result.
-/
def wrapperFunction
    (mainIdentifier resultIdentifier : Clight.Ident)
    (mainFunction : Clight.Function) :
    Clight.Function where
  returnType := signedIntType
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(resultIdentifier, signedIntType)]
  body :=
    .sequence
      (.call (some resultIdentifier)
        (.variable mainIdentifier
          (ClightSemantics.functionType mainFunction))
        callArguments)
      (.return
        (some (.tempVariable resultIdentifier signedIntType)))

/--
The program `program` with
`wrapperFunction mainIdentifier resultIdentifier mainFunction` prepended to its
definitions as the internal function `wrapperIdentifier`, and
`wrapperIdentifier` as its `main`.
-/
def adaptProgram
    (program : Clight.ProgramInput)
    (wrapperIdentifier resultIdentifier : Clight.Ident)
    (mainIdentifier : Clight.Ident)
    (mainFunction : Clight.Function) :
    Clight.ProgramInput :=
  { program with
    definitions :=
      (wrapperIdentifier,
        .function
          (.internal
            (wrapperFunction mainIdentifier resultIdentifier
              mainFunction))) ::
        program.definitions
    main := wrapperIdentifier }

/--
A fresh wrapper identifier, a result temporary and the exact generated `main`
and `run_main` occurrences, which determine the adapted whole program.
-/
structure Certificate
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
        output resolved runtime context header main) where
  occurrence : MainOccurrence executable
  runMainOccurrence : RunMainOccurrence executable
  wrapperIdentifier : Clight.Ident
  resultIdentifier : Clight.Ident
  wrapperFresh :
    wrapperIdentifier ∉
      executable.assembled.program.definitions.map Prod.fst

/--
The `Certificate` of `executable` with the occurrences chosen by
`MainOccurrence.select` and `RunMainOccurrence.select`, the wrapper identifier
`wrapperIdentifier`, fresh for the assembled program, and the result temporary
`resultIdentifier`.
-/
noncomputable def Certificate.ofExecutable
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
        output resolved runtime context header main)
    (wrapperIdentifier resultIdentifier : Clight.Ident)
    (wrapperFresh :
      wrapperIdentifier ∉
        executable.assembled.program.definitions.map Prod.fst) :
    Certificate executable where
  occurrence := MainOccurrence.select executable
  runMainOccurrence := RunMainOccurrence.select executable
  wrapperIdentifier := wrapperIdentifier
  resultIdentifier := resultIdentifier
  wrapperFresh := wrapperFresh

/--
The wrapper function of a certificate: `wrapperFunction` for the selected
generated `main` and the result temporary of the certificate.
-/
def Certificate.wrapper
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
    (certificate : Certificate executable) :
    Clight.Function :=
  wrapperFunction certificate.occurrence.identifier
    certificate.resultIdentifier
    certificate.occurrence.loweredFunction.function

/--
The adapted program of a certificate: `adaptProgram` of the assembled program,
with the wrapper at `wrapperIdentifier` as `main`.
-/
def Certificate.program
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
    (certificate : Certificate executable) :
    Clight.ProgramInput :=
  adaptProgram executable.assembled.program
    certificate.wrapperIdentifier certificate.resultIdentifier
    certificate.occurrence.identifier
    certificate.occurrence.loweredFunction.function

/--
The wrapper function of a certificate takes no parameters and returns `signedIntType`, with the
default calling convention.
-/
@[simp]
theorem Certificate.wrapperFunctionType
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
    (certificate : Certificate executable) :
    ClightSemantics.functionType certificate.wrapper =
      .function [] signedIntType
        Clight.defaultCallingConvention := by
  rfl

/--
The definition names of the adapted program are pairwise distinct: the wrapper
identifier is fresh and the names of the assembled program are distinct.
-/
theorem Certificate.definitionNamesNodup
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
    (certificate : Certificate executable) :
    (certificate.program.definitions.map Prod.fst).Nodup := by
  simpa [Certificate.program, adaptProgram] using
    List.nodup_cons.mpr
      ⟨certificate.wrapperFresh,
        executable.assembled.definitionNamesNodup⟩

/--
The wrapper is an internal function definition of the adapted program, at
`wrapperIdentifier`.
-/
theorem Certificate.wrapperDefinition_mem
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
    (certificate : Certificate executable) :
    (certificate.wrapperIdentifier,
      .function (.internal certificate.wrapper)) ∈
        certificate.program.definitions := by
  simp [Certificate.program, Certificate.wrapper, adaptProgram]

/--
The selected lowered generated `main` remains an internal function definition of
the adapted program, at its identifier.
-/
theorem Certificate.mainDefinition_mem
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
    (certificate : Certificate executable) :
    (certificate.occurrence.identifier,
      .function
        (.internal certificate.occurrence.loweredFunction.function)) ∈
      certificate.program.definitions := by
  simp only [Certificate.program, adaptProgram, List.mem_cons]
  exact Or.inr certificate.occurrence.definitionMember

/--
The selected exact `run_main` callback remains present after the standard
process wrapper is prepended.
-/
theorem Certificate.runMainDefinition_mem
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
    (certificate : Certificate executable) :
    (certificate.runMainOccurrence.identifier,
      .function
        (.internal
          certificate.runMainOccurrence.loweredFunction.function)) ∈
      certificate.program.definitions := by
  simp only [Certificate.program, adaptProgram, List.mem_cons]
  exact Or.inr certificate.runMainOccurrence.definitionMember

/--
Every definition from the assembled generated program remains present after
the standard process wrapper is prepended.
-/
theorem Certificate.originalDefinition_mem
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
    (certificate : Certificate executable)
    {definition : Clight.Ident × Clight.GlobDef}
    (member :
      definition ∈ executable.assembled.program.definitions) :
    definition ∈ certificate.program.definitions := by
  simp only [Certificate.program, adaptProgram, List.mem_cons]
  exact Or.inr member

/--
Any exact function supplied by the reconstructed runtime-header boundary
resolves through the adapted program's global environment.
-/
noncomputable def Certificate.headerFunctionResolution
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
    {memory : model.Memory}
    (certificate : Certificate executable)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {identifier : Clight.Ident}
    {function : Clight.Fundef}
    (member :
      (identifier, .function function) ∈ header.definitions) :
    LeanObjectTagClight.ProgramFundefResolution
      model memory identifier function :=
  laws.resolveFunctionMemberWithoutLocals
    certificate.definitionNamesNodup
    (certificate.originalDefinition_mem
      (executable.assembled.headerDefinition_mem member))

/--
Every exact lowered function declaration retained by assembly remains an
exact declaration occurrence in the adapted program.
-/
theorem Certificate.originalFunctionDeclaration_mem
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
    (certificate : Certificate executable)
    {declaration : Surface.FunctionDeclaration}
    (member :
      ToClight.LoweredFunctionDeclarationMember context declaration
        executable.assembled.program.definitions) :
    ToClight.LoweredFunctionDeclarationMember context declaration
      certificate.program.definitions := by
  obtain ⟨definition, lowering, definitionMember⟩ := member
  exact
    ⟨definition, lowering,
      certificate.originalDefinition_mem definitionMember⟩

/--
Global-environment laws for the actual adapted program resolve any function
declaration inherited from the assembled generated program.
-/
noncomputable def Certificate.originalFunctionDeclarationResolution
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
    {memory : model.Memory}
    (certificate : Certificate executable)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {declaration : Surface.FunctionDeclaration}
    (member :
      ToClight.LoweredFunctionDeclarationMember context declaration
        executable.assembled.program.definitions) :
    Program.AssembledFunctionDeclarationResolution model context
      declaration certificate.program.definitions memory :=
  Program.AssembledFunctionDeclarationResolution.ofMember laws
    certificate.definitionNamesNodup
    (certificate.originalFunctionDeclaration_mem member)

/--
Under global-environment laws for the adapted program, the wrapper resolves as
the internal definition at `wrapperIdentifier`.
-/
noncomputable def Certificate.wrapperResolution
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
    {memory : model.Memory}
    (certificate : Certificate executable)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory) :
    LeanObjectTagClight.InternalDefinitionResolution model
      certificate.wrapperIdentifier certificate.wrapper :=
  laws.internalDefinitionResolution certificate.definitionNamesNodup
    certificate.wrapperIdentifier certificate.wrapper
    certificate.wrapperDefinition_mem

/--
Under global-environment laws for the adapted program, the selected lowered
generated `main` resolves as the internal definition at its identifier.
-/
noncomputable def Certificate.mainResolution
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
    {memory : model.Memory}
    (certificate : Certificate executable)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory) :
    LeanObjectTagClight.InternalDefinitionResolution model
      certificate.occurrence.identifier
      certificate.occurrence.loweredFunction.function :=
  laws.internalDefinitionResolution certificate.definitionNamesNodup
    certificate.occurrence.identifier
    certificate.occurrence.loweredFunction.function
    certificate.mainDefinition_mem

/--
Resolve the exact generated `run_main` callback through the adapted program's
global environment.
-/
noncomputable def Certificate.runMainResolution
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
    {memory : model.Memory}
    (certificate : Certificate executable)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory) :
    LeanObjectTagClight.InternalDefinitionResolution model
      certificate.runMainOccurrence.identifier
      certificate.runMainOccurrence.loweredFunction.function :=
  laws.internalDefinitionResolution certificate.definitionNamesNodup
    certificate.runMainOccurrence.identifier
    certificate.runMainOccurrence.loweredFunction.function
    certificate.runMainDefinition_mem

/--
Entering the wrapper with no arguments, in any memory, allocates no variable,
binds no parameter and leaves the memory unchanged: the body starts in the empty
local environment with the undefined temporaries of the wrapper
(`FunctionEntry1`).
-/
theorem Certificate.wrapperFunctionEntry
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
    (certificate : Certificate executable)
    (allocator : ClightSemantics.LocalAllocator model)
    (memory : model.Memory) :
    ClightSemantics.FunctionEntry1 model allocator certificate.wrapper []
      memory (ClightSemantics.emptyLocalEnvironment model)
      (ClightSemantics.createUndefinedTemps model
        certificate.wrapper.temporaries)
      memory := by
  refine .intro memory ?_ ?_ ?_ rfl
  · simp [Certificate.wrapper, wrapperFunction]
  · simpa [Certificate.wrapper, wrapperFunction] using
      (ClightSemantics.AllocateVariables.nil
        (model := model) (allocator := allocator)
        (ClightSemantics.emptyLocalEnvironment model) memory)
  · exact ClightSemantics.BindParameters.nil
      (model := model)
      (locals := ClightSemantics.emptyLocalEnvironment model) memory

/--
The semantic evidence left after the wrapper's entry and global lookup are
derived from the adapted program. It contains the actual two-argument
evaluation, execution of the retained generated entry, and return cleanup.
-/
structure ExecutionResources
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
    (certificate : Certificate executable)
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory) where
  initialMemory_eq :
    model.initialMemory certificate.program = some initialMemory
  globalLaws :
    LeanObjectTagClight.ProgramGlobalEnvironmentLaws
      model certificate.program initialMemory
  argumentValues : List model.Value
  classifyMain :
    model.classifyFunction
        (ClightSemantics.functionType
          certificate.occurrence.loweredFunction.function) =
      some
        (certificate.occurrence.loweredFunction.function.parameters.map
          Prod.snd,
        certificate.occurrence.loweredFunction.function.returnType,
        certificate.occurrence.loweredFunction.function.callingConvention)
  evaluateArguments :
    ClightSemantics.EvalExprList model
      (ClightSemantics.emptyLocalEnvironment model)
      (ClightSemantics.createUndefinedTemps model
        certificate.wrapper.temporaries)
      initialMemory callArguments
        (certificate.occurrence.loweredFunction.function.parameters.map
          Prod.snd)
        argumentValues
  resultBits : UInt32
  mainMemory : model.Memory
  mainTraces : List model.Trace
  executeMain :
    ClightSemantics.Steps model
      (ClightSemantics.functionEntry1 model allocator)
      (.calling
        (.internal certificate.occurrence.loweredFunction.function)
        argumentValues
        (.call (some certificate.resultIdentifier)
          certificate.wrapper
          (ClightSemantics.emptyLocalEnvironment model)
          (ClightSemantics.createUndefinedTemps model
            certificate.wrapper.temporaries)
          (.sequence
            (.return
              (some
                (.tempVariable certificate.resultIdentifier
                  signedIntType)))
            .stop))
        initialMemory)
      mainTraces
      (.executing certificate.wrapper .skip
        (.sequence
          (.return
            (some
              (.tempVariable certificate.resultIdentifier
                signedIntType)))
          .stop)
        (ClightSemantics.emptyLocalEnvironment model)
        ((ClightSemantics.createUndefinedTemps model
            certificate.wrapper.temporaries).set
          certificate.resultIdentifier
          (model.intValue resultBits))
        mainMemory)
  returnCast :
    model.cast (model.intValue resultBits) signedIntType signedIntType
        mainMemory =
      some (model.intValue resultBits)
  finalMemory : model.Memory
  freeWrapperLocals :
    model.freeLocals
        (model.blocksOfLocals
          (ClightSemantics.emptyLocalEnvironment model))
        mainMemory finalMemory

/--
Given `ExecutionResources`, in the empty local environment and the undefined
temporaries of the wrapper, the callee expression of generated `main` evaluates
to the pointer at offset zero of its resolved block (`mainResolution`).
-/
theorem Certificate.mainExpressionEvaluation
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (certificate : Certificate executable)
    (resources :
      ExecutionResources certificate allocator initialMemory) :
    ClightSemantics.EvalExpr model
      (ClightSemantics.emptyLocalEnvironment model)
      (ClightSemantics.createUndefinedTemps model
        certificate.wrapper.temporaries)
      initialMemory
      (.variable certificate.occurrence.identifier
        (ClightSemantics.functionType
          certificate.occurrence.loweredFunction.function))
      (model.pointerValue
        (certificate.mainResolution resources.globalLaws).block
        model.zeroOffset) := by
  let resolution := certificate.mainResolution resources.globalLaws
  exact .lvalue
    (.global rfl resolution.symbol)
    (resources.globalLaws.functionDereference
      certificate.occurrence.loweredFunction.function resolution.block)

/--
Given `ExecutionResources`, the function found at offset zero of the resolved
block of generated `main` is the selected lowered generated `main`.
-/
theorem Certificate.findMainFunction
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (certificate : Certificate executable)
    (resources :
      ExecutionResources certificate allocator initialMemory) :
    model.findFunction
        (model.pointerValue
          (certificate.mainResolution resources.globalLaws).block
          model.zeroOffset) =
      some
        (.internal
          certificate.occurrence.loweredFunction.function) := by
  rw [resources.globalLaws.findFunctionAtZero]
  exact (certificate.mainResolution
    resources.globalLaws).functionPointer

/--
The adapted program starts under standard CompCert 3.18 semantics, calls
Lean's exact generated two-argument entry, and reaches the corresponding
standard integer final state.
-/
theorem Certificate.standardWholeProgramExecution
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
    (certificate : Certificate executable)
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory)
    (resources :
      ExecutionResources certificate allocator initialMemory) :
    ∃ initialState finalState traces,
      ClightSemantics.InitialState model certificate.program initialState ∧
      ClightSemantics.Steps model
        (ClightSemantics.functionEntry1 model allocator)
        initialState traces finalState ∧
      ClightSemantics.FinalState model finalState resources.resultBits := by
  let wrapperResolution :=
    certificate.wrapperResolution resources.globalLaws
  let initialState : ClightSemantics.State model :=
    .calling (.internal certificate.wrapper) [] .stop initialMemory
  let finalState : ClightSemantics.State model :=
    .returning (model.intValue resources.resultBits) .stop
      resources.finalMemory
  let traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
      resources.mainTraces ++
      [model.emptyTrace, model.emptyTrace]
  refine ⟨initialState, finalState, traces, ?_, ?_, ?_⟩
  · exact .main resources.initialMemory_eq
      wrapperResolution.symbol wrapperResolution.functionPointer rfl
  · dsimp only [initialState, finalState, traces]
    clight_steps [certificate.wrapperFunctionEntry allocator initialMemory,
      resources.classifyMain, certificate.mainExpressionEvaluation resources,
      resources.evaluateArguments, certificate.findMainFunction resources,
      resources.executeMain, resources.returnCast,
      resources.freeWrapperLocals]
  · exact .main resources.resultBits resources.finalMemory

end CertiLean.EmitC.EntryAdapter
