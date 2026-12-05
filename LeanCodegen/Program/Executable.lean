/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Certificate

/-!
# Executable program certificates

`ExecutableCertificate` extends a complete-program certificate with the generated
process entry, whose entry atom is the checked non-Windows `main`. The runtime
initializer is called by the module initializer that `main` selects
(`runtimeInitialization`), never in the compile-time phase. `checkRuntimeDeclarations`
succeeds exactly when `ExecutableRuntimeDeclarationSeparation` holds, that is, when the
`lean_setup_args` and runtime-initializer declarations are not shadowed by function
definitions in the unit or by `ToClight.headerFunctionNames`, and yields a
`CheckedExecutableCertificate`.

The module then locates process entry: these declarations, `run_main` and `main` in
the combined Surface-C unit and in the assembled program, and the module initializer at
the head of the initialization program in the Surface-C unit. `mainFunctionResolution` resolves `main`
through concrete global-environment laws. Generated `main` has two Clight parameters, so
it does not meet the function type required by standard CompCert `Clight.initial_state`,
and the unadapted program has no standard initial state (`not_standardInitialState`).
-/

namespace LeanCodegen.EmitC.Program

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Complete-program assembly whose program entry atom is exactly the checked
generated non-Windows `main` definition.
-/
structure ExecutableCertificate
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (main : Clight.Ident) where
  assembled :
    Certificate moduleName declarationNames output resolved runtime
      context header main
  entryPoint : EntryPointClight.Program
  entryPoint_eq :
    assembled.clight.sections.entryPoint = some entryPoint
  mainIdentifier_eq :
    context.identifier "main" = some main

def ExecutableCertificate.surfaceUnit
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    Surface.TranslationUnit :=
  certificate.assembled.clight.sections.withFunctionSection
    certificate.assembled.clight.source.envelope.functionSection.unit
    context.target.charSignedness

/--
`ToClight.definedFunctionNames` of the combined Surface-C unit: its function definitions, then
`ToClight.headerFunctionNames`.
-/
def ExecutableCertificate.definedFunctionNames
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    List String :=
  ToClight.definedFunctionNames certificate.surfaceUnit.items

/--
The runtime initializer called by the module initializer that generated
`main` selects. Lean 4.35 moved this external call from generated `main` into
the runtime-phase (or all-phase) module initializer.
-/
def ExecutableCertificate.runtimeInitialization
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (_certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    String :=
  Initialization.runtimeInitializationFunction moduleName
    resolved.environment

/--
The phase selected for the module initializer called by generated `main` is
never the compile-time phase, so its section calls the runtime initializer.
-/
theorem ExecutableCertificate.runtimeInitialization?_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    Initialization.runtimeInitialization? moduleName
        resolved.environment
        (if
            resolved.environment.isModule
          then
            .runtime
          else
            .all) =
      some certificate.runtimeInitialization := by
  cases isModule :
      resolved.environment.isModule <;>
    rfl

/--
The names of the `lean_setup_args` declaration of generated process entry and
of the runtime-initializer declaration of the selected module initializer are
not in `definedFunctionNames`: no function definition of the combined
Surface-C unit and no function of `ToClight.headerFunctionNames` shadows them.
-/
structure ExecutableRuntimeDeclarationSeparation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) : Prop where
  setupArgumentsNotDefined :
    certificate.definedFunctionNames.contains "lean_setup_args" =
      false
  runtimeInitializationNotDefined :
    certificate.definedFunctionNames.contains
        certificate.runtimeInitialization =
      false

/--
An executable certificate whose two runtime declarations have been checked
against `definedFunctionNames` of the exact generated unit.
-/
structure CheckedExecutableCertificate
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (main : Clight.Ident) where
  executable :
    ExecutableCertificate moduleName declarationNames output resolved
      runtime context header main
  runtimeDeclarationSeparation :
    ExecutableRuntimeDeclarationSeparation executable

/--
Check that the two runtime declarations survive lowering as external
functions: their names are not in `definedFunctionNames`.
-/
def ExecutableCertificate.checkRuntimeDeclarations
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    Option
      (CheckedExecutableCertificate moduleName declarationNames output
        resolved runtime context header main) :=
  if setupArgumentsNotDefined :
      certificate.definedFunctionNames.contains "lean_setup_args" =
        false then
    if runtimeInitializationNotDefined :
        certificate.definedFunctionNames.contains
            certificate.runtimeInitialization =
          false then
      some {
        executable := certificate
        runtimeDeclarationSeparation := {
          setupArgumentsNotDefined := setupArgumentsNotDefined
          runtimeInitializationNotDefined :=
            runtimeInitializationNotDefined
        }
      }
    else
      none
  else
    none

/--
The executable checker succeeds exactly when both runtime declarations are
separate from the generated unit's function definitions.
-/
theorem ExecutableCertificate.checkRuntimeDeclarations_isSome_iff
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    certificate.checkRuntimeDeclarations.isSome = true ↔
      ExecutableRuntimeDeclarationSeparation certificate := by
  constructor
  · intro checked
    unfold ExecutableCertificate.checkRuntimeDeclarations at checked
    split at checked
    next setupArgumentsNotDefined =>
      split at checked
      next runtimeInitializationNotDefined =>
        exact {
          setupArgumentsNotDefined := setupArgumentsNotDefined
          runtimeInitializationNotDefined :=
            runtimeInitializationNotDefined
        }
      next =>
        simp at checked
    next =>
      simp at checked
  · intro separation
    unfold ExecutableCertificate.checkRuntimeDeclarations
    rw [dite_eq_left separation.setupArgumentsNotDefined]
    rw [dite_eq_left separation.runtimeInitializationNotDefined]
    rfl

/--
The literal `lean_setup_args` declaration occurs in the combined generated
Surface-C unit.
-/
theorem ExecutableCertificate.setupArgumentsDeclaration_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    .functionDeclaration
        (EntryPointClight.setupArgumentsDeclaration
          context.target.charSignedness) ∈
      certificate.surfaceUnit.items := by
  simp [ExecutableCertificate.surfaceUnit,
    Clight.GeneratedSections.withFunctionSection,
    Clight.GeneratedSections.nonWindowsSurfaceUnit,
    certificate.entryPoint_eq,
    EntryPointClight.Program.nonWindowsSurfaceUnit]

/--
The literal runtime-initialization declaration emitted by the selected module
initializer section occurs in the combined generated Surface-C unit.
-/
theorem ExecutableCertificate.initializationDeclaration_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main) :
    .functionDeclaration
        (InitializationClight.runtimeInitializationDeclaration
          certificate.runtimeInitialization) ∈
      certificate.surfaceUnit.items := by
  obtain ⟨head, _, sections_eq, phase_eq⟩ :=
    InitializationClight.build_head_phaseSection
      certificate.assembled.clight.initializationBuild_eq
  obtain ⟨_, _, _, _, _, runtimeInitialization_eq, _, _, _⟩ :=
    InitializationClight.phaseSection_decompose phase_eq
  have sectionMember :
      head ∈
        certificate.assembled.clight.sections.initialization.sections := by
    rw [sections_eq]
    exact List.mem_cons_self
  have initializationMember :=
    InitializationClight.Program.runtimeInitializationDeclaration_mem_of_section
      sectionMember
      (runtimeInitialization_eq.trans
        certificate.runtimeInitialization?_eq)
  simp only [ExecutableCertificate.surfaceUnit,
    Clight.GeneratedSections.withFunctionSection,
    Clight.GeneratedSections.nonWindowsSurfaceUnit,
    certificate.entryPoint_eq, List.mem_append]
  exact Or.inr (Or.inl initializationMember)

/--
Name separation and checked lowering retain the exact `lean_setup_args`
external fundef in the assembled program.
-/
theorem ExecutableCertificate.setupArgumentsAssembledDeclaration_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (separation :
      ExecutableRuntimeDeclarationSeparation certificate) :
    ToClight.LoweredFunctionDeclarationMember context
      (EntryPointClight.setupArgumentsDeclaration
        context.target.charSignedness)
      certificate.assembled.program.definitions :=
  certificate.assembled.surfaceAssembledFunctionDeclaration_mem
    certificate.setupArgumentsDeclaration_mem
    separation.setupArgumentsNotDefined

/--
Name separation and checked lowering retain the exact runtime-initialization
external fundef in the assembled program.
-/
theorem ExecutableCertificate.initializationAssembledDeclaration_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (separation :
      ExecutableRuntimeDeclarationSeparation certificate) :
    ToClight.LoweredFunctionDeclarationMember context
      (InitializationClight.runtimeInitializationDeclaration
        certificate.runtimeInitialization)
      certificate.assembled.program.definitions :=
  certificate.assembled.surfaceAssembledFunctionDeclaration_mem
    certificate.initializationDeclaration_mem
    separation.runtimeInitializationNotDefined

/--
Concrete CompCert global-environment laws resolve the exact external
`lean_setup_args` occurrence retained by the assembled program.
-/
noncomputable def ExecutableCertificate.setupArgumentsResolution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.assembled.program memory)
    (separation :
      ExecutableRuntimeDeclarationSeparation certificate) :
    AssembledFunctionDeclarationResolution model context
      (EntryPointClight.setupArgumentsDeclaration
        context.target.charSignedness)
      certificate.assembled.program.definitions memory :=
  certificate.assembled.functionDeclarationResolutionOfMember laws
    (certificate.setupArgumentsAssembledDeclaration_mem separation)

section CertificateMembers

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
  {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
  (certificate :
    ExecutableCertificate moduleName declarationNames output resolved runtime context header main)

/--
The initialization program begins with the exact module initializer selected
by the generated process-entry program.
-/
theorem ExecutableCertificate.initializationHeadSection :
    ∃ head tail,
      certificate.assembled.clight.sections.initialization.sections =
        head :: tail ∧
      head.functionName =
        certificate.entryPoint.initializationFunction := by
  obtain ⟨declaration, _, entryPointBuild⟩ :=
    certificate.assembled.clight.entryPointBuild_eq
      certificate.entryPoint_eq
  obtain ⟨head, tail, sections_eq, headName⟩ :=
    InitializationClight.build_head_functionName
      certificate.assembled.clight.initializationBuild_eq
  exact
    ⟨head, tail, sections_eq,
      headName.trans
        (EntryPointClight.build_initializationFunction
          entryPointBuild).symm⟩

/--
The literal generated `run_main` callback definition occurs in the combined
checked Surface-C unit.
-/
theorem ExecutableCertificate.runMainFunctionDefinition_mem :
    .functionDefinition
        (EntryPointClight.runMainDefinition certificate.entryPoint
          context.target.charSignedness) ∈
      (certificate.assembled.clight.sections.withFunctionSection
        certificate.assembled.clight.source.envelope.functionSection.unit
        context.target.charSignedness).items := by
  simp [Clight.GeneratedSections.withFunctionSection,
    Clight.GeneratedSections.nonWindowsSurfaceUnit,
    certificate.entryPoint_eq,
    EntryPointClight.Program.nonWindowsSurfaceUnit]

/--
The exact lowered generated `run_main` callback is retained by the final
assembled CompCert program.
-/
theorem ExecutableCertificate.runMainAssembledFunction_mem :
    ToClight.LoweredFunctionDefinitionMember context
      (EntryPointClight.runMainDefinition certificate.entryPoint
        context.target.charSignedness)
      certificate.assembled.program.definitions :=
  certificate.assembled.surfaceAssembledFunction_mem
    certificate.runMainFunctionDefinition_mem

/--
The literal generated two-argument process-entry definition occurs in the
combined checked Surface-C unit.
-/
theorem ExecutableCertificate.mainFunctionDefinition_mem :
    .functionDefinition
        (EntryPointClight.mainDefinition certificate.entryPoint
          context.target.charSignedness) ∈
      (certificate.assembled.clight.sections.withFunctionSection
        certificate.assembled.clight.source.envelope.functionSection.unit
        context.target.charSignedness).items := by
  simp [Clight.GeneratedSections.withFunctionSection,
    Clight.GeneratedSections.nonWindowsSurfaceUnit,
    certificate.entryPoint_eq,
    EntryPointClight.Program.nonWindowsSurfaceUnit]

/--
The exact lowered generated process-entry function is retained by the final
assembled CompCert program.
-/
theorem ExecutableCertificate.mainAssembledFunction_mem :
    ToClight.LoweredFunctionDefinitionMember context
      (EntryPointClight.mainDefinition certificate.entryPoint
        context.target.charSignedness)
      certificate.assembled.program.definitions :=
  certificate.assembled.surfaceAssembledFunction_mem
    certificate.mainFunctionDefinition_mem

end CertificateMembers

/--
Concrete global-environment laws resolve the exact generated `main`
occurrence whose atom is stored in `prog_main`.
-/
noncomputable def ExecutableCertificate.mainFunctionResolution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.assembled.program memory) :
    LeanObjectTagClight.AssembledFunctionResolution model context
      (EntryPointClight.mainDefinition certificate.entryPoint
        context.target.charSignedness)
      certificate.assembled.program.definitions :=
  certificate.assembled.functionResolutionOfMember laws
    certificate.mainAssembledFunction_mem

theorem ExecutableCertificate.mainResolutionIdentifier_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.assembled.program memory) :
    (certificate.mainFunctionResolution laws).identifier = main := by
  have identifier_eq :=
    (certificate.mainFunctionResolution laws).identifier_eq
  rw [show
      (EntryPointClight.mainDefinition certificate.entryPoint
        context.target.charSignedness).name = "main" by rfl,
    certificate.mainIdentifier_eq] at identifier_eq
  exact Option.some.inj identifier_eq |>.symm

/--
The exact generated process-entry function selected from the complete
program has two Clight parameters.
-/
theorem ExecutableCertificate.mainParameterCount
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.assembled.program memory) :
    (certificate.mainFunctionResolution laws).loweredFunction.function.parameters.length =
      2 := by
  have count :=
    lowerFunction_parameterCount
      (certificate.mainFunctionResolution laws).lowering_eq
  simpa [EntryPointClight.mainDefinition] using count

/--
Consequently, the generated process-entry occurrence cannot itself meet the
zero-argument function-type premise of standard CompCert 3.18
`Clight.initial_state`.
-/
theorem ExecutableCertificate.mainFunctionType_ne_standardInitial
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.assembled.program memory) :
    ClightSemantics.functionType
        (certificate.mainFunctionResolution laws).loweredFunction.function ≠
      .function [] (.int .i32 .signed Clight.noAttr)
        Clight.defaultCallingConvention := by
  intro type_eq
  unfold ClightSemantics.functionType at type_eq
  have parameterTypes_eq :
      (certificate.mainFunctionResolution laws).loweredFunction.function.parameters.map
          Prod.snd = [] := by
    injection type_eq
  have parameterCount_eq :
      (certificate.mainFunctionResolution laws).loweredFunction.function.parameters.length =
        0 := by
    simpa only [List.length_map, List.length_nil] using
      congrArg List.length parameterTypes_eq
  rw [certificate.mainParameterCount laws] at parameterCount_eq
  contradiction

/--
The unadapted complete generated program has no state satisfying standard
CompCert 3.18 `Clight.initial_state`. Its selected `prog_main` occurrence is
the two-argument generated entry proved above.
-/
theorem ExecutableCertificate.not_standardInitialState
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {lawMemory : model.Memory}
    (certificate :
      ExecutableCertificate moduleName declarationNames output resolved
        runtime context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.assembled.program lawMemory)
    (state : ClightSemantics.State model) :
    ¬ClightSemantics.InitialState model
      certificate.assembled.program state := by
  intro initial
  cases initial with
  | @main initialMemory initialBlock initialFunction hmemory symbol
      functionPointer type =>
      let selection := certificate.mainFunctionResolution laws
      have selectedIdentifier :
          selection.identifier = certificate.assembled.program.main := by
        rw [certificate.assembled.programMain_eq]
        exact certificate.mainResolutionIdentifier_eq laws
      have selectedSymbol :
          model.findSymbol certificate.assembled.program.main =
            some selection.resolution.block := by
        rw [← selectedIdentifier]
        exact selection.resolution.symbol
      rw [selectedSymbol] at symbol
      injection symbol with block_eq
      subst initialBlock
      rw [selection.resolution.functionPointer] at functionPointer
      injection functionPointer with function_eq
      subst initialFunction
      exact certificate.mainFunctionType_ne_standardInitial laws type

end LeanCodegen.EmitC.Program
