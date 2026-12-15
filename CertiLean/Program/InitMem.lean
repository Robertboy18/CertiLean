/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.InitMem.Lowering

/-!
# Initial memory of the generated program

Concrete CompCert `init_mem` for the assembled generated program: the four sections of
`Program.assemble` (CompCert helpers, generated strings, the `lean.h` header boundary and the
lowered definitions) each initialize (`assemble_initialMemoryReady`,
`assemble_initialMemoryReady_of_context`), the generated-main runtime header contributes no
initializer data (`InlineRuntimeHeaderClight.build_initializersReady`), and the complete-program
certificate and the entry adapter fix their initial memories (`Certificate.lp64_initialMemoryReady`,
`Certificate.lp64_initialMemory_exists` in `EmitC.Program` and `EmitC.EntryAdapter`), also for a
certificate assembled against the header without the declarations that its lowered definitions
define (`Certificate.lp64_initialMemory_exists_withoutDefined`).

The facts this file builds on are in three modules it imports: `Program.InitMem.Readback`
(generated strings and byte globals read back as their bytes), `Program.InitMem.Lowering` (the
lowered sections are ready under the static initializer law, which the LP64 context meets) and
`Program.InitMem.Preserved` (a writable `_Bool` global initialized to `0` stays `0` in every
memory that preserves the initialized blocks, and those blocks survive below every local frame).
-/

/-!
## Initial memory for an exact assembled generated-C program

This module composes the four sections of `Program.assemble`: CompCert helper
functions, generated string globals, the explicit preprocessed-header
boundary, and definitions produced by checked Surface-C lowering.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Static initializer readiness supplied by the preprocessed-header boundary. -/
def HeaderInitializersReady
    (environment : Environment)
    (header : Program.HeaderBoundary) :
    Prop :=
  DefinitionsInitializersReady environment header.definitions

/-- One successfully lowered CompCert helper is a function definition. -/
theorem lowerHelper_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (helper : Program.HelperType)
    (lowered : Clight.Ident × Clight.GlobDef)
    (lowering :
      Program.lowerHelper context helper = .ok lowered) :
    DefinitionInitializersReady environment lowered := by
  unfold Program.lowerHelper at lowering
  cases identifierLookup : context.identifier helper.name with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      simp only [identifierLookup, Pure.pure, Except.pure] at lowering
      injection lowering with lowered_eq
      subst lowered
      trivial

/-- A successful monadic lowering of helper declarations is initializer-ready. -/
theorem lowerHelpers_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    {helpers : List Program.HelperType}
    {lowered : List (Clight.Ident × Clight.GlobDef)}
    (lowering :
      helpers.mapM (Program.lowerHelper context) = .ok lowered) :
    DefinitionsInitializersReady environment lowered := by
  induction helpers generalizing lowered with
  | nil =>
      simp only [List.mapM_nil, Pure.pure, Except.pure] at lowering
      injection lowering with lowered_eq
      subst lowered
      intro entry member
      simp at member
  | cons helper helpers inductionHypothesis =>
      rw [List.mapM_cons] at lowering
      cases headLowering : Program.lowerHelper context helper with
      | error error =>
          simp only [headLowering, Bind.bind, Except.bind] at lowering
          cases lowering
      | ok loweredHelper =>
          simp only [headLowering, Bind.bind, Except.bind] at lowering
          cases tailLowering :
              helpers.mapM (Program.lowerHelper context) with
          | error error =>
              simp only [tailLowering] at lowering
              cases lowering
          | ok loweredHelpers =>
              simp only [tailLowering, Pure.pure, Except.pure] at lowering
              injection lowering with lowered_eq
              subst lowered
              exact
                definitionsInitializersReady_cons environment
                  (lowerHelper_initializersReady
                    environment context helper loweredHelper headLowering)
                  (inductionHypothesis tailLowering)

/-- The fixed helper section produced by successful assembly is ready. -/
theorem helperDefinitions_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (lowering :
      Program.helperDefinitions context = .ok definitions) :
    DefinitionsInitializersReady environment definitions := by
  unfold Program.helperDefinitions at lowering
  cases typesLowering : Program.helperTypes context with
  | error error =>
      simp only [typesLowering, Bind.bind, Except.bind] at lowering
      cases lowering
  | ok helpers =>
      simp only [typesLowering, Bind.bind, Except.bind] at lowering
      exact
        lowerHelpers_initializersReady
          environment context lowering

/--
Successful exact program assembly satisfies CompCert's initial-memory premise.
Generated helper and string sections are unconditional; the header and exact
Surface global definitions retain explicit static certificates.
-/
theorem assemble_initialMemoryReady
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (unit : Surface.TranslationUnit)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : Program.StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    (lowering :
      ToClight.lowerTranslationUnit context unit = .ok lowered)
    (headerReady :
      HeaderInitializersReady (ofProgram program) header)
    (globalsReady :
      TranslationUnitGlobalInitializersReady
        (ofProgram program) context unit)
    (assembled :
      Program.assemble context header lowered strings main =
        .ok program) :
    InitialMemoryReady program := by
  unfold Program.assemble at assembled
  cases helpersLowering :
      Program.helperDefinitions context with
  | error error =>
      simp only [helpersLowering, Bind.bind, Except.bind] at assembled
      cases assembled
  | ok helpers =>
      simp only [helpersLowering, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at assembled
      split at assembled
      · cases assembled
        have helpersReady :
            DefinitionsInitializersReady
              (ofProgram {
                compositeTypes := header.compositeTypes
                definitions :=
                  helpers ++ strings.ordered ++
                    header.definitions ++
                    Program.withoutRepeatedDeclarations header.definitions lowered.definitions
                publicNames :=
                  (helpers.map Prod.fst ++
                    header.publicInDefinitionOrder ++
                    lowered.publicNames.reverse).reverse
                main := main
              })
              helpers :=
          helperDefinitions_initializersReady
            (ofProgram {
              compositeTypes := header.compositeTypes
              definitions :=
                helpers ++ strings.ordered ++
                  header.definitions ++
                    Program.withoutRepeatedDeclarations header.definitions lowered.definitions
              publicNames :=
                (helpers.map Prod.fst ++
                  header.publicInDefinitionOrder ++
                  lowered.publicNames.reverse).reverse
              main := main
            })
            context helpersLowering
        have generatedStringsReady :
            DefinitionsInitializersReady
              (ofProgram {
                compositeTypes := header.compositeTypes
                definitions :=
                  helpers ++ strings.ordered ++
                    header.definitions ++
                    Program.withoutRepeatedDeclarations header.definitions lowered.definitions
                publicNames :=
                  (helpers.map Prod.fst ++
                    header.publicInDefinitionOrder ++
                    lowered.publicNames.reverse).reverse
                main := main
              })
              lowered.stringGlobals :=
          lowerTranslationUnit_stringGlobals_initializersReady
            (ofProgram {
              compositeTypes := header.compositeTypes
              definitions :=
                helpers ++ strings.ordered ++
                  header.definitions ++
                    Program.withoutRepeatedDeclarations header.definitions lowered.definitions
              publicNames :=
                (helpers.map Prod.fst ++
                  header.publicInDefinitionOrder ++
                  lowered.publicNames.reverse).reverse
              main := main
            })
            context lowering
        have orderedStringsReady :
            DefinitionsInitializersReady
              (ofProgram {
                compositeTypes := header.compositeTypes
                definitions :=
                  helpers ++ strings.ordered ++
                    header.definitions ++
                    Program.withoutRepeatedDeclarations header.definitions lowered.definitions
                publicNames :=
                  (helpers.map Prod.fst ++
                    header.publicInDefinitionOrder ++
                    lowered.publicNames.reverse).reverse
                main := main
              })
              strings.ordered :=
          generatedStringsReady.perm strings.permutation
        have loweredReady :
            DefinitionsInitializersReady
              (ofProgram {
                compositeTypes := header.compositeTypes
                definitions :=
                  helpers ++ strings.ordered ++
                    header.definitions ++
                    Program.withoutRepeatedDeclarations header.definitions lowered.definitions
                publicNames :=
                  (helpers.map Prod.fst ++
                    header.publicInDefinitionOrder ++
                    lowered.publicNames.reverse).reverse
                main := main
              })
              lowered.definitions :=
          lowerTranslationUnit_definitions_initializersReady
            (ofProgram {
              compositeTypes := header.compositeTypes
              definitions :=
                helpers ++ strings.ordered ++
                  header.definitions ++
                    Program.withoutRepeatedDeclarations header.definitions lowered.definitions
              publicNames :=
                (helpers.map Prod.fst ++
                  header.publicInDefinitionOrder ++
                  lowered.publicNames.reverse).reverse
              main := main
            })
            context globalsReady lowering
        have helpersAndStringsReady :=
          definitionsInitializersReady_append _
            helpersReady orderedStringsReady
        have helpersStringsAndHeaderReady :=
          definitionsInitializersReady_append _
            helpersAndStringsReady headerReady
        exact
          definitionsInitializersReady_append _
            helpersStringsAndHeaderReady fun entry member =>
              loweredReady entry ((Program.withoutRepeatedDeclarations_sublist _ _).subset member)
      · cases assembled

/-- Every name of a lowered definition has a symbol in the environment of the assembled program. -/
theorem assemble_findSymbol_of_mem_lowered
    {context : ToClight.Context} {header : Program.HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit}
    {strings : Program.StringGlobalOrder lowered.stringGlobals} {main : Clight.Ident}
    {program : Clight.ProgramInput}
    (assembled : Program.assemble context header lowered strings main = .ok program)
    {identifier : Clight.Ident} (member : identifier ∈ lowered.definitions.map Prod.fst) :
    ∃ block, (ofProgram program).findSymbol identifier = some block := by
  unfold Program.assemble at assembled
  cases helpersLowering : Program.helperDefinitions context with
  | error error =>
      simp only [helpersLowering, Bind.bind, Except.bind] at assembled
      cases assembled
  | ok helpers =>
      simp only [helpersLowering, Bind.bind, Except.bind, Pure.pure, Except.pure] at assembled
      split at assembled
      · cases assembled
        exact ofDefinitions_findSymbol_of_name_mem _ _ identifier
          (Program.mem_names_withoutRepeatedDeclarations
            (by simp only [List.map_append, List.mem_append]; exact .inr member))
      · cases assembled

/--
A lowering context whose explicit initializers are aligned discharges the exact Surface-global
premise: the addresses they take name lowered definitions, which the assembled program defines.
-/
theorem assemble_initialMemoryReady_of_context
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (unit : Surface.TranslationUnit)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : Program.StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    (lowering :
      ToClight.lowerTranslationUnit context unit = .ok lowered)
    (headerReady :
      HeaderInitializersReady (ofProgram program) header)
    (contextAligned : ClightContextInitializersAligned context)
    (assembled :
      Program.assemble context header lowered strings main =
        .ok program) :
    InitialMemoryReady program :=
  assemble_initialMemoryReady
    context header unit lowered strings main program lowering headerReady
      (translationUnitGlobalInitializersReady_of_aligned (ofProgram program) context
        contextAligned lowering fun _ member => assemble_findSymbol_of_mem_lowered assembled member)
      assembled

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Static initialization of the generated-main runtime header

`GeneratedMain.InlineRuntimeHeaderClight.build` emits only function
definitions: six fixed reconstructed helpers, the `lean.h` inline helpers that
generated `main` calls, and the lowered external declarations. Consequently
this header contributes no global initializer-data obligation to the completed
generated-C program.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- One successfully lowered runtime external is initializer-ready. -/
theorem runtimeHeaderLowerExternal_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (specification : RuntimeHeaderClight.ExternalSpec)
    (definition : Clight.Ident × Clight.GlobDef)
    (lowering :
      RuntimeHeaderClight.lowerExternal context specification =
        .ok definition) :
    DefinitionInitializersReady environment definition := by
  unfold RuntimeHeaderClight.lowerExternal at lowering
  cases identifier_eq : context.identifier specification.name with
  | none =>
      simp only [identifier_eq] at lowering
      cases lowering
  | some identifier =>
      simp only [identifier_eq, Pure.pure, Except.pure] at lowering
      injection lowering with definition_eq
      subst definition
      trivial

/--
A successful monadic lowering of runtime external declarations emits only
initializer-ready function definitions.
-/
theorem runtimeHeaderLowerExternals_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    {specifications : List RuntimeHeaderClight.ExternalSpec}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (lowering :
      specifications.mapM
          (RuntimeHeaderClight.lowerExternal context) =
        .ok definitions) :
    DefinitionsInitializersReady environment definitions := by
  induction specifications generalizing definitions with
  | nil =>
      simp only [List.mapM_nil, Pure.pure, Except.pure] at lowering
      injection lowering with definitions_eq
      subst definitions
      intro entry member
      simp at member
  | cons specification specifications inductionHypothesis =>
      rw [List.mapM_cons] at lowering
      cases headLowering :
          RuntimeHeaderClight.lowerExternal context specification with
      | error error =>
          simp only [headLowering, Bind.bind, Except.bind] at lowering
          cases lowering
      | ok definition =>
          simp only [headLowering, Bind.bind, Except.bind] at lowering
          cases tailLowering :
              specifications.mapM
                (RuntimeHeaderClight.lowerExternal context) with
          | error error =>
              simp only [tailLowering] at lowering
              cases lowering
          | ok definitionsTail =>
              simp only [tailLowering, Pure.pure, Except.pure] at lowering
              injection lowering with definitions_eq
              subst definitions
              exact
                definitionsInitializersReady_cons environment
                  (runtimeHeaderLowerExternal_initializersReady
                    environment context specification definition
                    headLowering)
                  (inductionHypothesis tailLowering)

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
Every header that `build` produces is initializer-ready in every global
environment: all of its definitions are functions.
-/
theorem build_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    HeaderInitializersReady environment header := by
  lowering_cases built [build]
    with onceCellIds initializationIds literalIds inlineIds
      externalDefinitions
  subst built
  unfold HeaderInitializersReady
  refine
    definitionsInitializersReady_append environment
      (definitionsInitializersReady_append environment
        (definitionsInitializersReady_append environment ?_ ?_) ?_)
      (runtimeHeaderLowerExternals_initializersReady
        environment context hexternalDefinitions)
  · apply definitionsInitializersReady_of_functions
    intro entry member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl⟩
  · have sourceFunctions :
        ∀ source ∈ InlineHeaderClight.definitions inlineIds,
          ∃ function, source.2 = .function function := by
      simp [InlineHeaderClight.definitions, LeanObjectTagClight.definitions,
        ProjectionHeaderClight.definitions,
        InlineHeaderClight.inlineDefinitions]
    apply definitionsInitializersReady_of_functions
    intro entry member
    simp only [Clight1Header.inlineDefinitions,
      Clight1.RestoreLiftedBindings.definitionsWithoutLiftedLocals] at member
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨function, function_eq⟩ := sourceFunctions source sourceMember
    exact ⟨Clight1.RestoreLiftedBindings.fundef [] function, by
      simp [Clight1.RestoreLiftedBindings.definition,
        Clight1.RestoreLiftedBindings.globDef, function_eq]⟩
  · apply definitionsInitializersReady_of_functions
    intro entry member
    simp only [DataRuntimeHeaderClight.exclusiveDefinitions, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact ⟨_, rfl⟩

end CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight

/-!
## Initial memory for certified complete generated-C programs

This module attaches concrete CompCert global initialization to the exact
complete-program certificate. Successful whole-unit lowering and assembly are
already retained by that certificate. A runtime header produced by the exact
builder is automatically ready; the generic theorem therefore needs only the
alignment of the lowering context's explicit initializers. The concrete LP64 context
discharges that final law internally.
-/

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
An exact complete generated-C certificate using a reconstructed runtime header
satisfies CompCert's concrete initial-memory premise.
-/
theorem Certificate.initialMemoryReady_of_runtimeHeader
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          context importedInitializationFunctions =
        .ok header)
    (contextAligned : ClightContextInitializersAligned context) :
    InitialMemoryReady certificate.program :=
  assemble_initialMemoryReady_of_context
    context header certificate.surfaceUnit certificate.clight.lowered
      certificate.strings main certificate.program
      (by
        simpa [Program.Certificate.surfaceUnit] using
          certificate.clight.lower_eq)
      (GeneratedMain.InlineRuntimeHeaderClight.build_initializersReady
        (ofProgram certificate.program) context
        importedInitializationFunctions header headerBuilt)
      contextAligned certificate.assemble_eq

/--
For the concrete LP64 lowering context, successful runtime-header construction
and the complete-program certificate alone construct initial memory.
-/
theorem Certificate.lp64_initialMemoryReady
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    InitialMemoryReady certificate.program :=
  certificate.initialMemoryReady_of_runtimeHeader
    importedInitializationFunctions headerBuilt lp64ClightContext_initializersAligned

/--
The exact LP64 complete generated-C program therefore has a concrete initial
memory with no remaining static initialization premise.
-/
theorem Certificate.lp64_initialMemory_exists
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    ∃ memory,
      initialMemory certificate.program = some memory :=
  initialMemory_exists certificate.program <|
    certificate.lp64_initialMemoryReady
      importedInitializationFunctions headerBuilt

/-- The exact LP64 complete generated-C program assembled against `header.withoutDefined lowered`,
for a header `header` that the inline runtime header construction builds, has a concrete initial
memory: every definition of the filtered header is one of `header`, which is initializer-ready. -/
theorem Certificate.lp64_initialMemory_exists_withoutDefined
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    {lowered : List (Clight.Ident × Clight.GlobDef)}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        LP64ClightContext.context (header.withoutDefined lowered) main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context
          importedInitializationFunctions = .ok header) :
    ∃ memory, initialMemory certificate.program = some memory :=
  initialMemory_exists certificate.program <|
    assemble_initialMemoryReady_of_context LP64ClightContext.context
      (header.withoutDefined lowered) certificate.surfaceUnit certificate.clight.lowered
      certificate.strings main certificate.program
      (by simpa [Program.Certificate.surfaceUnit] using certificate.clight.lower_eq)
      (by
        intro entry member
        exact GeneratedMain.InlineRuntimeHeaderClight.build_initializersReady _ _ _ _ headerBuilt
          entry (List.mem_filter.mp member).1)
      lp64ClightContext_initializersAligned certificate.assemble_eq

end CertiLean.EmitC.Program

/-!
## Initial memory for the exact generated-C entry adapter

The standard CompCert entry adapter prepends one internal wrapper function to
the exact assembled generated program. That insertion changes global block
numbers, so initial memory must be reconstructed for the adapted program
rather than reused from the unwrapped unit. The generic function-prepending
readiness theorem re-resolves every address initializer in the completed
adapted environment.
-/

namespace CertiLean.EmitC.EntryAdapter

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
The exact LP64 process-entry adapter satisfies the concrete initial-memory
premise whenever its underlying runtime header was built successfully.
-/
theorem Certificate.lp64_initialMemoryReady
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    InitialMemoryReady certificate.program :=
  initialMemoryReady_of_function_cons
    (source := executable.assembled.program)
    (target := certificate.program)
    (identifier := certificate.wrapperIdentifier)
    (function := .internal certificate.wrapper)
    (by
      simp [Certificate.program, adaptProgram, Certificate.wrapper])
    certificate.definitionNamesNodup
    (executable.assembled.lp64_initialMemoryReady
      importedInitializationFunctions headerBuilt)

/--
The exact wrapper-augmented LP64 program therefore has its own concrete
CompCert initial memory.
-/
theorem Certificate.lp64_initialMemory_exists
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    ∃ memory,
      initialMemory certificate.program = some memory :=
  initialMemory_exists certificate.program <|
    certificate.lp64_initialMemoryReady
      importedInitializationFunctions headerBuilt

end CertiLean.EmitC.EntryAdapter
