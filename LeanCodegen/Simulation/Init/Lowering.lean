/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.Body

/-!
# Lowering of the selected module initializer

The static decomposition of the module initializer that generated `main` calls.
`SelectedOccurrence` fixes the phase-specific initializer in the assembled program with
its Surface section and checked lowering, and `SelectedFlagOccurrence` and
`SelectedFlagLoweringData` fix the initialization flag emitted beside it and its
writable global record. `PhaseBodyShape` retains the literal action sequence; further
lemmas fix the `uint8_t` parameter `builtin`, show that the statement tail declares no
automatics, and decompose checked statement chains.

`LoweringData` decomposes the checked lowering. `BodyLoweringData` separates the `res`
declaration from the statements, and `PhaseBodyLoweringData` isolates the guard, the
flag write and the runtime-initializer call (`RuntimeInitializationLoweringData`).
`PhaseBodyRemainderLoweringData` divides the rest into imported initializer calls, local
IR actions and the final return. Each imported call is a three-statement group
(`ImportedCallLoweringData`, recursively `ImportedCallsLoweringData`) that preserves
both local bindings, and `FinalReturnLoweringData` inverts the terminal return.
-/

namespace LeanCodegen.EmitC.InitializationSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

open GeneratedMainSimulation

/--
The exact phase-specific module initializer selected by generated `main`,
including its Surface section, checked Clight lowering, and occurrence in the
assembled program.
-/
structure SelectedOccurrence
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
  initializer : InitializationClight.Section
  identifier : Clight.Ident
  inputStringTable : ToClight.StringTable
  loweredFunction : ToClight.LoweredFunction
  sectionTail : List InitializationClight.Section
  functionName_eq :
    initializer.functionName = executable.entryPoint.initializationFunction
  sections_eq :
    executable.assembled.clight.sections.initialization.sections =
      initializer :: sectionTail
  identifier_eq :
    context.identifier initializer.functionName = some identifier
  lowering_eq :
    ToClight.lowerFunction context initializer.functionDefinition
        inputStringTable =
      .ok loweredFunction
  definitionMember :
    (identifier,
      .function (.internal loweredFunction.function)) ∈
        executable.assembled.program.definitions

/--
Select the occurrence already certified by complete-program assembly.
-/
theorem SelectedOccurrence.nonempty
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
    Nonempty (SelectedOccurrence executable) := by
  obtain ⟨initializer, sectionTail, sections_eq, functionName_eq⟩ :=
    executable.initializationHeadSection
  have sectionMember :
      initializer ∈
        executable.assembled.clight.sections.initialization.sections := by
    rw [sections_eq]
    exact List.mem_cons_self
  have initializationMember :=
    InitializationClight.Program.functionDefinition_mem_of_section
      sectionMember
  have surfaceMember :
      .functionDefinition initializer.functionDefinition ∈
        executable.surfaceUnit.items := by
    simp only [Program.ExecutableCertificate.surfaceUnit,
      Clight.GeneratedSections.withFunctionSection,
      Clight.GeneratedSections.nonWindowsSurfaceUnit,
      executable.entryPoint_eq, List.mem_append]
    exact Or.inr (Or.inl initializationMember)
  obtain ⟨identifier, inputStringTable, loweredFunction, identifier_eq,
      lowering_eq, definitionMember⟩ :=
    executable.assembled.surfaceAssembledFunction_mem surfaceMember
  exact ⟨{
    initializer
    identifier
    inputStringTable
    loweredFunction
    sectionTail
    functionName_eq
    sections_eq
    identifier_eq
    lowering_eq
    definitionMember
  }⟩

/-- The selected module initializer of an executable certificate, chosen from `SelectedOccurrence.nonempty`. -/
noncomputable def SelectedOccurrence.ofExecutable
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
    SelectedOccurrence executable :=
  Classical.choice (SelectedOccurrence.nonempty executable)

/--
The exact static initialization flag emitted beside the selected module
initializer, together with its checked lowering and final assembled
occurrence.
-/
structure SelectedFlagOccurrence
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
    (occurrence : SelectedOccurrence executable) where
  loweredDefinition : Clight.Ident × Clight.GlobDef
  lowering_eq :
    ToClight.lowerGlobalDefinition context {
      linkage := .internal
      const := false
      type := .bool
      name := occurrence.initializer.initialized
      initializer := some (.expression (InitializationClight.integer 0))
    } = .ok loweredDefinition
  definitionMember :
    loweredDefinition ∈ executable.assembled.program.definitions

/--
Select the exact assembled global occurrence contributed by the same
initialization section as the selected function.
-/
theorem SelectedFlagOccurrence.nonempty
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
    (occurrence : SelectedOccurrence executable) :
    Nonempty (SelectedFlagOccurrence occurrence) := by
  have sectionMember :
      occurrence.initializer ∈
        executable.assembled.clight.sections.initialization.sections := by
    rw [occurrence.sections_eq]
    exact List.mem_cons_self
  have initializationMember :=
    InitializationClight.Program.globalDefinition_mem_of_section
      sectionMember
  have surfaceMember :
      .globalDefinition {
        linkage := .internal
        const := false
        type := .bool
        name := occurrence.initializer.initialized
        initializer :=
          some (.expression (InitializationClight.integer 0))
      } ∈ executable.surfaceUnit.items := by
    simp only [Program.ExecutableCertificate.surfaceUnit,
      Clight.GeneratedSections.withFunctionSection,
      Clight.GeneratedSections.nonWindowsSurfaceUnit,
      executable.entryPoint_eq, List.mem_append]
    exact Or.inr (Or.inl initializationMember)
  obtain ⟨loweredDefinition, lowering_eq, definitionMember⟩ :=
    executable.assembled.surfaceAssembledGlobal_mem surfaceMember
  exact ⟨{
    loweredDefinition
    lowering_eq
    definitionMember
  }⟩

/-- The initialization flag occurrence of the selected initializer, chosen from `SelectedFlagOccurrence.nonempty`. -/
noncomputable def SelectedOccurrence.flag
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
    (occurrence : SelectedOccurrence executable) :
    SelectedFlagOccurrence occurrence :=
  Classical.choice (SelectedFlagOccurrence.nonempty occurrence)

/--
The successful lowering of the selected initialization flag determines its
exact Clight identifier, initializer data, and writable global-variable
record.
-/
structure SelectedFlagLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (flag : SelectedFlagOccurrence occurrence) where
  identifier : Clight.Ident
  initializers : List Clight.InitData
  identifier_eq :
    context.identifier occurrence.initializer.initialized =
      some identifier
  initializer_eq :
    context.globalInitializer {
      linkage := .internal
      const := false
      type := .bool
      name := occurrence.initializer.initialized
      initializer :=
        some (.expression (InitializationClight.integer 0))
    } = some initializers
  loweredDefinition_eq :
    flag.loweredDefinition =
      (identifier,
        .variable {
          info := .int .ibool .unsigned Clight.noAttr
          initializers := initializers
          readonly := false
          volatile := false
        })

/--
Recover the concrete Clight global-variable record from the selected
successful lowering.
-/
theorem SelectedFlagLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (flag : SelectedFlagOccurrence occurrence) :
    Nonempty (SelectedFlagLoweringData flag) := by
  have lowering := flag.lowering_eq
  unfold ToClight.lowerGlobalDefinition at lowering
  cases identifierLookup :
      context.identifier occurrence.initializer.initialized with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      cases initializerLookup :
          context.globalInitializer {
            linkage := .internal
            const := false
            type := .bool
            name := occurrence.initializer.initialized
            initializer :=
              some (.expression (InitializationClight.integer 0))
          } with
      | none =>
          simp [identifierLookup, ToClight.ofType, initializerLookup,
            Functor.map, Except.map]
            at lowering
      | some initializers =>
          simp [identifierLookup, ToClight.ofType, initializerLookup,
            Pure.pure, Except.pure, Bind.bind, Except.bind] at lowering
          exact ⟨{
            identifier
            initializers
            identifier_eq := identifierLookup
            initializer_eq := initializerLookup
            loweredDefinition_eq := lowering.symm
          }⟩

/-- The lowering data of the selected initialization flag, chosen from `SelectedFlagLoweringData.nonempty`. -/
noncomputable def SelectedFlagOccurrence.loweringData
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
    {occurrence : SelectedOccurrence executable}
    (flag : SelectedFlagOccurrence occurrence) :
    SelectedFlagLoweringData flag :=
  Classical.choice (SelectedFlagLoweringData.nonempty flag)

/-- The writable, non-volatile `_Bool` global-variable record of the selected flag, with the initializers of `data`. -/
def SelectedFlagLoweringData.globalDefinition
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
    {occurrence : SelectedOccurrence executable}
    {flag : SelectedFlagOccurrence occurrence}
    (data : SelectedFlagLoweringData flag) :
    Clight.GlobVar Clight.CType := {
  info := .int .ibool .unsigned Clight.noAttr
  initializers := data.initializers
  readonly := false
  volatile := false
}

/-- The lowered definition of the selected flag is the variable `data.globalDefinition` at `data.identifier`. -/
theorem SelectedFlagLoweringData.loweredDefinition_eq_globalDefinition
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
    {occurrence : SelectedOccurrence executable}
    {flag : SelectedFlagOccurrence occurrence}
    (data : SelectedFlagLoweringData flag) :
    flag.loweredDefinition =
      (data.identifier, .variable data.globalDefinition) := by
  simpa [SelectedFlagLoweringData.globalDefinition] using
    data.loweredDefinition_eq

/--
The selected occurrence is the exact successful phase section emitted for
this compilation unit, rather than merely a same-named assembled function.
-/
theorem SelectedOccurrence.phaseSection_eq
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
    (occurrence : SelectedOccurrence executable) :
    InitializationClight.phaseSection moduleName
        resolved.environment
        resolved.localDeclarations
        (if
            resolved.environment.isModule
          then
            .runtime
          else
            .all) =
      .ok occurrence.initializer := by
  obtain ⟨head, tail, sections_eq, phase_eq⟩ :=
    InitializationClight.build_head_phaseSection
      executable.assembled.clight.initializationBuild_eq
  rw [occurrence.sections_eq] at sections_eq
  injection sections_eq with head_eq
  rw [← head_eq] at phase_eq
  exact phase_eq

/--
The selected occurrence retains the complete successful
phase-section inputs and the literal generated action sequence. The selected
phase is never the compile-time phase, so the action sequence starts with the
runtime-initializer call that Lean 4.35 moved from generated `main` into the
module initializer.
-/
structure PhaseBodyShape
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
    (occurrence : SelectedOccurrence executable) where
  importedFunctions : List String
  localStatements : List InitializationClight.Statement
  importedFunctions_eq :
    Initialization.importedInitializationFunctions
        resolved.environment
        (if
            resolved.environment.isModule
          then
            .runtime
          else
            .all) =
      .ok importedFunctions
  localStatements_eq :
    InitializationClight.localStatements
        resolved.environment
        resolved.localDeclarations.toList
        (if
            resolved.environment.isModule
          then
            .runtime
          else
            .all) =
      .ok localStatements
  importedDeclarations_eq :
    occurrence.initializer.importedDeclarations = importedFunctions
  runtimeInitialization_eq :
    occurrence.initializer.runtimeInitialization =
      some executable.runtimeInitialization
  initialized_eq :
    occurrence.initializer.initialized =
      "_G_" ++
        mkModuleInitializationPrefix
          (if
              resolved.environment.isModule
            then
              .runtime
            else
              .all) ++
        "initialized"
  functionName_eq :
    occurrence.initializer.functionName =
      Initialization.moduleInitializationFunctionName
        moduleName
        resolved.environment
        (if
            resolved.environment.isModule
          then
            .runtime
          else
            .all)
  statements_eq :
    occurrence.initializer.statements =
      [
        .returnIf
          (InitializationClight.global
            occurrence.initializer.initialized .bool)
          InitializationClight.okZero,
        .setTrue
          (InitializationClight.global
            occurrence.initializer.initialized .bool),
        .expression
          (InitializationClight.unprototypedCall
            executable.runtimeInitialization .void)
      ] ++
      importedFunctions.flatMap InitializationClight.importedCall ++
      localStatements ++
      [.return InitializationClight.okZero]

/--
Recover the exact phase-body shape from the selected successful
build.
-/
theorem PhaseBodyShape.nonempty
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
    (occurrence : SelectedOccurrence executable) :
    Nonempty (PhaseBodyShape occurrence) := by
  obtain ⟨importedFunctions, localStatements,
      importedFunctions_eq, localStatements_eq,
      importedDeclarations_eq, runtimeInitialization_eq, initialized_eq,
      functionName_eq, statements_eq⟩ :=
    InitializationClight.phaseSection_decompose
      occurrence.phaseSection_eq
  exact ⟨{
    importedFunctions
    localStatements
    importedFunctions_eq
    localStatements_eq
    importedDeclarations_eq
    runtimeInitialization_eq :=
      runtimeInitialization_eq.trans
        executable.runtimeInitialization?_eq
    initialized_eq
    functionName_eq
    statements_eq := by
      rw [statements_eq, executable.runtimeInitialization?_eq]
      rfl
  }⟩

/-- The phase-body shape of the selected initializer, chosen from `PhaseBodyShape.nonempty`. -/
noncomputable def SelectedOccurrence.phaseBody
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
    (occurrence : SelectedOccurrence executable) :
    PhaseBodyShape occurrence :=
  Classical.choice (PhaseBodyShape.nonempty occurrence)

/--
The selected occurrence has exactly the internal function type used by the
generated module-initialization call.
-/
theorem SelectedOccurrence.functionType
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
    (occurrence : SelectedOccurrence executable) :
    ClightSemantics.fundefType
        (.internal occurrence.loweredFunction.function) =
      GeneratedMain.initializationFunctionType context := by
  simpa only [ClightSemantics.fundefType] using
    GeneratedMainSimulation.initializationSection_loweredFunctionType
      occurrence.initializer occurrence.lowering_eq

/--
Successful lowering of the initializer's singleton named parameter fixes the
exact checked identifier and `uint8_t` Clight type.
-/
theorem singletonBuiltinParameterShape
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {parameters : List (Clight.Ident × Clight.CType)}
    (lowering :
      ([({
        type := Surface.CType.uint8
        name := some "builtin"
      } : Surface.Parameter)].mapM
        (ToClight.addParameter context)).run initialState =
          .ok (parameters, finalState)) :
    ∃ builtinIdentifier,
      context.identifier "builtin" = some builtinIdentifier ∧
      parameters = [
        (builtinIdentifier,
          ScalarClight.uint8Type)
      ] ∧
      finalState.variables = initialState.variables := by
  rw [List.mapM_cons, StateT.run_bind] at lowering
  cases headLowering :
      (ToClight.addParameter context {
        type := Surface.CType.uint8
        name := some "builtin"
      }).run initialState with
  | error error =>
      simp only [headLowering, Bind.bind, Except.bind] at lowering
      cases lowering
  | ok headResult =>
      obtain ⟨parameter, middleState⟩ := headResult
      simp only [headLowering, Bind.bind, Except.bind] at lowering
      simp only [List.mapM_nil, Pure.pure] at lowering
      obtain ⟨builtinIdentifier, clightType, identifier_eq,
          type_eq, parameter_eq⟩ :=
        GeneratedMain.addParameter_decompose
          (parameter := {
            type := Surface.CType.uint8
            name := some "builtin"
          })
          rfl headLowering
      have clightType_eq :
          clightType = ScalarClight.uint8Type := by
        have expected :
            ToClight.ofType context Surface.CType.uint8 =
              .ok ScalarClight.uint8Type := by
          simp [ToClight.ofType,
            ScalarClight.uint8Type,
            Pure.pure, Except.pure]
        rw [expected] at type_eq
        exact (Except.ok.inj type_eq).symm
      injection lowering with parameters_eq
      have variables_eq :=
        ToClight.addParameter_preservesVariables context {
          type := Surface.CType.uint8
          name := some "builtin"
        } initialState parameter middleState headLowering
      have parameters_singleton : [parameter] = parameters :=
        congrArg Prod.fst parameters_eq
      have finalState_eq : middleState = finalState :=
        congrArg Prod.snd parameters_eq
      refine ⟨builtinIdentifier, identifier_eq, ?_, ?_⟩
      · rw [← parameters_singleton, parameter_eq, clightType_eq]
      · rw [← finalState_eq]
        exact variables_eq

/--
Every generated module-initialization statement after the leading `res`
declaration is free of automatic declarations.
-/
theorem initializationStatement_declarationFree :
    ∀ statement : InitializationClight.Statement,
      ToClight.DeclarationFreeStatement statement.toSurface
  | .assign left right =>
      .assign left right
  | .setTrue left =>
      .assign left (InitializationClight.integer 1)
  | .expression value =>
      .expression value
  | .returnIf condition value =>
      .ifThenElse .compact condition
        (.returnSome value) .skip
  | .return value =>
      .returnSome value

/--
The generated initializer statement tail cannot add hidden Clight automatic
variables while it is lowered.
-/
theorem initializationStatements_declarationFree :
    ∀ statements : List InitializationClight.Statement,
      ToClight.DeclarationFreeStatements
        (InitializationClight.statementsToSurface statements)
  | [] =>
      .nil
  | statement :: statements =>
      .cons (initializationStatement_declarationFree statement)
        (initializationStatements_declarationFree statements)

/--
Peel the first exact lowering transition from a nonempty checked statement
chain while retaining its dependent intermediate state and target tail.
-/
theorem statementChain_cons_decompose
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {source : Surface.Statement}
    {sources : List Surface.Statement}
    {targets : List Clight.Statement}
    (chain :
      GeneratedMain.StatementChain context initialState
        (source :: sources) targets finalState) :
    ∃ target targets' middleState,
      targets = target :: targets' ∧
      (ToClight.lowerStatement context source).run initialState =
        .ok (target, middleState) ∧
      GeneratedMain.StatementChain context middleState
        sources targets' finalState := by
  cases chain with
  | cons head tail =>
      exact ⟨_, _, _, rfl, head, tail⟩

/--
Split an exact checked lowering chain at a source-list append while retaining
the corresponding target-list append and dependent intermediate state.
-/
theorem statementChain_append_decompose
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {initialSources remainderSources : List Surface.Statement}
    {targets : List Clight.Statement}
    (chain :
      GeneratedMain.StatementChain context initialState
        (initialSources ++ remainderSources) targets finalState) :
    ∃ initialTargets remainderTargets middleState,
      targets = initialTargets ++ remainderTargets ∧
      GeneratedMain.StatementChain context initialState
        initialSources initialTargets middleState ∧
      GeneratedMain.StatementChain context middleState
        remainderSources remainderTargets finalState := by
  induction initialSources generalizing initialState targets with
  | nil =>
      exact ⟨[], targets, initialState, rfl,
        .nil initialState, by simpa using chain⟩
  | cons source sources inductionHypothesis =>
      change
        GeneratedMain.StatementChain context initialState
          (source :: (sources ++ remainderSources))
          targets finalState at chain
      obtain ⟨target, targets', afterSource,
          targets_eq, head, tail⟩ :=
        statementChain_cons_decompose chain
      obtain ⟨initialTargets, remainderTargets, middleState,
          tailTargets_eq, initialChain, remainderChain⟩ :=
        inductionHypothesis tail
      exact ⟨target :: initialTargets, remainderTargets, middleState,
        by rw [targets_eq, tailTargets_eq, List.cons_append],
        .cons head initialChain, remainderChain⟩

/--
Proof-relevant decomposition of the selected initializer's checked lowering.
The statement chain is indexed by the literal generated Surface body, so its
later recursive execution covers every emitted initialization statement.
-/
structure LoweringData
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
    (occurrence : SelectedOccurrence executable) where
  builtinIdentifier : Clight.Ident
  parameterState : ToClight.State
  bodyStatements : List Clight.Statement
  finalState : ToClight.State
  builtinIdentifier_eq :
    context.identifier "builtin" = some builtinIdentifier
  builtinBinding :
    ToClight.findLocal? "builtin" parameterState.locals =
      some {
        sourceName := "builtin"
        identifier := builtinIdentifier
        type := ScalarClight.uint8Type
        kind := .variable
      }
  parameterState_variables_eq :
    parameterState.variables = []
  parameters_eq :
    occurrence.loweredFunction.function.parameters = [
      (builtinIdentifier,
        ScalarClight.uint8Type)
    ]
  variables_eq :
    occurrence.loweredFunction.function.variables =
      finalState.variables.reverse
  temporaries_eq :
    occurrence.loweredFunction.function.temporaries =
      finalState.temporaries
  returnType_eq :
    occurrence.loweredFunction.function.returnType =
      GeneratedMain.objectPointerType context
  callingConvention_eq :
    occurrence.loweredFunction.function.callingConvention =
      Clight.defaultCallingConvention
  functionBody_eq :
    occurrence.loweredFunction.function.body =
      Clight.Statement.sourceSeq bodyStatements
  statements :
    GeneratedMain.StatementChain context parameterState
      occurrence.initializer.functionDefinition.body
      bodyStatements finalState

/--
Construct the complete lowering decomposition directly from the selected
occurrence.
-/
theorem LoweringData.nonempty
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
    (occurrence : SelectedOccurrence executable) :
    Nonempty (LoweringData occurrence) := by
  obtain ⟨parameters, parameterState, bodyStatements, finalState,
      resultType, parameterLowering, bodyLowering, resultLowering,
      lowered_eq⟩ :=
    GeneratedMain.lowerFunction_decompose occurrence.lowering_eq
  obtain ⟨builtinIdentifier, builtinIdentifier_eq,
      parameters_eq, parameterState_variables⟩ :=
    singletonBuiltinParameterShape parameterLowering
  have parameterState_variables_eq :
      parameterState.variables = [] := by
    simpa using parameterState_variables
  have builtinTypeLowering :
      ToClight.ofType context Surface.CType.uint8 =
        .ok ScalarClight.uint8Type := by
    simp [ToClight.ofType,
      ScalarClight.uint8Type,
      Pure.pure, Except.pure]
  have builtinBinding :
      ToClight.findLocal? "builtin" parameterState.locals =
        some {
          sourceName := "builtin"
          identifier := builtinIdentifier
          type := ScalarClight.uint8Type
          kind := .variable
        } := by
    apply ToClight.lowerParameters_member_resolves_eq
      (parameter := {
        type := Surface.CType.uint8
        name := some "builtin"
      })
      parameterLowering
    · simp [InitializationClight.Section.functionDefinition]
    · rfl
    · exact builtinIdentifier_eq
    · exact builtinTypeLowering
  have expectedResult :
      ToClight.ofType context InitializationClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [InitializationClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      GeneratedMain.objectPointerType, ToClight.pointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have resultType_eq :
      resultType = GeneratedMain.objectPointerType context := by
    have result :
        ToClight.ofType context InitializationClight.objectPointer =
          .ok resultType := by
      simpa [InitializationClight.Section.functionDefinition] using
        resultLowering
    rw [expectedResult] at result
    exact (Except.ok.inj result).symm
  refine ⟨{
    builtinIdentifier
    parameterState
    bodyStatements
    finalState
    builtinIdentifier_eq
    builtinBinding
    parameterState_variables_eq
    parameters_eq := ?_
    variables_eq := ?_
    temporaries_eq := ?_
    returnType_eq := ?_
    callingConvention_eq := ?_
    functionBody_eq := ?_
    statements :=
      GeneratedMain.StatementChain.ofLowering bodyLowering
  }⟩
  · rw [lowered_eq]
    exact parameters_eq
  · rw [lowered_eq]
  · rw [lowered_eq]
  · rw [lowered_eq, resultType_eq]
  · rw [lowered_eq]
  · rw [lowered_eq]

/-- The lowering decomposition of the selected initializer, chosen from `LoweringData.nonempty`. -/
noncomputable def LoweringData.ofOccurrence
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
    (occurrence : SelectedOccurrence executable) :
    LoweringData occurrence :=
  Classical.choice (LoweringData.nonempty occurrence)

/--
The checked initializer body consists of the mandatory, non-executable
`lean_object *res` declaration followed by the lowering of exactly the
generated initialization statements. This data also fixes the sole Clight
automatic and its final local binding.
-/
structure BodyLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence) where
  resultIdentifier : Clight.Ident
  afterDeclaration : ToClight.State
  declarationStatement : Clight.Statement
  actionStatements : List Clight.Statement
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  declarationLowering :
    (ToClight.lowerStatement context
      (.declare .automatic InitializationClight.objectPointer
        "res" none)).run data.parameterState =
      .ok (declarationStatement, afterDeclaration)
  declarationStatement_eq :
    declarationStatement = .skip
  resultBindingAfterDeclaration :
    ToClight.findLocal? "res" afterDeclaration.locals =
      some {
        sourceName := "res"
        identifier := resultIdentifier
        type := GeneratedMain.objectPointerType context
        kind := .variable
      }
  actionChain :
    GeneratedMain.StatementChain context afterDeclaration
      (InitializationClight.statementsToSurface
        occurrence.initializer.statements)
      actionStatements data.finalState
  bodyStatements_eq :
    data.bodyStatements =
      declarationStatement :: actionStatements
  resultBinding :
    ToClight.findLocal? "res" data.finalState.locals =
      some {
        sourceName := "res"
        identifier := resultIdentifier
        type := GeneratedMain.objectPointerType context
        kind := .variable
      }
  functionVariables_eq :
    occurrence.loweredFunction.function.variables = [
      (resultIdentifier, GeneratedMain.objectPointerType context)
    ]

/--
Recover the exact declaration split, result identifier, binding, and
automatic-variable layout from successful lowering.
-/
theorem BodyLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence) :
    Nonempty (BodyLoweringData data) := by
  have chainEq :
      GeneratedMain.StatementChain context data.parameterState
        (.declare .automatic InitializationClight.objectPointer
            "res" none ::
          InitializationClight.statementsToSurface
            occurrence.initializer.statements)
        data.bodyStatements data.finalState := by
    simpa [InitializationClight.Section.functionDefinition] using
      data.statements
  obtain ⟨declarationStatement, actionStatements, afterDeclaration,
      bodyStatements_eq, declarationLowering, actionChain⟩ :=
    statementChain_cons_decompose chainEq
  have resultType :
      ToClight.ofType context InitializationClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [InitializationClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      GeneratedMain.objectPointerType, ToClight.pointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  cases resultIdentifier_eq :
      context.identifier "res" with
  | none =>
      simp [ToClight.lowerStatement, ToClight.declarationType,
        InitializationClight.objectPointer,
        Surface.CType.leanObjectPointer, ToClight.ofType,
        ToClight.resolveIdentifier, resultIdentifier_eq,
        ToClight.pointerType,
        StateT.bind, StateT.lift, StateT.run,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift,
        Bind.bind, Except.bind,
        MonadExcept.throw, MonadExceptOf.throw, throwThe,
        Pure.pure, Except.pure] at declarationLowering
  | some resultIdentifier =>
      have resultBindingAfterDeclaration :=
        ToClight.lower_declaration_without_initializer_resolves_eq
          resultIdentifier_eq resultType declarationLowering
      have resultBinding :=
        ToClight.lowerStatements_preservesLocal context
          (InitializationClight.statementsToSurface
            occurrence.initializer.statements)
          afterDeclaration actionStatements data.finalState
          "res" {
            sourceName := "res"
            identifier := resultIdentifier
            type := GeneratedMain.objectPointerType context
            kind := .variable
          }
          (GeneratedMain.StatementChain.lowering actionChain)
          resultBindingAfterDeclaration
      have declarationVariables :=
        ToClight.lower_declaration_without_initializer_variables_eq
          resultIdentifier_eq resultType declarationLowering
      have actionVariables :=
        (initializationStatements_declarationFree
          occurrence.initializer.statements).lowering_preservesVariables
            context afterDeclaration actionStatements data.finalState
            (GeneratedMain.StatementChain.lowering actionChain)
      have functionVariables_eq :
          occurrence.loweredFunction.function.variables = [
            (resultIdentifier,
              GeneratedMain.objectPointerType context)
          ] := by
        calc
          occurrence.loweredFunction.function.variables =
              data.finalState.variables.reverse :=
            data.variables_eq
          _ = afterDeclaration.variables.reverse := by
            rw [actionVariables]
          _ = [
              (resultIdentifier,
                GeneratedMain.objectPointerType context)
            ] := by
              rw [declarationVariables,
                data.parameterState_variables_eq]
              rfl
      exact ⟨{
        resultIdentifier
        afterDeclaration
        declarationStatement
        actionStatements
        resultIdentifier_eq
        declarationLowering
        declarationStatement_eq :=
          ToClight.lower_declaration_without_initializer_output
            declarationLowering
        resultBindingAfterDeclaration
        actionChain
        bodyStatements_eq
        resultBinding
        functionVariables_eq
      }⟩

/-- The body lowering data of the selected initializer, chosen from `BodyLoweringData.nonempty`. -/
noncomputable def LoweringData.body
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence) :
    BodyLoweringData data :=
  Classical.choice (BodyLoweringData.nonempty data)

/--
The checked action lowering preserves the exact leading guard, guard write,
and runtime-initializer call, then retains every imported call, IR-derived
local action, and final return in one recursively indexed tail.
-/
structure PhaseBodyLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) where
  guardStatement : Clight.Statement
  afterGuard : ToClight.State
  setInitializedStatement : Clight.Statement
  afterSetInitialized : ToClight.State
  runtimeInitializationStatement : Clight.Statement
  afterRuntimeInitialization : ToClight.State
  remainingStatements : List Clight.Statement
  actionStatements_eq :
    data.body.actionStatements =
      guardStatement ::
        setInitializedStatement ::
          runtimeInitializationStatement ::
            remainingStatements
  guardLowering :
    (ToClight.lowerStatement context
      (InitializationClight.Statement.returnIf
        (InitializationClight.global
          occurrence.initializer.initialized .bool)
        InitializationClight.okZero).toSurface).run
        data.body.afterDeclaration =
      .ok (guardStatement, afterGuard)
  setInitializedLowering :
    (ToClight.lowerStatement context
      (InitializationClight.Statement.setTrue
        (InitializationClight.global
          occurrence.initializer.initialized .bool)).toSurface).run
        afterGuard =
      .ok (setInitializedStatement, afterSetInitialized)
  runtimeInitializationLowering :
    (ToClight.lowerStatement context
      (InitializationClight.Statement.expression
        (InitializationClight.unprototypedCall executable.runtimeInitialization
          .void)).toSurface).run
        afterSetInitialized =
      .ok (runtimeInitializationStatement, afterRuntimeInitialization)
  remainingChain :
    GeneratedMain.StatementChain context afterRuntimeInitialization
      (InitializationClight.statementsToSurface
        (shape.importedFunctions.flatMap
            InitializationClight.importedCall ++
          shape.localStatements ++
          [.return InitializationClight.okZero]))
      remainingStatements data.finalState

/--
Construct the exact guard, guard-write, runtime-initializer, and
recursive-tail lowering split from the initializer body.
-/
theorem PhaseBodyLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    Nonempty (PhaseBodyLoweringData data shape) := by
  have chainEq :
      GeneratedMain.StatementChain context data.body.afterDeclaration
        ((InitializationClight.Statement.returnIf
            (InitializationClight.global
              occurrence.initializer.initialized .bool)
            InitializationClight.okZero).toSurface ::
          (InitializationClight.Statement.setTrue
            (InitializationClight.global
              occurrence.initializer.initialized .bool)).toSurface ::
          (InitializationClight.Statement.expression
            (InitializationClight.unprototypedCall
              executable.runtimeInitialization .void)).toSurface ::
          InitializationClight.statementsToSurface
            (shape.importedFunctions.flatMap
                InitializationClight.importedCall ++
              shape.localStatements ++
              [.return InitializationClight.okZero]))
        data.body.actionStatements data.finalState := by
    simpa [shape.statements_eq,
      InitializationClight.statementsToSurface,
      List.map_append, List.append_assoc] using
        data.body.actionChain
  obtain ⟨guardStatement, afterGuardStatements, afterGuard,
      actionStatements_eq, guardLowering, afterGuardChain⟩ :=
    statementChain_cons_decompose chainEq
  obtain ⟨setInitializedStatement, afterSetStatements,
      afterSetInitialized, afterGuardStatements_eq,
      setInitializedLowering, afterSetChain⟩ :=
    statementChain_cons_decompose afterGuardChain
  obtain ⟨runtimeInitializationStatement, remainingStatements,
      afterRuntimeInitialization, afterSetStatements_eq,
      runtimeInitializationLowering, remainingChain⟩ :=
    statementChain_cons_decompose afterSetChain
  exact ⟨{
    guardStatement
    afterGuard
    setInitializedStatement
    afterSetInitialized
    runtimeInitializationStatement
    afterRuntimeInitialization
    remainingStatements
    actionStatements_eq := by
      rw [actionStatements_eq, afterGuardStatements_eq,
        afterSetStatements_eq]
    guardLowering
    setInitializedLowering
    runtimeInitializationLowering
    remainingChain
  }⟩

/-- The action lowering data of the selected initializer for the phase-body shape `shape`, chosen from
`PhaseBodyLoweringData.nonempty`. -/
noncomputable def LoweringData.phaseBody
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    PhaseBodyLoweringData data shape :=
  Classical.choice (PhaseBodyLoweringData.nonempty data shape)

/--
The third action in every runtime-phase or all-phase initializer is the exact
no-argument Clight call to the runtime initializer that Lean 4.35 moved from
generated `main` into the module initializer. Its lowering allocates no new
lowering-state resources.
-/
structure RuntimeInitializationLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) where
  functionIdentifier : Clight.Ident
  functionIdentifier_eq :
    context.identifier executable.runtimeInitialization =
      some functionIdentifier
  statement_eq :
    (data.phaseBody shape).runtimeInitializationStatement =
      .sequence .skip
        (.call none
          (GeneratedMain.unprototypedVoidFunction functionIdentifier) [])
  finalState_eq :
    (data.phaseBody shape).afterRuntimeInitialization =
      (data.phaseBody shape).afterSetInitialized

/--
Extract the exact runtime-initializer call from the successful
lowering.
-/
theorem RuntimeInitializationLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    Nonempty (RuntimeInitializationLoweringData data shape) := by
  have lowering :
      (ToClight.lowerStatement context
        (.expression
          (.call
            (GeneratedMain.unprototypedVoidSurfaceFunction
              executable.runtimeInitialization)
            [] .void))).run
          (data.phaseBody shape).afterSetInitialized =
        .ok
          ((data.phaseBody shape).runtimeInitializationStatement,
            (data.phaseBody shape).afterRuntimeInitialization) :=
    (data.phaseBody shape).runtimeInitializationLowering
  obtain ⟨functionIdentifier, functionIdentifier_eq, finalState_eq,
      statement_eq⟩ :=
    GeneratedMain.UnprototypedVoidCallLowering.ofLowering lowering
  exact ⟨{
    functionIdentifier
    functionIdentifier_eq
    statement_eq
    finalState_eq
  }⟩

/-- The lowering data of the runtime-initializer call for the phase-body shape `shape`, chosen from
`RuntimeInitializationLoweringData.nonempty`. -/
noncomputable def LoweringData.runtimeInitialization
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    RuntimeInitializationLoweringData data shape :=
  Classical.choice
    (RuntimeInitializationLoweringData.nonempty data shape)

/-- Under runtime-initialization lowering data, the runtime-initialization statement of the phase body is not `skip`. -/
theorem RuntimeInitializationLoweringData.statement_ne_skip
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (runtimeInitialization :
      RuntimeInitializationLoweringData data shape) :
    (data.phaseBody shape).runtimeInitializationStatement ≠ .skip := by
  rw [runtimeInitialization.statement_eq]
  intro equality
  cases equality

/--
The recursively lowered initializer remainder splits exactly into imported
initializer calls, locally generated IR initialization actions, and the final
successful return.
-/
structure PhaseBodyRemainderLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) where
  importedStatements : List Clight.Statement
  afterImports : ToClight.State
  localClightStatements : List Clight.Statement
  afterLocals : ToClight.State
  returnStatement : Clight.Statement
  remainingStatements_eq :
    (data.phaseBody shape).remainingStatements =
      importedStatements ++ localClightStatements ++ [returnStatement]
  importedChain :
    GeneratedMain.StatementChain context
      (data.phaseBody shape).afterRuntimeInitialization
      (InitializationClight.statementsToSurface
        (shape.importedFunctions.flatMap
          InitializationClight.importedCall))
      importedStatements afterImports
  localChain :
    GeneratedMain.StatementChain context afterImports
      (InitializationClight.statementsToSurface shape.localStatements)
      localClightStatements afterLocals
  returnLowering :
    (ToClight.lowerStatement context
      (.return (some InitializationClight.okZero))).run afterLocals =
        .ok (returnStatement, data.finalState)

/--
Expose all three exact checked-lowering segments of the selected initializer
remainder.
-/
theorem PhaseBodyRemainderLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    Nonempty (PhaseBodyRemainderLoweringData data shape) := by
  let phase := data.phaseBody shape
  have chainEq :
      GeneratedMain.StatementChain context phase.afterRuntimeInitialization
        (InitializationClight.statementsToSurface
            (shape.importedFunctions.flatMap
              InitializationClight.importedCall) ++
          (InitializationClight.statementsToSurface
              shape.localStatements ++
            [(InitializationClight.Statement.return
              InitializationClight.okZero).toSurface]))
        phase.remainingStatements data.finalState := by
    simpa [phase, InitializationClight.statementsToSurface,
      List.map_append, List.append_assoc] using phase.remainingChain
  obtain ⟨importedStatements, afterImportedStatements, afterImports,
      remainingStatements_eq, importedChain, afterImportsChain⟩ :=
    statementChain_append_decompose
      (initialSources :=
        InitializationClight.statementsToSurface
          (shape.importedFunctions.flatMap
            InitializationClight.importedCall))
      (remainderSources :=
        InitializationClight.statementsToSurface
            shape.localStatements ++
          [(InitializationClight.Statement.return
            InitializationClight.okZero).toSurface])
      chainEq
  obtain ⟨localClightStatements, returnStatements, afterLocals,
      afterImportedStatements_eq, localChain, returnChain⟩ :=
    statementChain_append_decompose
      (initialSources :=
        InitializationClight.statementsToSurface shape.localStatements)
      (remainderSources :=
        [(InitializationClight.Statement.return
          InitializationClight.okZero).toSurface])
      afterImportsChain
  cases returnChain with
  | cons returnLowering returnTail =>
      cases returnTail with
      | nil =>
          exact ⟨{
            importedStatements
            afterImports
            localClightStatements
            afterLocals
            returnStatement := _
            remainingStatements_eq := by
              rw [remainingStatements_eq,
                afterImportedStatements_eq,
                List.append_assoc]
            importedChain
            localChain
            returnLowering
          }⟩

/-- The lowering data of the initializer remainder for the phase-body shape `shape`, chosen from
`PhaseBodyRemainderLoweringData.nonempty`. -/
noncomputable def LoweringData.phaseBodyRemainder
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    PhaseBodyRemainderLoweringData data shape :=
  Classical.choice
    (PhaseBodyRemainderLoweringData.nonempty data shape)

/--
The two generated initializer locals retain their exact checked bindings at a
particular lowering state.
-/
structure InitializerLocalBindings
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (state : ToClight.State) : Prop where
  builtin :
    ToClight.findLocal? "builtin" state.locals =
      some {
        sourceName := "builtin"
        identifier := data.builtinIdentifier
        type := ScalarClight.uint8Type
        kind := .variable
      }
  result :
    ToClight.findLocal? "res" state.locals =
      some {
        sourceName := "res"
        identifier := data.body.resultIdentifier
        type := GeneratedMain.objectPointerType context
        kind := .variable
      }

/--
The exact parameter and result bindings survive the declaration, initialization
guard, and initialized-flag write preceding the generated initializer tail.
-/
theorem LoweringData.initializerBindingsAfterSetInitialized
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    InitializerLocalBindings data
      (data.phaseBody shape).afterSetInitialized := by
  let phase := data.phaseBody shape
  have builtinAfterDeclaration :
      ToClight.findLocal? "builtin" data.body.afterDeclaration.locals =
        some {
          sourceName := "builtin"
          identifier := data.builtinIdentifier
          type := ScalarClight.uint8Type
          kind := .variable
        } :=
    ToClight.lower_declaration_without_initializer_preserves_local
      data.body.declarationLowering data.builtinBinding
  have builtinAfterGuard :
      ToClight.findLocal? "builtin" phase.afterGuard.locals =
        some {
          sourceName := "builtin"
          identifier := data.builtinIdentifier
          type := ScalarClight.uint8Type
          kind := .variable
        } :=
    (ToClight.lowerStatement_preservesLocal context _)
      data.body.afterDeclaration phase.guardStatement phase.afterGuard
      "builtin" _ phase.guardLowering builtinAfterDeclaration
  have builtinAfterSetInitialized :
      ToClight.findLocal? "builtin" phase.afterSetInitialized.locals =
        some {
          sourceName := "builtin"
          identifier := data.builtinIdentifier
          type := ScalarClight.uint8Type
          kind := .variable
        } :=
    (ToClight.lowerStatement_preservesLocal context _)
      phase.afterGuard phase.setInitializedStatement
      phase.afterSetInitialized "builtin" _
      phase.setInitializedLowering builtinAfterGuard
  have resultAfterGuard :
      ToClight.findLocal? "res" phase.afterGuard.locals =
        some {
          sourceName := "res"
          identifier := data.body.resultIdentifier
          type := GeneratedMain.objectPointerType context
          kind := .variable
        } :=
    (ToClight.lowerStatement_preservesLocal context _)
      data.body.afterDeclaration phase.guardStatement phase.afterGuard
      "res" _ phase.guardLowering
      data.body.resultBindingAfterDeclaration
  have resultAfterSetInitialized :
      ToClight.findLocal? "res" phase.afterSetInitialized.locals =
        some {
          sourceName := "res"
          identifier := data.body.resultIdentifier
          type := GeneratedMain.objectPointerType context
          kind := .variable
        } :=
    (ToClight.lowerStatement_preservesLocal context _)
      phase.afterGuard phase.setInitializedStatement
      phase.afterSetInitialized "res" _
      phase.setInitializedLowering resultAfterGuard
  exact ⟨builtinAfterSetInitialized, resultAfterSetInitialized⟩

/--
The exact parameter and result bindings also survive the runtime-initializer
call that precedes the imported initializer calls.
-/
theorem LoweringData.initializerBindingsAfterRuntimeInitialization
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    InitializerLocalBindings data
      (data.phaseBody shape).afterRuntimeInitialization := by
  have afterSetInitialized :=
    data.initializerBindingsAfterSetInitialized shape
  exact {
    builtin :=
      (ToClight.lowerStatement_preservesLocal context _)
        (data.phaseBody shape).afterSetInitialized
        (data.phaseBody shape).runtimeInitializationStatement
        (data.phaseBody shape).afterRuntimeInitialization "builtin" _
        (data.phaseBody shape).runtimeInitializationLowering
        afterSetInitialized.builtin
    result :=
      (ToClight.lowerStatement_preservesLocal context _)
        (data.phaseBody shape).afterSetInitialized
        (data.phaseBody shape).runtimeInitializationStatement
        (data.phaseBody shape).afterRuntimeInitialization "res" _
        (data.phaseBody shape).runtimeInitializationLowering
        afterSetInitialized.result
  }

/--
The exact three checked lowering transitions emitted for one imported module
initializer on the continuing path.
-/
structure ImportedCallLoweringData
    (context : ToClight.Context)
    (name : String)
    (initialState finalState : ToClight.State) where
  afterAssignment : ToClight.State
  afterGuard : ToClight.State
  assignmentStatement : Clight.Statement
  guardStatement : Clight.Statement
  decrementStatement : Clight.Statement
  assignmentLowering :
    (ToClight.lowerStatement context
      (InitializationClight.Statement.assign
        InitializationClight.resultValue
        (Direct.runtimeCall name
          InitializationClight.objectPointer
          [InitializationClight.builtinValue])).toSurface).run
        initialState =
      .ok (assignmentStatement, afterAssignment)
  guardLowering :
    (ToClight.lowerStatement context
      (InitializationClight.Statement.returnIf
        InitializationClight.ioResultIsError
        InitializationClight.resultValue).toSurface).run
        afterAssignment =
      .ok (guardStatement, afterGuard)
  decrementLowering :
    (ToClight.lowerStatement context
      InitializationClight.decrementResult.toSurface).run afterGuard =
      .ok (decrementStatement, finalState)

/--
The imported call-valued assignment preserves both exact generated local
bindings.
-/
theorem ImportedCallLoweringData.bindingsAfterAssignment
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState)
    (bindings : InitializerLocalBindings data initialState) :
    InitializerLocalBindings data lowering.afterAssignment := by
  exact {
    builtin :=
      (ToClight.lowerStatement_preservesLocal context _)
        initialState lowering.assignmentStatement
        lowering.afterAssignment "builtin" _
        lowering.assignmentLowering bindings.builtin
    result :=
      (ToClight.lowerStatement_preservesLocal context _)
        initialState lowering.assignmentStatement
        lowering.afterAssignment "res" _
        lowering.assignmentLowering bindings.result
  }

/--
The imported error-test guard preserves both exact generated local bindings.
-/
theorem ImportedCallLoweringData.bindingsAfterGuard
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState)
    (bindings : InitializerLocalBindings data initialState) :
    InitializerLocalBindings data lowering.afterGuard := by
  let afterAssignment :=
    lowering.bindingsAfterAssignment bindings
  exact {
    builtin :=
      (ToClight.lowerStatement_preservesLocal context _)
        lowering.afterAssignment lowering.guardStatement
        lowering.afterGuard "builtin" _
        lowering.guardLowering afterAssignment.builtin
    result :=
      (ToClight.lowerStatement_preservesLocal context _)
        lowering.afterAssignment lowering.guardStatement
        lowering.afterGuard "res" _
        lowering.guardLowering afterAssignment.result
  }

/--
One imported initializer group preserves both exact generated local bindings.
-/
theorem ImportedCallLoweringData.preserveInitializerBindings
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState)
    (bindings : InitializerLocalBindings data initialState) :
    InitializerLocalBindings data finalState := by
  let afterGuard :=
    lowering.bindingsAfterGuard bindings
  exact {
    builtin :=
      (ToClight.lowerStatement_preservesLocal context _)
        lowering.afterGuard lowering.decrementStatement
        finalState "builtin" _
        lowering.decrementLowering afterGuard.builtin
    result :=
      (ToClight.lowerStatement_preservesLocal context _)
        lowering.afterGuard lowering.decrementStatement
        finalState "res" _
        lowering.decrementLowering afterGuard.result
  }

/-- The exact Clight expression denoting the generated `builtin` parameter. -/
def builtinExpression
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence) : Clight.Expr :=
  .variable data.builtinIdentifier
    ScalarClight.uint8Type

/--
Checked Clight shape of the assignment at the head of one imported
initializer group.
-/
structure ImportedAssignmentLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState) where
  functionIdentifier : Clight.Ident
  resultTemporary : Clight.Ident
  functionIdentifier_eq :
    context.identifier name = some functionIdentifier
  freshLowering :
    (ToClight.freshTemporary context
      (GeneratedMain.objectPointerType context)).run initialState =
        .ok (resultTemporary, lowering.afterAssignment)
  statement_eq :
    lowering.assignmentStatement =
      .sequence
        (.sequence .skip
          (.call (some resultTemporary)
            (GeneratedMain.initializationFunction context
              functionIdentifier)
            [builtinExpression data]))
        (.assign
          (GeneratedMain.resultExpression context
            data.body.resultIdentifier)
          (.tempVariable resultTemporary
            (GeneratedMain.objectPointerType context)))

/--
Peel the literal assignment, error test, and decrement lowerings from the
statement chain for one imported initializer.
-/
theorem ImportedCallLoweringData.nonempty
    {context : ToClight.Context}
    {name : String}
    {initialState finalState : ToClight.State}
    {targets : List Clight.Statement}
    (chain :
      GeneratedMain.StatementChain context initialState
        (InitializationClight.statementsToSurface
          (InitializationClight.importedCall name))
        targets finalState) :
    Nonempty
      (ImportedCallLoweringData context name initialState finalState) := by
  have chainEq :
      GeneratedMain.StatementChain context initialState
        [
          (InitializationClight.Statement.assign
            InitializationClight.resultValue
            (Direct.runtimeCall name
              InitializationClight.objectPointer
              [InitializationClight.builtinValue])).toSurface,
          (InitializationClight.Statement.returnIf
            InitializationClight.ioResultIsError
            InitializationClight.resultValue).toSurface,
          InitializationClight.decrementResult.toSurface
        ]
        targets finalState := by
    simpa [InitializationClight.statementsToSurface,
      InitializationClight.importedCall,
      InitializationClight.withErrRet] using chain
  cases chainEq with
  | cons assignmentLowering assignmentTail =>
      cases assignmentTail with
      | cons guardLowering guardTail =>
          cases guardTail with
          | cons decrementLowering decrementTail =>
              cases decrementTail with
              | nil =>
                  exact ⟨{
                    afterAssignment := _
                    afterGuard := _
                    assignmentStatement := _
                    guardStatement := _
                    decrementStatement := _
                    assignmentLowering
                    guardLowering
                    decrementLowering
                  }⟩

/--
Recursive checked-lowering decomposition indexed by the exact imported
initializer-name list selected from the environment.
-/
inductive ImportedCallsLoweringData
    (context : ToClight.Context) :
    ToClight.State → List String → ToClight.State → Type where
  | nil
      (state : ToClight.State) :
      ImportedCallsLoweringData context state [] state
  | cons
      {name : String}
      {names : List String}
      {initialState middleState finalState : ToClight.State}
      (head :
        ImportedCallLoweringData context name initialState middleState)
      (tail :
        ImportedCallsLoweringData context middleState names finalState) :
      ImportedCallsLoweringData context initialState
        (name :: names) finalState

/--
Every lowering chain for imported initializer calls decomposes
recursively into the exact three-statement groups generated for its names.
-/
theorem ImportedCallsLoweringData.nonempty
    {context : ToClight.Context} :
    ∀ {names : List String}
      {initialState finalState : ToClight.State}
      {targets : List Clight.Statement},
      GeneratedMain.StatementChain context initialState
        (InitializationClight.statementsToSurface
          (names.flatMap InitializationClight.importedCall))
        targets finalState →
      Nonempty
        (ImportedCallsLoweringData context initialState names finalState)
  | [], initialState, finalState, targets, chain => by
      cases chain
      exact ⟨.nil initialState⟩
  | name :: names, initialState, finalState, targets, chain => by
      have chainEq :
          GeneratedMain.StatementChain context initialState
            (InitializationClight.statementsToSurface
                (InitializationClight.importedCall name) ++
              InitializationClight.statementsToSurface
                (names.flatMap InitializationClight.importedCall))
            targets finalState := by
        simpa [InitializationClight.statementsToSurface] using chain
      obtain ⟨headTargets, tailTargets, middleState, targets_eq,
          headChain, tailChain⟩ :=
        statementChain_append_decompose chainEq
      obtain ⟨head⟩ :=
        ImportedCallLoweringData.nonempty headChain
      obtain ⟨tail⟩ :=
        ImportedCallsLoweringData.nonempty tailChain
      exact ⟨.cons head tail⟩

/--
The selected initializer supplies the exact recursive lowering
decomposition for all of its imported module calls.
-/
noncomputable def PhaseBodyRemainderLoweringData.importedCalls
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (remainder : PhaseBodyRemainderLoweringData data shape) :
    ImportedCallsLoweringData context
      (data.phaseBody shape).afterRuntimeInitialization
      shape.importedFunctions remainder.afterImports :=
  Classical.choice
    (ImportedCallsLoweringData.nonempty remainder.importedChain)

/--
Proof-relevant inversion of the initializer's final successful return. The
lowered return statement retains the exact extracted expression setup and the
state reached after lowering `lean_io_result_mk_ok(lean_box(0))`.
-/
structure FinalReturnLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) where
  expression : ToClight.LoweredExpr
  afterExpression : ToClight.State
  expressionLowering :
    (ToClight.lowerExpr context InitializationClight.okZero).run
        (data.phaseBodyRemainder shape).afterLocals =
      .ok (expression, afterExpression)
  statement_eq :
    (data.phaseBodyRemainder shape).returnStatement =
      .sequence
        (Clight.Statement.makeSeq expression.setup)
        (.return (some expression.value))
  finalState_eq :
    data.finalState = afterExpression

/--
Invert the exact successful lowering of the terminal initialization return.
-/
theorem FinalReturnLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    Nonempty (FinalReturnLoweringData data shape) := by
  let remainder := data.phaseBodyRemainder shape
  have lowering := remainder.returnLowering
  lowering_cases lowering [ToClight.lowerStatement]
    with ⟨expression, afterExpression⟩
  exact ⟨{
    expression
    afterExpression
    expressionLowering := hexpression
    statement_eq := lowering.1.symm
    finalState_eq := lowering.2.symm
  }⟩

/-- The final-return lowering data for the phase-body shape `shape`, chosen from `FinalReturnLoweringData.nonempty`. -/
noncomputable def LoweringData.finalReturn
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    FinalReturnLoweringData data shape :=
  Classical.choice (FinalReturnLoweringData.nonempty data shape)

end LeanCodegen.EmitC.InitializationSimulation
