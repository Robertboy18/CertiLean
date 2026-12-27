/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Main.Statements

/-!
# The lowering certificate of generated `main`

`Certificate` records the exact checked lowering of the retained generated `main` at its
occurrence in an executable program: parameters, body statements, intermediate lowering
states and result type. Every occurrence has one (`Certificate.nonempty`), and
`Certificate.ofOccurrence` chooses it.

The theorems follow the body statement by statement. The `argc` and `argv` parameter
bindings survive the insertion of `res` (`Certificate.entryBindings`); the exact
lowerings of the `lean_setup_args` call, the module-initializer call and
`lean_io_mark_end_initialization` are selected as
`GeneratedMainSimulation.InitializationPrefixLoweringData`
(`CertiLean.Simulation.Main.Lowering`). Further theorems fix the body length, the
function's parameters, body, calling convention, return type, parameter types and
function type, and evaluate the wrapper's two literal-zero arguments against those
parameter types.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain

open Lean

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
Lowering certificate for the retained generated `main`.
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
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    (occurrence : EntryAdapter.MainOccurrence executable) where
  parameters : List (Clight.Ident × Clight.CType)
  parameterState : ToClight.State
  body : List Clight.Statement
  finalState : ToClight.State
  resultType : Clight.CType
  parameterLowering :
    ((EntryPointClight.mainDefinition executable.entryPoint
        context.target.charSignedness).parameters.mapM
      (ToClight.addParameter context)).run
        { stringTable := occurrence.inputStringTable } =
      .ok (parameters, parameterState)
  bodyChain :
    StatementChain context parameterState
      (sourceBody executable.entryPoint
        context.target.charSignedness)
      body finalState
  resultLowering :
    ToClight.ofType context
        (EntryPointClight.mainDefinition executable.entryPoint
          context.target.charSignedness).result =
      .ok resultType
  lowered_eq :
    occurrence.loweredFunction = {
      function := {
        returnType := resultType
        callingConvention := Clight.defaultCallingConvention
        parameters := parameters
        variables := finalState.variables.reverse
        temporaries := finalState.temporaries
        body := Clight.Statement.sourceSeq body
      }
      stringTable := finalState.stringTable
      stringGlobals :=
        finalState.newStrings.reverse.map fun (value, identifier) =>
          ToClight.stringGlobal context identifier value
    }

/-- Every occurrence of the retained generated `main` has a certificate: its checked lowering
`occurrence.lowering_eq` splits into the parameter, body, and result-type lowerings, and the body lowering gives
the statement chain. -/
theorem Certificate.nonempty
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
    (occurrence : EntryAdapter.MainOccurrence executable) :
    Nonempty (Certificate occurrence) := by
  classical
  obtain ⟨parameters, parameterState, body, finalState, resultType,
      parameterLowering, bodyLowering, resultLowering, lowered_eq⟩ :=
    lowerFunction_decompose occurrence.lowering_eq
  have sourceBodyLowering :
      (ToClight.lowerStatements context
        (sourceBody executable.entryPoint
          context.target.charSignedness)).run parameterState =
        .ok (body, finalState) := by
    rw [sourceBody_eq_mainDefinition]
    exact bodyLowering
  exact ⟨{
      parameters := parameters
      parameterState := parameterState
      body := body
      finalState := finalState
      resultType := resultType
      parameterLowering := parameterLowering
      bodyChain := StatementChain.ofLowering sourceBodyLowering
      resultLowering := resultLowering
      lowered_eq := lowered_eq
    }⟩

/-- The certificate of `occurrence` chosen by `Classical.choice` from `Certificate.nonempty`. -/
noncomputable def Certificate.ofOccurrence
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
    (occurrence : EntryAdapter.MainOccurrence executable) :
    Certificate occurrence :=
  Classical.choice (Certificate.nonempty occurrence)

/-- The certified body is the `BodyLowering` of generated `main` from the parameter state to the final state: the
lowerings of `resultDeclaration`, `setupArguments`, `initializeModule`, `markEndInitialization`,
`runAfterInitialization`, `finalizeTaskManager`, and `returnResult` in turn, and the body is the list of those
seven lowered statements. -/
theorem Certificate.bodyLowering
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
    (certificate : Certificate occurrence) :
    BodyLowering context executable.entryPoint
      context.target.charSignedness certificate.parameterState
      certificate.body certificate.finalState :=
  BodyLowering.ofChain certificate.bodyChain

/-- The certified parameters are the `ParameterLowering` of `argc` and `argv`: from the occurrence's input string
table, `addParameter` lowers `argc` at `EntryAdapter.signedIntType` and then `argv` at `argumentVectorType`, at the
identifiers `context` assigns to those names, and ends in the certified parameter state. -/
theorem Certificate.parametersLowering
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
    (certificate : Certificate occurrence) :
    ParameterLowering context context.target.charSignedness
      occurrence.inputStringTable certificate.parameters
      certificate.parameterState := by
  have twoParameterLowering :
      ([{ type := EntryPointClight.signedInt
          name := some "argc" },
        { type :=
            EntryPointClight.argumentVector
              context.target.charSignedness
          name := some "argv" }].mapM
        (ToClight.addParameter context)).run
          { stringTable := occurrence.inputStringTable } =
        .ok (certificate.parameters, certificate.parameterState) := by
    simpa [EntryPointClight.mainDefinition] using
      certificate.parameterLowering
  obtain ⟨argcResult, afterArgc, argvResult,
      argcLowering, argvLowering, parameters_eq⟩ :=
    lowerParameters_two_decompose twoParameterLowering
  obtain ⟨argcIdentifier, argcType, argcIdentifier_eq,
      argcTypeLowering, argcResult_eq⟩ :=
    addParameter_decompose (parameter := {
      type := EntryPointClight.signedInt
      name := some "argc"
    }) rfl argcLowering
  obtain ⟨argvIdentifier, argvType, argvIdentifier_eq,
      argvTypeLowering, argvResult_eq⟩ :=
    addParameter_decompose (parameter := {
      type :=
        EntryPointClight.argumentVector context.target.charSignedness
      name := some "argv"
    }) rfl argvLowering
  have argcType_eq :
      argcType = EntryAdapter.signedIntType := by
    simp only [EntryPointClight.signedInt, ToClight.ofType,
      ToClight.intType,
      Pure.pure, Except.pure] at argcTypeLowering
    exact (Except.ok.inj argcTypeLowering).symm
  have argvType_eq :
      argvType =
        argumentVectorType context.target.charSignedness := by
    simp only [EntryPointClight.argumentVector,
      EntryPointClight.charPointer, ToClight.ofType,
      ToClight.pointerType, ToClight.charType,
      Pure.pure, Except.pure] at argvTypeLowering
    exact (Except.ok.inj argvTypeLowering).symm
  refine ⟨argcIdentifier, argvIdentifier, afterArgc,
    argcIdentifier_eq, argvIdentifier_eq, ?_, ?_, ?_⟩
  · simpa [argcResult_eq, argcType_eq] using argcLowering
  · simpa [argvResult_eq, argvType_eq] using argvLowering
  · simpa [argcResult_eq, argvResult_eq, argcType_eq,
      argvType_eq] using parameters_eq

/--
The first checked statement of generated `main` advances the lowering state
only by inserting `res`. The exact `argc` and `argv` parameter bindings survive
that insertion.
-/
theorem Certificate.entryBindings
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
    (certificate : Certificate occurrence) :
    ∃ afterDeclaration : ToClight.State,
      (ToClight.lowerStatement context resultDeclaration).run
          certificate.parameterState =
        .ok (.skip, afterDeclaration) ∧
      EntryBindings context context.target.charSignedness
        afterDeclaration := by
  obtain ⟨afterDeclaration, afterSetupArguments,
      afterInitializeModule,
      afterMarkEndInitialization, afterRunAfterInitialization,
      afterFinalizeTaskManager, declaration, setupStatement,
      initializeModuleStatement,
      markEndInitializationStatement, runAfterInitializationStatement,
      finalizeTaskManagerStatement, returnResultStatement,
      declarationLowering, setupArgumentsLowering,
      initializeModuleLowering,
      markEndInitializationLowering, runAfterInitializationLowering,
      finalizeTaskManagerLowering, returnResultLowering, body_eq⟩ :=
    certificate.bodyLowering
  obtain ⟨argcIdentifier, argvIdentifier, afterArgc,
      argcIdentifier_eq, argvIdentifier_eq,
      argcLowering, argvLowering, parameters_eq⟩ :=
    certificate.parametersLowering
  have argcTypeLowering :
      ToClight.ofType context EntryPointClight.signedInt =
        .ok EntryAdapter.signedIntType := by
    simp [EntryPointClight.signedInt, ToClight.ofType,
      ToClight.intType,
      EntryAdapter.signedIntType, Pure.pure, Except.pure]
  have argvTypeLowering :
      ToClight.ofType context
          (EntryPointClight.argumentVector
            context.target.charSignedness) =
        .ok (argumentVectorType context.target.charSignedness) := by
    simp [EntryPointClight.argumentVector,
      EntryPointClight.charPointer, ToClight.ofType,
      ToClight.pointerType, ToClight.charType,
      argumentVectorType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have argcAfterArgc :
      ToClight.findLocal? "argc" afterArgc.locals =
        some {
          sourceName := "argc"
          identifier := argcIdentifier
          type := EntryAdapter.signedIntType
          kind := .variable
        } :=
    ToClight.addParameter_resolves_eq
      (parameter := {
        type := EntryPointClight.signedInt
        name := some "argc"
      })
      rfl argcIdentifier_eq argcTypeLowering argcLowering
  have argcAtParameters :
      ToClight.findLocal? "argc" certificate.parameterState.locals =
        some {
          sourceName := "argc"
          identifier := argcIdentifier
          type := EntryAdapter.signedIntType
          kind := .variable
        } :=
    ToClight.addParameter_preserves_existing_local
      argvLowering argcAfterArgc
  have argvAtParameters :
      ToClight.findLocal? "argv" certificate.parameterState.locals =
        some {
          sourceName := "argv"
          identifier := argvIdentifier
          type := argumentVectorType context.target.charSignedness
          kind := .variable
        } :=
    ToClight.addParameter_resolves_eq
      (parameter := {
        type :=
          EntryPointClight.argumentVector
            context.target.charSignedness
        name := some "argv"
      })
      rfl argvIdentifier_eq argvTypeLowering argvLowering
  have argcAfterDeclaration :
      ToClight.findLocal? "argc" afterDeclaration.locals =
        some {
          sourceName := "argc"
          identifier := argcIdentifier
          type := EntryAdapter.signedIntType
          kind := .variable
        } :=
    ToClight.lower_declaration_without_initializer_preserves_local
      declarationLowering argcAtParameters
  have argvAfterDeclaration :
      ToClight.findLocal? "argv" afterDeclaration.locals =
        some {
          sourceName := "argv"
          identifier := argvIdentifier
          type := argumentVectorType context.target.charSignedness
          kind := .variable
        } :=
    ToClight.lower_declaration_without_initializer_preserves_local
      declarationLowering argvAtParameters
  obtain ⟨resultIdentifier, resultIdentifier_eq,
      declaration_eq, resultAfterDeclaration⟩ :=
    ResultDeclarationLowering.ofLowering declarationLowering
  refine ⟨afterDeclaration, ?_, ?_⟩
  · simpa [declaration_eq] using declarationLowering
  · exact ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcAfterDeclaration, argvAfterDeclaration,
      resultAfterDeclaration⟩

/-- The lowered function's parameters are the certified parameters. -/
theorem Certificate.functionParameters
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
    (certificate : Certificate occurrence) :
    occurrence.loweredFunction.function.parameters =
      certificate.parameters := by
  rw [certificate.lowered_eq]

/-- The lowered function's body is `Clight.Statement.sourceSeq` of the certified body statements. -/
theorem Certificate.functionBody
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
    (certificate : Certificate occurrence) :
    occurrence.loweredFunction.function.body =
      Clight.Statement.sourceSeq certificate.body := by
  rw [certificate.lowered_eq]

/-- The lowered function has the calling convention `Clight.defaultCallingConvention`. -/
theorem Certificate.callingConvention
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
    (certificate : Certificate occurrence) :
    occurrence.loweredFunction.function.callingConvention =
      Clight.defaultCallingConvention := by
  rw [certificate.lowered_eq]

/-- The lowered function returns `EntryAdapter.signedIntType`, the lowering of the `int` result type of generated
`main`. -/
theorem Certificate.returnType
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
    (certificate : Certificate occurrence) :
    occurrence.loweredFunction.function.returnType =
      EntryAdapter.signedIntType := by
  have resultType_eq :
      certificate.resultType = EntryAdapter.signedIntType := by
    have resultLowering := certificate.resultLowering
    simp only [EntryPointClight.mainDefinition,
      EntryPointClight.signedInt, ToClight.ofType,
      ToClight.intType,
      Pure.pure, Except.pure] at resultLowering
    exact (Except.ok.inj resultLowering).symm
  rw [certificate.lowered_eq, resultType_eq]

/--
The retained generated `main` has exactly the `argc` and `argv`
parameter types, independently of the concrete identifiers selected by the
immutable lowering context.
-/
theorem Certificate.parameterTypes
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
    (certificate : Certificate occurrence) :
    occurrence.loweredFunction.function.parameters.map Prod.snd = [
      EntryAdapter.signedIntType,
      argumentVectorType context.target.charSignedness
    ] := by
  rw [certificate.functionParameters]
  obtain ⟨argcIdentifier, argvIdentifier, afterArgc,
      argcIdentifier_eq, argvIdentifier_eq, argcLowering, argvLowering,
      parameters_eq⟩ :=
    certificate.parametersLowering
  simp [parameters_eq]

/--
The exact Clight type classified at the adapter call site.
-/
theorem Certificate.functionType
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
    (certificate : Certificate occurrence) :
    ClightSemantics.functionType
        occurrence.loweredFunction.function =
      .function [
          EntryAdapter.signedIntType,
          argumentVectorType context.target.charSignedness
        ]
        EntryAdapter.signedIntType
        Clight.defaultCallingConvention := by
  simp only [ClightSemantics.functionType, certificate.parameterTypes,
    certificate.returnType, certificate.callingConvention]

/--
The wrapper's two literal-zero arguments evaluate against the exact generated
`main` parameter types. Only the model's two concrete cast computations remain:
signed-zero to signed-zero, and signed-zero to the generated `char **` type.
-/
theorem Certificate.evaluateWrapperArguments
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
    {model : ClightSemantics.Model}
    (certificate : Certificate occurrence)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argvValue : model.Value)
    (signedZeroCast :
      model.cast (model.intValue 0)
          EntryAdapter.signedIntType EntryAdapter.signedIntType memory =
        some (model.intValue 0))
    (argvZeroCast :
      model.cast (model.intValue 0)
          EntryAdapter.signedIntType
          (argumentVectorType context.target.charSignedness) memory =
        some argvValue) :
    ClightSemantics.EvalExprList model locals temps memory
      EntryAdapter.callArguments
      (occurrence.loweredFunction.function.parameters.map Prod.snd)
      [model.intValue 0, argvValue] := by
  rw [certificate.functionParameters]
  obtain ⟨argcIdentifier, argvIdentifier, afterArgc,
      argcIdentifier_eq, argvIdentifier_eq, argcLowering, argvLowering,
      parameters_eq⟩ :=
    certificate.parametersLowering
  rw [parameters_eq]
  exact .cons .constInt signedZeroCast <|
    .cons .constInt argvZeroCast .nil

end CertiLean.EmitC.GeneratedMain
