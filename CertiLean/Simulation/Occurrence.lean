/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Declaration

/-!
# The declaration in the assembled program

Whole-declaration execution at the declaration's occurrence in the complete
generated program, and the assembled simulation built on it.
-/

@[expose] public section

/-!
## Assembled whole-declaration simulation

This module selects the exact checked Clight occurrence retained by complete
program assembly and executes the actual boxed declaration whose impure LCNF
value is the recursively verified `code`.
-/

namespace CertiLean.EmitC.DeclarationAssembledSimulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/--
Execution evidence for an actual emitted declaration occurrence selected from
the assembled program.

The selected definition, occurrence-specific input string table, source
declaration value, independent emitted placement, generated recursive body,
and checked Clight execution are all tied to the same occurrence and `code`
index.
-/
structure AssembledDeclarationExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {clightContext : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {program : Clight.ProgramInput}
    (selection :
      LeanObjectTagClight.AssembledFunctionResolution
        model clightContext definition program.definitions)
    {directContext : Direct.Context}
    {code : Code .impure}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        selection.loweredFunction continuation)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {entryLocals callerLocals :
      ClightSemantics.LocalEnvironment model}
    {entryTemps callerTemps :
      ClightSemantics.TempEnvironment model}
    {entryMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State} : Type where
  placementDefinition :
    emitted.definition = definition
  placementStringTable :
    emitted.stringTable = selection.inputStringTable
  outerMemory : model.Memory
  body :
    DeclarationSimulation.RecursiveGeneratedCodeAtStart resultRelation
      directContext clightContext functionEntry selection.loweredFunction
      continuation entryLocals entryTemps outerMemory sourceJoins
      sourceState code emitted
  internalResolution :
    LeanObjectTagClight.InternalDefinitionResolution model
      selection.identifier selection.loweredFunction.function
  globalResolution :
    InternalFunctionExecution.Resolution model callerLocals
      initialMemory selection.identifier
      (ClightSemantics.functionType selection.loweredFunction.function)
      selection.loweredFunction.function
  globalEvaluation :
    ClightSemantics.EvalExpr model callerLocals callerTemps initialMemory
      (.variable selection.identifier
        (ClightSemantics.functionType selection.loweredFunction.function))
      globalResolution.value
  traces : List model.Trace
  steps :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal selection.loweredFunction.function) arguments
        continuation initialMemory)
      traces body.recursive.simulation.targetState
  sourceExecution :
    Exec rt sourceJoins sourceState code body.sourceResult
  resultRelated :
    resultRelation body.sourceResult
      body.recursive.simulation.targetState

/--
Select and execute the actual boxed declaration occurrence retained by
checked program assembly.

The post-unpacking memory is first constructed from the pinned CompCert entry
laws. The caller-provided recursive constructor is then invoked at exactly
that memory, and deterministic emission/lowering identifies its body with the
selected occurrence.
-/
theorem EmittedFunctionStartPlacement.emittedAssembledDeclarationExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {clightContext : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {program : Clight.ProgramInput}
    (selection :
      LeanObjectTagClight.AssembledFunctionResolution
        model clightContext definition program.definitions)
    {directContext : Direct.Context}
    {code : Code .impure}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        selection.loweredFunction continuation)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryLocals callerLocals :
      ClightSemantics.LocalEnvironment model}
    {entryTemps callerTemps :
      ClightSemantics.TempEnvironment model}
    {entryMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    (environment :
      LeanObjectTagClight.ProgramGlobalEnvironment
        model program initialMemory)
    (callerLocalAbsent :
      callerLocals selection.identifier = none)
    (placementDefinition :
      emitted.definition = definition)
    (placementStringTable :
      emitted.stringTable = selection.inputStringTable)
    (boxedEntry :
      RuntimeRefinement.BoxedDeclarationEntry model allocator functionEntry
        directContext baseContext declaration clightContext definition info
        code identifier clightType selection.loweredFunction.function
        arguments arrayBlock arrayOffset initialMemory entryLocals entryTemps
        entryMemory)
    (initialized :
      RuntimeRefinement.InitializedBoxedArgumentArray model clightContext
        declaration.params.size arrayBlock arrayOffset values entryMemory)
    (codeSimulation :
      ∀ outerMemory,
        (let generatedLocal :=
          CertiLean.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
            emitted boxedEntry.emission.requireFunction_eq
            boxedEntry.emission.active boxedEntry.emission.value_eq
            boxedEntry.emission.boxed
              (by simpa [placementDefinition] using boxedEntry.emission.emit_eq)
            boxedEntry.emission.identifier_eq boxedEntry.emission.ofType_eq
         RuntimeRefinement.GeneratedBoxedArgumentExecutionResources
          directContext model clightContext generatedLocal functionEntry
          selection.loweredFunction.function continuation
          entryLocals entryTemps arrayBlock arrayOffset
          [.label emitted.entryLabel
            (Clight.Statement.sourceSeq emitted.bodyStatements)]
          declaration.params.toList.zipIdx emitted.surfaceOuterBefore
          emitted.parameterState emitted.clightOuterBefore
          emitted.bodyInitialLoweringState entryMemory outerMemory) →
        DeclarationSimulation.RecursiveGeneratedCodeAtStart
          resultRelation directContext clightContext functionEntry
          selection.loweredFunction continuation entryLocals entryTemps
          outerMemory sourceJoins sourceState code emitted) :
    Nonempty
      (AssembledDeclarationExecution selection emitted
        (resultRelation := resultRelation)
        (functionEntry := functionEntry)
        (entryLocals := entryLocals)
        (callerLocals := callerLocals)
        (entryTemps := entryTemps)
        (callerTemps := callerTemps)
        (entryMemory := entryMemory)
        (initialMemory := initialMemory)
        (arguments := arguments)
        (sourceJoins := sourceJoins)
        (sourceState := sourceState)) := by
  obtain ⟨compatibility, sourceIdentifiersInjective, compCertLaws,
    ⟨⟨hcontext, hinfo, hactive, hvalue, hemission⟩, hboxed, hidentifier,
      htype⟩, entered, arrayBlockValid⟩ := boxedEntry
  have emittedEmission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some emitted.definition) := by
    simpa [placementDefinition] using hemission
  obtain ⟨outerMemory, body, traces, steps⟩ :=
    CertiLean.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.internalExecutionConstructedWithCompCertMemoryLaws
      emitted
      ⟨compatibility, sourceIdentifiersInjective, compCertLaws,
        ⟨⟨hcontext, hinfo, hactive, hvalue, emittedEmission⟩, hboxed,
          hidentifier, htype⟩, entered, arrayBlockValid⟩
      initialized codeSimulation
  let globalResolution :=
    AssembledSimulation.selectedGlobalFunctionResolution selection
      environment callerLocals callerLocalAbsent
  exact
    ⟨{
      placementDefinition := placementDefinition
      placementStringTable := placementStringTable
      outerMemory := outerMemory
      body := body
      internalResolution := selection.resolution
      globalResolution := globalResolution
      globalEvaluation := globalResolution.evaluation callerTemps
      traces := traces
      steps := steps
      sourceExecution := body.recursive.simulation.sourceExecution
      resultRelated := body.recursive.simulation.resultRelated
    }⟩

end CertiLean.EmitC.DeclarationAssembledSimulation

/-!
## Whole-declaration execution in the complete generated program

This module composes complete generated-C program assembly with the
declaration-indexed recursive impure-LCNF simulation. The selected function is
the occurrence produced while lowering the combined function,
initialization, and process-entry translation unit.
-/

namespace CertiLean.EmitC.ProgramSimulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge

/--
One actual internalized impure-LCNF declaration and its successful
Surface-C emission.
-/
structure EmittedDeclarationOccurrence
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {initialMemory : model.Memory}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program initialMemory)
    (declaration : Decl .impure) where
  definition : Surface.FunctionDefinition
  declarationMember :
    declaration ∈ resolved.internalized.declarations.toList
  emission :
    Direct.emitFunctionDefinition
        (resolved.context runtime) declaration =
      .ok (some definition)

/--
The exact occurrence-specific lowering and concrete global resolution selected
from the complete assembled program.
-/
noncomputable def EmittedDeclarationOccurrence.selection
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {initialMemory : model.Memory}
    {certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext header main}
    {laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program initialMemory}
    {declaration : Decl .impure}
    (occurrence :
      EmittedDeclarationOccurrence certificate laws declaration) :
    LeanObjectTagClight.AssembledFunctionResolution model clightContext
      occurrence.definition certificate.program.definitions :=
  certificate.emittedFunctionResolution laws
    occurrence.declarationMember occurrence.emission

/--
Execute the actual boxed declaration occurrence retained by complete
generated-C lowering and assembly.

The source body is the declaration's own `Code .impure`; the target body is
the literal checked Clight occurrence selected from the complete translation
unit.
-/
theorem EmittedFunctionStartPlacement.emittedProgramDeclarationExecution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {initialMemory : model.Memory}
    {certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext header main}
    {laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program initialMemory}
    {declaration : Decl .impure}
    (occurrence :
      EmittedDeclarationOccurrence certificate laws declaration)
    {directContext : Direct.Context}
    {code : Code .impure}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        occurrence.selection.loweredFunction continuation)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryLocals callerLocals :
      ClightSemantics.LocalEnvironment model}
    {entryTemps callerTemps :
      ClightSemantics.TempEnvironment model}
    {entryMemory : model.Memory}
    {arguments : List model.Value}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    (callerLocalAbsent :
      callerLocals occurrence.selection.identifier = none)
    (placementDefinition :
      emitted.definition = occurrence.definition)
    (placementStringTable :
      emitted.stringTable = occurrence.selection.inputStringTable)
    (boxedEntry :
      RuntimeRefinement.BoxedDeclarationEntry model allocator functionEntry
        directContext (resolved.context runtime) declaration clightContext
        occurrence.definition info code identifier clightType
        occurrence.selection.loweredFunction.function arguments arrayBlock
        arrayOffset initialMemory entryLocals entryTemps entryMemory)
    (initialized :
      RuntimeRefinement.InitializedBoxedArgumentArray model clightContext
        declaration.params.size arrayBlock arrayOffset values entryMemory)
    (codeSimulation :
      ∀ outerMemory,
        (let generatedLocal :=
          DeclarationSimulation.EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
            emitted boxedEntry.emission.requireFunction_eq
            boxedEntry.emission.active boxedEntry.emission.value_eq
            boxedEntry.emission.boxed
              (by simpa [placementDefinition] using boxedEntry.emission.emit_eq)
            boxedEntry.emission.identifier_eq boxedEntry.emission.ofType_eq
         RuntimeRefinement.GeneratedBoxedArgumentExecutionResources
          directContext model clightContext generatedLocal functionEntry
          occurrence.selection.loweredFunction.function continuation
          entryLocals entryTemps arrayBlock arrayOffset
          [.label emitted.entryLabel
            (Clight.Statement.sourceSeq emitted.bodyStatements)]
          declaration.params.toList.zipIdx emitted.surfaceOuterBefore
          emitted.parameterState emitted.clightOuterBefore
          emitted.bodyInitialLoweringState entryMemory outerMemory) →
        DeclarationSimulation.RecursiveGeneratedCodeAtStart
          resultRelation directContext clightContext functionEntry
          occurrence.selection.loweredFunction continuation entryLocals
          entryTemps outerMemory sourceJoins sourceState code emitted) :
    Nonempty
      (DeclarationAssembledSimulation.AssembledDeclarationExecution
        occurrence.selection emitted
        (resultRelation := resultRelation)
        (functionEntry := functionEntry)
        (entryLocals := entryLocals)
        (callerLocals := callerLocals)
        (entryTemps := entryTemps)
        (callerTemps := callerTemps)
        (entryMemory := entryMemory)
        (initialMemory := initialMemory)
        (arguments := arguments)
        (sourceJoins := sourceJoins)
        (sourceState := sourceState)) := by
  let environment :=
    laws.toProgramGlobalEnvironment certificate.definitionNamesNodup
  exact
    DeclarationAssembledSimulation.EmittedFunctionStartPlacement.emittedAssembledDeclarationExecution
      occurrence.selection emitted environment callerLocalAbsent
      placementDefinition placementStringTable boxedEntry initialized
      codeSimulation

end CertiLean.EmitC.ProgramSimulation
