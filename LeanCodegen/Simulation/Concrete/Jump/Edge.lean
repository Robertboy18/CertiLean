/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Jump.Args
import LeanCodegen.Simulation.Block.Cases
import LeanCodegen.Simulation.Concrete.Leaf
import LeanCodegen.Simulation.Jump.Edge

/-!
# The concrete jump edge

The world-indexed jump edge and recursive jump law: destination discovery, the
recursive, located and framed child relations, child entries, and the
complete-program jump arguments.
-/

/-!
## Complete-program jump arguments

This module discharges the translation-unit premises of the world-indexed
jump-argument theorem. The exact complete generated program supplies
natural-literal target compatibility and global resolution of `lean_box`.
Concrete LP64 laws supply the argument execution and fresh temporary used by
every erased head. The translation-unit evidence is the per-function
`ErasedLetProgramEnvironment` that the erased `let`
edge also uses.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

namespace ErasedLetProgramEnvironment

/-- The exact source-stage natural literal `0` is available on the pinned target. -/
theorem zeroEmission
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context) :
    ∃ zeroExpression : Surface.Expr,
      Direct.natLiteral directContext 0 = .ok zeroExpression := by
  refine
    ⟨.integer 0 .none (.int .signed), ?_⟩
  unfold Direct.natLiteral Direct.integerLiteral
  rw [compatibility.target_eq]
  rfl

/-- Resolve the exact source-stage `lean_box` target at one jump entry. -/
def jumpResolvedTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function loweringState
        targetLocals) :
    Clight1.BoxCallExecution.ResolvedTarget
      (clightModel program runtime) targetLocals targetTemps memory
      LP64ClightContext.context header := by
  apply
    Clight1.BoxCallExecution.resolvedTarget_of_function_entry certified header
  · rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime memory
  · exact functionClassification program runtime
  · exact localEntry.functionAllocation
  · exact
      environment.functionNames.runtimeIdentifierAbsent
        Clight1.BoxHeader.boxName header.boxIdentifier
        BoxFunctionNames.boxGeneratedNameSeparation header.boxIdentifier_eq

/--
Instantiate every erased jump-head resource from the exact complete program and
the current world-indexed function entry.
-/
def jumpArgumentLaws
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    JumpArgumentLaws program runtime header projectionIds
      directContext function := by
  let compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  refine {
    erased := ?_
  }
  intro continuation loweringState targetLocals targetTemps allocation sourceState
    memory parameter relation localEntry ready destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  rcases
      BoxExecution.argumentExecutes
        (targetLocals := targetLocals)
        (targetTemps := targetTemps)
        (memory := memory)
        (clight1BoxZeroLiteralSizeCastAvailable program runtime) with
    ⟨arguments⟩
  let target :=
    environment.jumpResolvedTarget header
      (targetTemps := targetTemps) (memory := memory) localEntry
  obtain ⟨zeroExpression, zeroEmission⟩ :=
    zeroEmission compatibility
  rcases
      jumpErasedAssignmentExecution program runtime header
        projectionIds continuation relation arguments target compatibility
        localEntry ready destination fresh zeroExpression zeroEmission with
    ⟨execution⟩
  exact ⟨⟨fresh, execution⟩⟩

/--
Execute a jump-argument list with every runtime and
translation-unit premise derived from the complete generated program.
-/
theorem jumpArguments
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {scope : Scope}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightSuffix : List Clight.Statement}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    {sourceState finalSourceState : Runtime.State}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments sourceValues)
    (stable :
      NameReadiness.JumpCNamesStable directContext parameters arguments)
    (typesReady :
      Readiness.JumpArgumentTypesReady directContext parameters arguments)
    (binding :
      bindParams (Runtime.model primitives) parameters sourceValues sourceState =
        some finalSourceState)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals initialAllocation sourceState initialMemory)
    (argumentReads :
      AllocationRemainingFVarReads program runtime directContext initialLoweringState
        targetLocals initialTemps initialAllocation initialMemory arguments
        sourceValues)
    (entryReads :
      ScopedCapturedReadBoundary program runtime directContext scope
        initialLoweringState targetLocals initialTemps initialAllocation initialMemory
        sourceState)
    (destinations :
      AllocationJumpDestinationBoundary directContext function
        initialLoweringState parameters)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function initialLoweringState
        targetLocals)
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    Nonempty
      (AllocationJumpArgumentsResult (scope := scope) program runtime
        projectionIds directContext function continuation clightSuffix
        parameters arguments sourceValues sourceState finalSourceState
        initialLoweringState targetLocals initialTemps initialAllocation
        initialMemory) :=
  allocationJumpArguments primitives program runtime header projectionIds
    (environment.jumpArgumentLaws header projectionIds) sourceTyped
    argumentsEvaluated
    stable typesReady binding relation argumentReads entryReads destinations
    localEntry suffixNonempty

end ErasedLetProgramEnvironment

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete destination discovery for world-indexed jumps

The selected lexical join supplies the exact generated local for every source
parameter. Certified whole-function placement independently proves that each
identifier/type pair belongs to the enclosing Clight function. This module
combines those compiler facts before any source or target execution begins.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace AllocationJumpStructuralSetup

/--
Recover all concrete jump destinations from lexical selection and certified
whole-function placement.
-/
theorem destinations
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {initialLoweringState : ToClight.State}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : Lean.FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {root : Option LexicalRoot}
    {entry :
      AllocationLexicalEntry program runtime directContext
        lowered.function.returnType initialLoweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState
        (.jmp fvarId arguments) root}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {captureScope : Scope}
    {captureJoins : JoinEnv}
    {captureHistory :
      JoinHistory globals limits captureScope captureJoins}
    (structural :
      AllocationJumpStructuralSetup directContext lowered
        (fvarId := fvarId) (declaration := declaration)
        initialLoweringState continuation captureHistory)
    (selected :
      AllocationLexicalEntry.SelectedJoin
        (declaration := declaration) entry)
    (loweringIdentifiers :
      initialLoweringState.SourceIdentifiersAgree
        LP64ClightContext.context) :
    AllocationJumpDestinationBoundary directContext lowered.function
      initialLoweringState declaration.params.toList := by
  intro parameter parameterMember
  rcases selected.parameterLocals parameter parameterMember with
    ⟨compiler⟩
  exact
    ⟨AllocationJumpDestination.ofCompiler compiler
      (structural.declaredJoinPlacement.parameterLocalMemberInFunction
        parameterMember compiler.parameterEmission compiler.generatedLocal
        loweringIdentifiers)⟩

end AllocationJumpStructuralSetup

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Recursive child entries for world-indexed jumps

After the exact generated parameter assignments finish, execution transfers to
an earlier lexical join label. This module reconstructs the complete recursive
world-indexed invariant at that label from certified compiler placement,
relocated lexical origins, and the final argument-execution state.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace AllocationJumpArgumentsResult

/--
The exact parameter assignments restore the complete recursive invariant at
the selected join body's initial lowering state.
-/
theorem bodyEntry
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightSuffix : List Clight.Statement}
    {sourceJoins : JoinEnv}
    {sourceState finalSourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceValues : List Runtime.Value}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext lowered.function initialLoweringState targetLocals
        initialTemps initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) root)
    (lexicalEntry :
      AllocationLexicalEntry program runtime directContext
        lowered.function.returnType initialLoweringState targetLocals
        initialTemps initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) root)
    (selected :
      AllocationLexicalEntry.SelectedJoin
        (declaration := declaration) lexicalEntry)
    (structural :
      AllocationJumpStructuralSetup directContext lowered
        (fvarId := fvarId) (declaration := declaration)
        initialLoweringState continuation
        selected.selection.captureHistory)
    (sourceJoin :
      sourceJoins fvarId = some declaration)
    (result :
      AllocationJumpArgumentsResult
        (scope := selected.selection.captureScope)
        program runtime projectionIds directContext lowered.function
        continuation clightSuffix declaration.params.toList
        arguments.toList sourceValues sourceState finalSourceState
        initialLoweringState targetLocals initialTemps initialAllocation
        initialMemory) :
    AllocationEntryInvariant program runtime projectionIds
      directContext lowered.function
      structural.joinPlacement.bodyInitialLoweringState targetLocals
      result.finalTemps result.finalAllocation result.finalMemory sourceJoins
      finalSourceState declaration.value root := by
  let destinations :=
    structural.destinations selected entry.localEntry.loweringIdentifiers
  let history :=
    selected.selection.captureHistory.addParams declaration.params.toList
  let initialOrigins :=
    selected.captureLocalOrigins.addParams
      destinations.toParameterOrigins
  let relocations :=
    structural.relocateLocalOrigins entry.localEntry.loweringIdentifiers
      initialOrigins
  let bodyReads :
      ScopedCapturedReadBoundary program runtime directContext
        (selected.selection.captureScope.addParams
          declaration.params.toList)
        structural.joinPlacement.bodyInitialLoweringState targetLocals
        result.finalTemps result.finalAllocation result.finalMemory
        finalSourceState :=
    result.finalReads.relocateLoweringState (by
      intro capturedId sourceValue inScope sourceRead
      let read :=
        result.finalReads.capture inScope sourceRead
      let relocation :=
        Classical.choice (relocations.get inScope)
      let finalStateOrigin :=
        LocalBindingOrigin.rebase
          (finalState := result.finalLoweringState)
          (fun {name binding} lookup => by
            simpa only [result.finalLocals_eq] using lookup)
          relocation.initialOrigin
      have initialBinding_eq :
          relocation.initialOrigin.binding = read.sourceBinding := by
        simpa only [finalStateOrigin,
          LocalBindingOrigin.rebase] using
          read.origin_binding_eq finalStateOrigin
      have sourceName_eq :
          relocation.finalOrigin.sourceName = read.sourceName := by
        have expression_eq :
            (.local relocation.finalOrigin.sourceName
                relocation.finalOrigin.sourceSurfaceType : Surface.Expr) =
              .local read.sourceName read.sourceSurfaceType :=
          Except.ok.inj
            (relocation.finalOrigin.localEmission.symm.trans
              read.argumentEmission)
        injection expression_eq
      simpa only [sourceName_eq, ← relocation.binding_eq,
        initialBinding_eq] using relocation.finalOrigin.bindingLookup)
  let bodyLexicalEntry :
      AllocationLexicalEntry program runtime directContext
        lowered.function.returnType
        structural.joinPlacement.bodyInitialLoweringState targetLocals
        result.finalTemps result.finalAllocation result.finalMemory sourceJoins
        finalSourceState declaration.value root := {
    globals := lexicalEntry.globals
    globalsCovered := lexicalEntry.globalsCovered
    limits := lexicalEntry.limits
    limits_eq_lean64 := lexicalEntry.limits_eq_lean64
    scope :=
      selected.selection.captureScope.addParams declaration.params.toList
    lexicalJoins := selected.selection.captureJoins
    ready := selected.selection.bodyReady
    cNamesReady := selected.bodyCNamesReady
    joinResolutionReady := selected.bodyJoinResolutionReady
    jumpTypesReady := selected.bodyJumpTypesReady
    selfCallsReady := selected.bodySelfCallsReady
    partialApplicationsReady := selected.bodyPartialApplicationsReady
    objectRepresentationsReady := selected.bodyObjectRepresentationsReady
    scalarBoxingReady := selected.bodyScalarBoxingReady
    history := history
    spine := lexicalEntry.spine.joinBody selected.declared
    localOrigins := relocations.finalOrigins
    joinsAgree :=
      JoinEnv.AgreesOnLexicalJoins.addParams
        (selected.selection.captureAgreement.trans
          (lexicalEntry.joinsAgree.restrict
            selected.selection.captureExtends))
        declaration.params.toList
    joinReadiness :=
      selected.captureJoinReadiness.addParams declaration.params.toList
    scalarJoinReadiness :=
      selected.captureScalarJoinReadiness.addParams
        declaration.params.toList
    returnJoinReadiness :=
      selected.captureReturnJoinReadiness.addParams
        declaration.params.toList
    joinLocals :=
      (structural.relocateJoinLocals
          entry.localEntry.loweringIdentifiers
          selected.captureJoinReadiness
          selected.captureJoinLocals).addParams
        declaration.params.toList
    capturedReads := bodyReads
  }
  exact {
    state := result.finalRelation
    lexicalEntry := ⟨bodyLexicalEntry⟩
    localEntry :=
      result.finalLocalEntry.rebaseLoweringStateWithAgreement
        structural.joinPlacement.bodyInitialSourceIdentifiersAgree
    currentParameterLocals := structural.currentParameterLocals
    returnsReady := selected.bodyReturnReady
    partialApplicationLocalsReady :=
      entry.partialApplicationLocalsReady.enterJoin sourceJoin
  }

end AllocationJumpArgumentsResult

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Recursive child relations for world-indexed jumps

The jump assignment proof restores the selected join invariant at the
generated body's initial lowering state. Recursive simulation begins after
that body's automatic-declaration prefix. This module transports the invariant
through that exact checked prefix and attaches the basic-block lowering and
declared-local providers required by `AllocationEntryRelation`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace AllocationJumpArgumentsResult

/--
The exact parameter assignments and generated declaration prefix establish
the complete recursive relation at the selected join's basic block.
-/
theorem bodyRelation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightSuffix : List Clight.Statement}
    {sourceJoins : JoinEnv}
    {sourceState finalSourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceValues : List Runtime.Value}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds
        directContext lowered.function initialLoweringState targetLocals
        initialTemps initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) root)
    (lexicalEntry :
      AllocationLexicalEntry program runtime directContext
        lowered.function.returnType initialLoweringState targetLocals
        initialTemps initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) root)
    (selected :
      AllocationLexicalEntry.SelectedJoin
        (declaration := declaration) lexicalEntry)
    (structural :
      AllocationJumpStructuralSetup directContext lowered
        (fvarId := fvarId) (declaration := declaration)
        initialLoweringState continuation
        selected.selection.captureHistory)
    (sourceJoin :
      sourceJoins fvarId = some declaration)
    (result :
      AllocationJumpArgumentsResult
        (scope := selected.selection.captureScope)
        program runtime projectionIds directContext lowered.function
        continuation clightSuffix declaration.params.toList
        arguments.toList sourceValues sourceState finalSourceState
        initialLoweringState targetLocals initialTemps initialAllocation
        initialMemory) :
    AllocationEntryRelation program runtime projectionIds
      directContext lowered.function
      structural.bodyLowering.lowering.basicInitialState targetLocals
      result.finalTemps result.finalAllocation result.finalMemory sourceJoins
      finalSourceState declaration.value root := by
  let bodyInvariant :=
    result.bodyEntry entry.invariant lexicalEntry selected structural
      sourceJoin
  rcases bodyInvariant.lexicalEntry with ⟨bodyLexicalEntry⟩
  let preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name
              structural.joinPlacement.bodyInitialLoweringState.locals =
            some binding →
          ToClight.findLocal? name
                structural.bodyLowering.lowering.basicInitialState.locals =
              some binding :=
    fun {name binding} initialLookup =>
      ToClight.lowerStatements_preservesLocal LP64ClightContext.context
        structural.bodyLowering.lowering.surfaceDeclarations
        structural.joinPlacement.bodyInitialLoweringState
        structural.bodyLowering.lowering.clightDeclarations
        structural.bodyLowering.lowering.basicInitialState name binding
        structural.bodyLowering.lowering.declarationsLowering initialLookup
  exact {
    invariant :=
      bodyInvariant.afterLowering preservesLocal
        (ToClight.lowerStatements_preservesSourceIdentifiers
          LP64ClightContext.context
          structural.bodyLowering.lowering.surfaceDeclarations
          structural.joinPlacement.bodyInitialLoweringState
          structural.bodyLowering.lowering.clightDeclarations
          structural.bodyLowering.lowering.basicInitialState
          bodyInvariant.localEntry.loweringIdentifiers
          structural.bodyLowering.lowering.declarationsLowering)
        ⟨bodyLexicalEntry.afterLowering preservesLocal⟩
        bodyInvariant.returnsReady
        bodyInvariant.partialApplicationLocalsReady
    checkedLowering := structural.bodyLowering.lowering.checkedBasic
    declaredLocals :=
      DeclaredLocals.ofLowering
        structural.bodyLowering.lowering
  }

end AllocationJumpArgumentsResult

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed jump edges

This module joins the two independently checked halves of an ordinary
world-indexed jump:

* exact execution and lowering of the generated parallel assignments;
* exact resolution of the generated `goto` to the selected join body.

The resulting `JumpEdgeResources` value is the generic resource consumed by
recursive execution induction. Reconstruction of the selected body's lexical
entry remains in `JumpChildEntry`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace AllocationJumpArgumentsResult

/--
Combine the executed assignment prefix with the selected generated label and
the exact recursively simulated join body.
-/
noncomputable def toTargetExecution
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {directContext : Direct.Context}
    {scope : Scope}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    {sourceJoins : JoinEnv}
    {sourceState finalSourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceValues : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {captureScope : Scope}
    {captureJoins : JoinEnv}
    {captureHistory :
      JoinHistory globals limits captureScope captureJoins}
    (structural :
      AllocationJumpStructuralSetup directContext lowered
        (fvarId := fvarId) (declaration := declaration)
        initialLoweringState continuation captureHistory)
    (result :
      AllocationJumpArgumentsResult (scope := scope) program runtime
        projectionIds directContext lowered.function continuation
        (Clight.Statement.goto structural.label :: clightTail)
        declaration.params.toList arguments.toList sourceValues sourceState
        finalSourceState initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory)
    (body :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext LP64ClightContext.context
        structural.bodyLowering.lowering.basicInitialState
        (Clight1FunctionEntry program runtime) lowered.function
        structural.bodyContinuation targetLocals result.finalTemps
        result.finalMemory sourceJoins finalSourceState declaration.value
        sourceResult structural.bodyLowering.lowering.clightJoins) :
    JumpTargetExecution (clightModel program runtime)
      LP64ClightContext.context initialLoweringState
      result.finalLoweringState (Clight1FunctionEntry program runtime)
      lowered.function continuation structural.bodyContinuation targetLocals
      targetLocals initialTemps result.finalTemps initialMemory
      result.finalMemory
      (refinedJumpAssignments declaration.params.toList result.surfaceValues)
      (Direct.binderName declaration.binderName) clightTail
      structural.joinPlacement.labelBodyStatements
      (body.simulation.clightStatements ++
        structural.bodyLowering.lowering.clightJoins) := by
  let generated :=
    structural.bodyLowering.lowering.generated
      (simulation := body.simulation)
  exact {
    label := structural.label
    assignments := result.prefixExecution
    labelResolution := structural.joinPlacement.targetIdentifier
    placement :=
      (structural.joinPlacement.toJumpLabelPlacement
        (jumpContinuation := continuation)).toResolved
          structural.bodyContinuation_eq
    bodyShape := by
      obtain ⟨actualBody, statementLowering, bodiesShape⟩ :=
        ToClight.lowerStatements_singleton_success
          structural.joinPlacement.bodyLowering
      have actualBody_eq :
          actualBody = structural.bodyLowering.clightBody := by
        have singleton_eq :
            [actualBody] = [structural.bodyLowering.clightBody] :=
          bodiesShape.symm.trans structural.bodyLowering.bodies_eq
        injection singleton_eq
      subst actualBody
      have loweredBody :=
        generated.loweredBody_eq
          structural.bodyLowering.lowering.bodyEmission statementLowering
      simpa only [structural.bodyLowering.bodies_eq,
        Clight.Statement.sourceSeq_singleton] using loweredBody
  }

/--
Package a complete world-indexed jump edge for the generic recursive
simulation theorem.
-/
noncomputable def toJumpEdgeResources
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {directContext : Direct.Context}
    {scope : Scope}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    {sourceJoins : JoinEnv}
    {sourceState finalSourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceValues : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    (sourceJoin : sourceJoins fvarId = some declaration)
    (argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceValues)
    (binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceValues sourceState =
        some finalSourceState)
    (resolution :
      JoinResolutionReadiness.JoinAgreement directContext declaration)
    (declarationId :
      declaration.fvarId = fvarId)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {captureScope : Scope}
    {captureJoins : JoinEnv}
    {captureHistory :
      JoinHistory globals limits captureScope captureJoins}
    (structural :
      AllocationJumpStructuralSetup directContext lowered
        (fvarId := fvarId) (declaration := declaration)
        initialLoweringState continuation captureHistory)
    (result :
      AllocationJumpArgumentsResult (scope := scope) program runtime
        projectionIds directContext lowered.function continuation
        (Clight.Statement.goto structural.label :: clightTail)
        declaration.params.toList arguments.toList sourceValues sourceState
        finalSourceState initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory)
    (body :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext LP64ClightContext.context
        structural.bodyLowering.lowering.basicInitialState
        (Clight1FunctionEntry program runtime) lowered.function
        structural.bodyContinuation targetLocals result.finalTemps
        result.finalMemory sourceJoins finalSourceState declaration.value
        sourceResult structural.bodyLowering.lowering.clightJoins) :
    JumpEdgeResources resultRelation directContext LP64ClightContext.context
      (Clight1FunctionEntry program runtime) lowered.function
      (initialLoweringState := initialLoweringState)
      (continuation := continuation)
      (initialLocals := targetLocals)
      (initialTemps := initialTemps)
      (initialMemory := initialMemory)
      (sourceState := sourceState)
      (fvarId := fvarId)
      (arguments := arguments)
      (sourceArguments := sourceValues)
      (clightTail := clightTail)
      body where
  finalLoweringState := result.finalLoweringState
  surfaceArguments := result.surfaceValues
  assignments :=
    refinedJumpAssignments declaration.params.toList result.surfaceValues
  bodyStatements := structural.joinPlacement.labelBodyStatements
  resources := {
    emission := by
      have lexicalArity :
          arguments.size = declaration.params.size :=
        EmitC.Simulation.arguments_size_eq_of_bindParams argumentsEvaluated binding
      have resolvedArity :
          arguments.size = resolution.resolved.params.size :=
        lexicalArity.trans resolution.paramsSize_eq.symm
      have resolvedLookup :
          directContext.joinInfo fvarId =
            some resolution.resolved := by
        rw [← declarationId]
        exact resolution.lookup
      have emittedArguments :
          Direct.emitArgs directContext arguments =
            .ok result.surfaceValues := by
        simpa only [Direct.emitArgs] using result.argumentsEmission
      have emittedResolvedAssignments :
          (resolution.resolved.params.toList.zip
              result.surfaceValues).mapM
              (fun assignment => do
                return Surface.Statement.assign
                  (← Direct.parameterExpression assignment.1)
                  assignment.2) =
            .ok
              (refinedJumpAssignments declaration.params.toList
                result.surfaceValues) :=
        (resolution.assignmentEmission_eq result.surfaceValues).trans
          result.emission
      simpa only [resolution.label] using
        emit_jump resolvedLookup resolvedArity emittedArguments
          emittedResolvedAssignments
    sourceJoin := sourceJoin
    evaluatedArguments := argumentsEvaluated
    binding := binding
    target :=
      result.toTargetExecution
        (resultRelation := resultRelation) structural body
  }

end AllocationJumpArgumentsResult

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Located recursive children for world-indexed jumps

The world-indexed jump assignment theorem establishes the complete recursive
relation at the selected join body. This module couples that relation to the
body's exact region inside the generated Clight function, using the shared
compiler-only join-location theorem.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace AllocationJumpArgumentsResult

/--
The exact parameter assignments establish a located recursive entry at the
selected generated join body.
-/
theorem bodyLocatedRelation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    {sourceJoins : JoinEnv}
    {sourceState finalSourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceValues : List Runtime.Value}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) clightTail root)
    (lexicalEntry :
      AllocationLexicalEntry program runtime directContext
        lowered.function.returnType initialLoweringState targetLocals
        initialTemps initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) root)
    (selected :
      AllocationLexicalEntry.SelectedJoin
        (declaration := declaration) lexicalEntry)
    (structural :
      AllocationJumpStructuralSetup directContext lowered
        (fvarId := fvarId) (declaration := declaration)
        initialLoweringState executionContinuation
        selected.selection.captureHistory)
    (sourceJoin :
      sourceJoins fvarId = some declaration)
    (result :
      AllocationJumpArgumentsResult
        (scope := selected.selection.captureScope)
        program runtime projectionIds directContext lowered.function
        executionContinuation
        (Clight.Statement.goto structural.label :: clightTail)
        declaration.params.toList arguments.toList sourceValues sourceState
        finalSourceState initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory) :
    LocatedEntryRelation program runtime projectionIds
      directContext lowered.function lowered.stringTable functionContinuation
      structural.bodyLowering.lowering.basicInitialState targetLocals
      result.finalTemps result.finalAllocation result.finalMemory sourceJoins
      finalSourceState declaration.value
      structural.bodyLowering.lowering.clightJoins root := by
  rcases located.codeRegion with ⟨⟨_, parentRegion⟩⟩
  rcases
      LoweredFunctionJoinPlacement.locatedBodyCodeRegion
        structural.joinPlacement structural.bodyLowering
        parentRegion.functionLabelsNodup with
    ⟨bodyRegion⟩
  exact {
    entry :=
      result.bodyRelation located.entry lexicalEntry selected structural
        sourceJoin
    codeRegion := ⟨bodyRegion⟩
  }

end AllocationJumpArgumentsResult

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Framed recursive children for world-indexed jumps

The recursive jump argument certificate preserves the initialized
complete-program memory beneath the generated local frame. Combining that
fact with the located child relation yields the strong recursive entry used by
the complete world-indexed execution induction.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC

namespace AllocationJumpArgumentsResult

/--
The exact parameter assignments establish the complete framed and located
recursive entry at the selected join body.
-/
def bodyFramedRelation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    {sourceJoins : JoinEnv}
    {sourceState finalSourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceValues : List Runtime.Value}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {root : Option Simulation.LexicalRoot}
    (entry :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) clightTail root)
    (lexicalEntry :
      AllocationLexicalEntry program runtime directContext
        lowered.function.returnType initialLoweringState targetLocals
        initialTemps initialAllocation initialMemory sourceJoins sourceState
        (.jmp fvarId arguments) root)
    (selected :
      AllocationLexicalEntry.SelectedJoin
        (declaration := declaration) lexicalEntry)
    (structural :
      AllocationJumpStructuralSetup directContext lowered
        (fvarId := fvarId) (declaration := declaration)
        initialLoweringState executionContinuation
        selected.selection.captureHistory)
    (sourceJoin :
      sourceJoins fvarId = some declaration)
    (result :
      AllocationJumpArgumentsResult
        (scope := selected.selection.captureScope)
        program runtime projectionIds directContext lowered.function
        executionContinuation
        (Clight.Statement.goto structural.label :: clightTail)
        declaration.params.toList arguments.toList sourceValues sourceState
        finalSourceState initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory) :
    FramedLocatedEntryRelation program runtime projectionIds
      directContext lowered.function lowered.stringTable functionContinuation
      structural.bodyLowering.lowering.basicInitialState targetLocals
      result.finalTemps result.finalAllocation result.finalMemory sourceJoins
      finalSourceState declaration.value
      structural.bodyLowering.lowering.clightJoins root where
  located :=
    result.bodyLocatedRelation entry.located lexicalEntry selected structural
      sourceJoin
  frame := result.framePreservation entry.frame

end AllocationJumpArgumentsResult

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Recursive jump law for world-indexed execution

This module assembles the jump assignments, generated-label
transfer, located child body, allocation-world extension, and complete-program
memory frame into the generic recursive `JumpEdgeLaw`.

The compiler-only structural environment is kept separate from runtime
argument execution. A certified generated-function placement can therefore
instantiate every selected join without restating any concrete memory law.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
Generated-label structure for every jump selected while recursively
executing one generated function with lexical entries anchored at `root`: for
every located entry at a jump and every join selected by a lexical entry at
that state, the structural setup for the selected join's lexical history at
its declaration.
-/
structure JumpStructuralEnvironment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (root : Option LexicalRoot) : Prop where
  setup :
    ∀ {initialLoweringState : ToClight.State}
        {executionContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals :
          ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {targetTemps :
          ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation}
        {targetMemory : Memory.State}
        {sourceJoins : JoinEnv}
        {sourceState : Runtime.State}
        {fvarId : FVarId}
        {arguments : Array (Arg .impure)}
        {declaration : FunDecl .impure}
        {clightTail : List Clight.Statement},
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation initialLoweringState targetLocals targetTemps
          allocation targetMemory sourceJoins sourceState
          (.jmp fvarId arguments) clightTail root →
        sourceJoins fvarId = some declaration →
          ∀ (lexicalEntry :
              AllocationLexicalEntry program runtime directContext
                lowered.function.returnType initialLoweringState targetLocals
                targetTemps allocation targetMemory sourceJoins sourceState
                (.jmp fvarId arguments) root),
            ∀ (selected :
                AllocationLexicalEntry.SelectedJoin
                  (declaration := declaration) lexicalEntry),
              Nonempty
                (AllocationJumpStructuralSetup directContext lowered
                  (fvarId := fvarId) (declaration := declaration)
                  initialLoweringState executionContinuation
                  selected.selection.captureHistory)

namespace JumpStructuralEnvironment

/--
Combine exact complete-program jump arguments with generated-label placement
to discharge the recursive jump edge at every current allocation world.
-/
theorem toJumpEdgeLaw
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {functionLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceState boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceJoin :
      sourceJoins fvarId = some declaration)
    (argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceArguments)
    (binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceArguments sourceState =
        some boundState) :
    JumpEdgeLaw
      (fun returnContinuation =>
        ResultRelation program runtime primitives projectionIds
          returnContinuation functionLocals rootAllocation)
      directContext LP64ClightContext.context
      (Clight1FunctionEntry program runtime) lowered.function
      (AllocationRecursiveEntryRelation program runtime primitives
        projectionIds directContext lowered functionContinuation
        functionLocals rootAllocation root)
      (sourceJoins := sourceJoins)
      (sourceState := sourceState)
      (boundState := boundState)
      (fvarId := fvarId)
      (arguments := arguments)
      (declaration := declaration)
      (sourceArguments := sourceArguments)
      (sourceResult := sourceResult) where
  edge := by
    intro initialLoweringState executionContinuation initialLocals
      initialTemps initialMemory clightTail parentEntry
    rcases parentEntry with
      ⟨initialLocals_eq, current, rootExtension, ⟨framedEntry⟩⟩
    subst initialLocals
    rcases framedEntry.located.entry.invariant.lexicalEntry with
      ⟨lexicalEntry⟩
    rcases lexicalEntry.selectJoin sourceJoin with
      ⟨selected⟩
    let argumentReads :=
      ScopedCapturedReadBoundary.evalArgsRemainingFVarReads
        selected.argumentsReady lexicalEntry.capturedReads
        argumentsEvaluated
    let entryReads :=
      ScopedCapturedReadBoundary.restrict
        selected.selection.captureExtends lexicalEntry.capturedReads
    rcases
        structural.setup
          (executionContinuation := executionContinuation)
          framedEntry.located sourceJoin lexicalEntry selected with
      ⟨structuralSetup⟩
    let destinations :=
      structuralSetup.destinations selected
        framedEntry.located.entry.invariant.localEntry.loweringIdentifiers
    have suffixNonempty :
        ∀ clightStatements,
          Clight.Statement.sourceSeq
              (clightStatements ++
                Clight.Statement.goto structuralSetup.label :: clightTail) ≠
            .skip := by
      intro clightStatements
      exact
        Clight.Statement.sourceSeq_append_ne_skip_of_right
          clightStatements
          (Clight.Statement.goto structuralSetup.label :: clightTail)
          (Clight.Statement.sourceSeq_cons_ne_skip_of_head
            (Clight.Statement.goto structuralSetup.label) clightTail
            (by
              intro equality
              cases equality))
    rcases
        argumentsEnvironment.jumpArguments header projectionIds sourceTyped
          argumentsEvaluated
          selected.cNamesStable
          selected.jumpTypesReady
          binding framedEntry.located.entry.invariant.state argumentReads
          entryReads destinations
          framedEntry.located.entry.invariant.localEntry suffixNonempty with
      ⟨result⟩
    let child :=
      result.bodyFramedRelation framedEntry lexicalEntry selected
        structuralSetup sourceJoin
    refine
      ⟨structuralSetup.bodyLowering.lowering.basicInitialState,
        structuralSetup.bodyContinuation, functionLocals, result.finalTemps,
        result.finalMemory,
        structuralSetup.bodyLowering.lowering.clightJoins, ?_, ?_, ?_⟩
    · exact
        AllocationRecursiveEntryRelation.ofFramed rfl
          (BlockAllocation.Extends.trans rootExtension result.allocationExtension)
          child
    · rw [structuralSetup.bodyContinuation_eq,
        ClightSemantics.Continuation.callContinuation_afterSourceSeq,
        ClightSemantics.Continuation.callContinuation_afterSourceSeq,
        ClightSemantics.Continuation.callContinuation_callContinuation]
    · intro body
      exact
        ⟨result.toJumpEdgeResources sourceJoin argumentsEvaluated binding
          selected.resolution selected.selection.declarationId
          structuralSetup body⟩

end JumpStructuralEnvironment

end LeanCodegen.CompCert.V318.Concrete.Runtime
