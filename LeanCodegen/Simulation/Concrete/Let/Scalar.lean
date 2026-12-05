/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Entry
import LeanCodegen.Simulation.Concrete.Laws
import LeanCodegen.Simulation.Program

/-!
# Concrete scalar literals

The unboxed scalar literals on the concrete model: the assignment, the exact
execution, the recursive relation and entry, the edge, and its framed and
complete-program forms.
-/

/-!
## World-indexed scalar-literal assignments

The five unboxed literals execute without allocating either source
or target storage. This module packages their concrete expression evaluation,
generated-local assignment, unchanged allocation world, source-local write,
and exact readback through the assigned Clight local.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
Array decay is inert for a variable-kind local whose type uses CompCert's
scalar by-value access mode.
-/
private theorem decayArray_localExpr_eq_of_byValue
    (binding : ToClight.LocalBinding)
    (bindingKind : binding.kind = .variable)
    (byValue : ClightSemantics.ByValueType binding.type) :
    ToClight.decayArray (ToClight.localExpr binding) =
      ToClight.localExpr binding := by
  cases binding with
  | mk sourceName identifier type kind =>
      simp only at bindingKind byValue ⊢
      subst kind
      cases byValue <;> rfl

/-- Concrete assignment data for one unboxed literal. -/
structure ScalarLiteralAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState : Runtime.State)
    (initialMemory : Memory.State)
    (declaration : LetDecl .impure)
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (literal : LitValue) : Type where
  scalar :
    LiteralLowering.IsScalarLiteral literal
  ready :
    LiteralTypeReady declaration.type literal
  expression :
    ScalarLiteralExecution
      (clightModel program runtime) LP64ClightContext.context literal
      targetLocals targetTemps initialMemory
      destination.generatedLocal.binding.type
  destinationBlock : Block
  destinationLookup :
    targetLocals destination.generatedLocal.binding.identifier =
      some (destinationBlock, destination.generatedLocal.binding.type)
  finalMemory : Memory.State
  assignment :
    (clightModel program runtime).assign
      destination.generatedLocal.binding.type initialMemory destinationBlock
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield expression.converted
      finalMemory
  valueRelated :
    allocation.ValueRelation
      (scalarLiteralSourceValue literal) expression.converted
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal))
      finalMemory

namespace ScalarLiteralAssignmentExecution

/-- The exact generated singleton assignment executes in three Clight steps. -/
theorem targetSteps
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    (execution :
      ScalarLiteralAssignmentExecution program runtime projectionIds
        directContext loweringState targetLocals targetTemps allocation sourceState
        initialMemory declaration destination literal)
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    (function : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Steps
      (clightModel program runtime) functionEntry
      (.executing function
        (scalarLiteralClightStatement destination literal)
        continuation targetLocals targetTemps initialMemory)
      [(clightModel program runtime).emptyTrace,
        (clightModel program runtime).emptyTrace,
        (clightModel program runtime).emptyTrace]
      (.executing function .skip continuation targetLocals targetTemps
        execution.finalMemory) := by
  have evaluateLeft :
      ClightSemantics.EvalLValue (clightModel program runtime)
        targetLocals targetTemps initialMemory
        (ToClight.localExpr destination.generatedLocal.binding)
        execution.destinationBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      (ClightSemantics.EvalLValue.local
        (temps := targetTemps)
        (memory := initialMemory)
        execution.destinationLookup)
  have assignmentCast :
      (clightModel program runtime).cast execution.expression.rightValue
          (LiteralLowering.scalarLiteralClightExpr
            LP64ClightContext.context literal).typeOf
          (ToClight.localExpr
            destination.generatedLocal.binding).typeOf
          initialMemory =
        some execution.expression.converted := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.expression.cast
  have assignmentAtExpressionType :
      (clightModel program runtime).assign
          (ToClight.localExpr
            destination.generatedLocal.binding).typeOf
          initialMemory execution.destinationBlock
          (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield
          execution.expression.converted execution.finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.assignment
  clight_steps [evaluateLeft, execution.expression.evaluateRight,
    assignmentCast, assignmentAtExpressionType]

/--
Read the newly assigned scalar through the exact generated local at the child
entry.
-/
noncomputable def capturedRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    (execution :
      ScalarLiteralAssignmentExecution program runtime projectionIds
        directContext loweringState targetLocals targetTemps allocation sourceState
        initialMemory declaration destination literal) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals targetTemps allocation execution.finalMemory
      declaration.fvarId (scalarLiteralSourceValue literal) := by
  have byValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type :=
    generatedLocal_byValue_of_impureType destination.generatedLocal
      destination.typeEmission
  have assignedDereference :=
    (byValueAssignment program runtime).byValueReadback
      byValue execution.expression.convertedCasted execution.assignment
  exact {
    sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := destination.destinationSurfaceType
    sourceBinding := destination.generatedLocal.binding
    readBlock := execution.destinationBlock
    targetValue := execution.expression.converted
    argumentEmission := destination.localEmission
    sourceBindingLookup := destination.generatedLocal.resolves
    sourceTypeTranslation := destination.generatedLocal.typeTranslation
    sourceKind := destination.generatedLocal.kind
    sourceLocalLookup := execution.destinationLookup
    valueRelated := execution.valueRelated
    targetObjectCasted := by
      intro _
      exact execution.expression.convertedCasted
    evaluation := by
      have variableRead :
          ClightSemantics.EvalExpr (clightModel program runtime)
            targetLocals targetTemps execution.finalMemory
            (.variable destination.generatedLocal.binding.identifier
              destination.generatedLocal.binding.type)
            execution.expression.converted :=
        .lvalue
          (.local execution.destinationLookup)
          (by
            simpa only [Clight.Expr.typeOf] using assignedDereference)
      rw [decayArray_localExpr_eq_of_byValue
        destination.generatedLocal.binding destination.generatedLocal.kind
        byValue]
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        variableRead
  }

end ScalarLiteralAssignmentExecution

/--
Construct the complete same-world scalar assignment from the generated local
and the current concrete function-state relation.
-/
theorem scalarLiteralAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState initialMemory)
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    {literal : LitValue}
    (scalar : LiteralLowering.IsScalarLiteral literal)
    (ready : LiteralTypeReady declaration.type literal)
    (destinationBlock : Block)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (ScalarLiteralAssignmentExecution program runtime projectionIds
        directContext loweringState targetLocals targetTemps allocation sourceState
        initialMemory declaration destination literal) := by
  rcases
      ScalarLiteralExecution.ofDestination
        (scalarLiteralTargetOfLp64 rfl)
        (Laws.scalarLiteralCasts program runtime)
        (byValueAssignment program runtime) destination scalar ready
        targetLocals targetTemps initialMemory with
    ⟨expression⟩
  have byValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type :=
    generatedLocal_byValue_of_impureType destination.generatedLocal
      destination.typeEmission
  obtain ⟨finalMemory, assignment⟩ :=
    relation.callerLocals.toStoresAvailable.scalar
      (value := expression.converted) byValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type initialMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield expression.converted
        finalMemory := by
    simpa [clightModel] using assignment
  have valueRelated :
      allocation.ValueRelation
        (scalarLiteralSourceValue literal) expression.converted := {
    representation :=
      ValueRelation.ofConcreteScalarCase expression.concrete
    allocated := by
      cases scalar <;> trivial
  }
  exact ⟨{
    scalar := scalar
    ready := ready
    expression := expression
    destinationBlock := destinationBlock
    destinationLookup := destinationLookup
    finalMemory := finalMemory
    assignment := assignment
    valueRelated := valueRelated
    finalRelation :=
      relation.writeAssignLocal destinationLookup declaration.fvarId
        (scalarLiteralSourceValue literal) concreteAssignment
  }⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed execution of scalar literals

This module joins the real scalar-literal emitter and checked lowerer to the
concrete source and Clight executions. The five unboxed literals leave the
allocation world unchanged, write one generated stack local, preserve every
older lexical read, and add the new local to the child scope.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- Source, lowering, and target witness for one scalar-literal let. -/
structure AllocationScalarLiteralExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (literal : LitValue) : Type where
  lowering :
    ScalarLiteralLowering destination literal
  sourceEvaluation :
    EvalLet (Runtime.model primitives) sourceState declaration.type
      declaration.value sourceState (scalarLiteralSourceValue literal)
  targetExecution :
    ScalarLiteralAssignmentExecution program runtime projectionIds
      directContext loweringState targetLocals targetTemps allocation sourceState
      initialMemory declaration destination literal

namespace AllocationScalarLiteralExecution

/-- The exact generated singleton assignment executes in three Clight steps. -/
theorem targetSteps
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal)
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    (function : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Steps
      (clightModel program runtime) functionEntry
      (.executing function
        (scalarLiteralClightStatement destination literal)
        continuation targetLocals targetTemps initialMemory)
      [(clightModel program runtime).emptyTrace,
        (clightModel program runtime).emptyTrace,
        (clightModel program runtime).emptyTrace]
      (.executing function .skip continuation targetLocals targetTemps
        execution.targetExecution.finalMemory) :=
  execution.targetExecution.targetSteps function continuation

/-- Read the newly assigned literal through its exact generated Clight local. -/
noncomputable def capturedRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals targetTemps allocation execution.targetExecution.finalMemory
      declaration.fvarId (scalarLiteralSourceValue literal) :=
  execution.targetExecution.capturedRead

/--
The scalar assignment preserves every older lexical read and adds the newly
bound literal local to the child scope.
-/
noncomputable def afterCapturedReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal)
    (scope : Scope)
    (binderFresh : scope.Fresh declaration.fvarId)
    (variableNamesAccounted :
      VariableNamesAccounted scope)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective : targetLocals.BlocksInjective)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation initialMemory
        sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addVariable declaration.fvarId) loweringState targetLocals
      targetTemps allocation execution.targetExecution.finalMemory
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal)) := by
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type initialMemory
        execution.targetExecution.destinationBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield
        execution.targetExecution.expression.converted
        execution.targetExecution.finalMemory := by
    simpa [clightModel] using execution.targetExecution.assignment
  let readsAfterAssignment :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation
        execution.targetExecution.finalMemory sourceState :=
    reads.ofDistinctBlockAssignment
      (assignment := concreteAssignment)
      (by
        intro argumentId argumentValue inScope sourceRead
        let read := reads.capture inScope sourceRead
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId inScope
        have argument_ne :
            argumentId ≠ declaration.fvarId := by
          intro identifier_eq
          subst argumentId
          exact (binderFresh.name_ne argumentUsed) rfl
        have emittedNamesDistinct :
            Direct.binderName declaration.binderName ≠ read.sourceName :=
          localNamesInjective destination.localEmission
            read.argumentEmission (Ne.symm argument_ne)
        have targetIdentifiersDistinct :
            destination.generatedLocal.binding.identifier ≠
              read.sourceBinding.identifier :=
          ToClight.Context.SourceIdentifiersInjective.identifiers_ne
            LP64ClightContext.sourceIdentifiersInjective
            emittedNamesDistinct
            (loweringIdentifiers destination.generatedLocal.resolves)
            (loweringIdentifiers read.sourceBindingLookup)
        intro blocks_eq
        exact targetIdentifiersDistinct
          (localBlocksInjective
            execution.targetExecution.destinationLookup
            read.sourceLocalLookup blocks_eq))
  exact {
    capture := by
      intro argumentId argumentValue inScope sourceRead
      change
        argumentId = declaration.fvarId ∨
          scope.variables argumentId
        at inScope
      by_cases identifier_eq : argumentId = declaration.fvarId
      · subst argumentId
        have argumentValue_eq :
            argumentValue = scalarLiteralSourceValue literal := by
          exact Option.some.inj (by
            simpa [Runtime.State.write, Runtime.State.read] using
              sourceRead.symm)
        subst argumentValue
        exact execution.capturedRead
      · have previouslyInScope :
            scope.variables argumentId :=
          inScope.resolve_left identifier_eq
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId previouslyInScope
        have name_ne :
            argumentId.name ≠ declaration.fvarId.name :=
          binderFresh.name_ne argumentUsed
        have priorRead :
            sourceState.read argumentId = some argumentValue := by
          rw [Runtime.State.read_write_of_name_ne
            sourceState declaration.fvarId argumentId
            (scalarLiteralSourceValue literal) name_ne] at sourceRead
          exact sourceRead
        exact readsAfterAssignment.capture previouslyInScope priorRead
  }

end AllocationScalarLiteralExecution

/--
The real scalar-literal emission and concrete source runtime assemble into one
exact same-world edge.
-/
theorem scalarLiteralExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState initialMemory)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    {literal : LitValue}
    {sourceValue : Runtime.Value}
    (scalar : LiteralLowering.IsScalarLiteral literal)
    (ready : LiteralTypeReady declaration.type literal)
    (valueShape : declaration.value = .lit literal)
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (compatibility :
      LiteralLowering.TargetCompatibility directContext
        LP64ClightContext.context)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (destinationBlock : Block)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal) := by
  have literalStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.lit literal) evaluatedState sourceValue := by
    simpa only [valueShape] using valueStep
  have concrete :=
    concreteLiteralEvaluation literalRefinement literalStep
  have sourceResult :
      evaluatedState = sourceState ∧
        sourceValue = scalarLiteralSourceValue literal := by
    cases scalar <;> cases concrete <;> exact ⟨rfl, rfl⟩
  rcases sourceResult with ⟨evaluatedState_eq, sourceValue_eq⟩
  subst evaluatedState
  subst sourceValue
  obtain ⟨lowering⟩ :=
    ScalarLiteralLowering.ofEmission compatibility destination
      scalar valueShape emission
  obtain ⟨targetExecution⟩ :=
    scalarLiteralAssignmentExecution program runtime projectionIds
      relation destination scalar ready destinationBlock destinationLookup
  exact ⟨{
    lowering := lowering
    sourceEvaluation := valueStep
    targetExecution := targetExecution
  }⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Recursive world-indexed entry after a scalar literal

This module connects the exact source/lowering/Clight execution theorem for
the five unboxed scalar literals to the lexical certificate expected by the
recursive continuation.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
The exact scalar-literal assignment produces a complete world-indexed lexical
entry for its continuation.
-/
theorem
    AllocationScalarLiteralExecution.afterLexicalEntry
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    {root : Option LexicalRoot}
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal)
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState (.let declaration next) root)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        execution.targetExecution.finalMemory sourceJoins
        (sourceState.write declaration.fvarId
          (scalarLiteralSourceValue literal))
        next root) := by
  have binderFresh :
      entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl valueReady fresh nextReady =>
        exact fresh
  let childReads :=
    execution.afterCapturedReads entry.scope binderFresh
      entry.variableNamesAccounted loweringIdentifiers localNamesInjective
      localBlocksInjective entry.capturedReads
  exact entry.letNext rfl destination childReads

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Recursive world-indexed relation after a scalar literal

This module advances all three recursive layers through the exact
singleton assignment emitted for an unboxed scalar literal:

* the runtime and lexical invariant;
* the checked current-block lowering and declared-local provider;
* the occurrence of that lowering in the generated Clight function.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace AllocationEntryInvariant

/--
Advance the complete recursive invariant through an exact scalar-literal
assignment.
-/
theorem afterScalarLiteral
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext function loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState (.let declaration next) root)
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal) :
    AllocationEntryInvariant program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal))
      next root := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have childLexicalEntry :=
    execution.afterLexicalEntry lexicalEntry
      entry.localEntry.loweringIdentifiers
      entry.localEntry.localNamesInjective
      entry.localEntry.localBlocksInjective
  exact
    entry.afterTargetStep rfl execution.targetExecution.finalRelation
      childLexicalEntry
      entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

namespace AllocationEntryRelation

/--
Advance the checked current-block relation through an exact scalar-literal
prefix.
-/
theorem afterScalarLiteral
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {literal : LitValue}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        function loweringState targetLocals targetTemps allocation initialMemory
        sourceJoins sourceState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal) :
    AllocationEntryRelation program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal))
      next root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [scalarLiteralSurfaceStatement destination
          execution.lowering.surfaceValue] :=
    Except.ok.inj
      (prefixEmission.symm.trans execution.lowering.prefixEmission)
  subst surfacePrefix
  have notTailProp :
      ¬Direct.isTailCall directContext (.let declaration next) := by
    simp only [notTail, Bool.false_eq_true, not_false_eq_true]
  exact {
    invariant := entry.invariant.afterScalarLiteral execution
    checkedLowering :=
      entry.checkedLowering.afterPrefix parentEmission childEmission
        execution.lowering.prefixLowering
    declaredLocals :=
      DeclaredLocals.letNext entry.declaredLocals notTailProp
  }

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
Advance a located entry through the exact generated scalar-literal statement.
-/
theorem afterScalarLiteral
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState
        declaration}
    {literal : LitValue}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal))
      next clightTail root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [scalarLiteralSurfaceStatement destination
          execution.lowering.surfaceValue] :=
    Except.ok.inj
      (prefixEmission.symm.trans execution.lowering.prefixEmission)
  subst surfacePrefix
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  have prefixLabelsEmpty :
      Clight.StatementList.declaredLabels
        [scalarLiteralClightStatement destination literal] = [] := by
    simp [Clight.StatementList.declaredLabels,
      Clight.Statement.declaredLabels,
      scalarLiteralClightStatement]
  rcases
      region.afterPrefix parentEmission childEmission childJoinEmission
        execution.lowering.prefixLowering prefixLabelsEmpty with
    ⟨childRegion⟩
  exact {
    entry := located.entry.afterScalarLiteral notTail execution
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed scalar-literal edges

This module packages the exact source step, emission, Clight
lowering, generated-local assignment, and recursive child relation for one
non-tail unboxed scalar-literal let.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
All source, lowering, target-execution, and recursive-entry witnesses for one
non-tail scalar-literal edge.
-/
structure ScalarLiteralEdge
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (literal : LitValue)
    (clightTail : List Clight.Statement)
    (root : Option LexicalRoot := none) : Type where
  destination :
    LetLocal directContext LP64ClightContext.context loweringState
      declaration
  execution :
    AllocationScalarLiteralExecution program runtime primitives
      projectionIds targetLocals targetTemps allocation sourceState initialMemory
      destination literal
  child :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal))
      next clightTail root

namespace ScalarLiteralEdge

/--
Construct the complete scalar-literal edge from the exact located
entry, source evaluation, and concrete source/target literal laws.
-/
theorem ofLocatedEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    {sourceValue : Runtime.Value}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (scalar : LiteralLowering.IsScalarLiteral literal)
    (valueShape : declaration.value = .lit literal)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (compatibility :
      LiteralLowering.TargetCompatibility directContext
        LP64ClightContext.context)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    Nonempty
      (ScalarLiteralEdge program runtime primitives
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState declaration next literal
        clightTail root) := by
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have literalReady :
      LiteralTypeReady declaration.type literal :=
    CodeReady.letDecl_literalType lexicalEntry.ready valueShape
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  obtain
      ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  rcases
      scalarLiteralExecution program runtime primitives
        projectionIds located.entry.invariant.state destination scalar
        literalReady valueShape prefixEmission compatibility literalRefinement
        valueStep destinationBlock destinationLookup with
    ⟨execution⟩
  exact ⟨{
    destination
    execution
    child := located.afterScalarLiteral notTail execution
  }⟩

end ScalarLiteralEdge

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Framed world-indexed scalar-literal edges

The ordinary scalar-literal edge records the exact source and Clight
assignment. This module additionally preserves the initialized
complete-program memory beneath the generated local frame, matching the
recursive invariant carried by allocating literal branches.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace FramedLocatedEntryRelation

/--
Advance a framed located entry through one exact scalar-literal assignment.
The assignment touches only the generated destination local, whose block was
allocated after complete-program initialization.
-/
def afterScalarLiteral
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState
        declaration}
    {literal : LitValue}
    (entry :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      AllocationScalarLiteralExecution program runtime primitives
        projectionIds targetLocals targetTemps allocation sourceState initialMemory
        destination literal) :
    FramedLocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal))
      next clightTail where
  located := entry.located.afterScalarLiteral notTail execution
  frame :=
    entry.frame.assignLocal execution.targetExecution.destinationLookup
      (by
        simpa [clightModel] using execution.targetExecution.assignment)

end FramedLocatedEntryRelation

/--
A complete scalar-literal edge whose recursive child retains the initialized
complete-program memory beneath the generated local frame.
-/
structure FramedScalarLiteralEdge
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (literal : LitValue)
    (clightTail : List Clight.Statement) : Type where
  edge :
    ScalarLiteralEdge program runtime primitives projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation initialMemory sourceJoins
      sourceState declaration next literal clightTail
  child :
    FramedLocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation
      edge.execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId
        (scalarLiteralSourceValue literal))
      next clightTail

namespace FramedScalarLiteralEdge

/-- Add the preserved complete-program frame to an ordinary scalar edge. -/
def ofEdge
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    {clightTail : List Clight.Statement}
    (located :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (edge :
      ScalarLiteralEdge program runtime primitives projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState declaration next literal clightTail) :
    FramedScalarLiteralEdge program runtime primitives
      projectionIds directContext function functionStringTable
      functionContinuation loweringState targetLocals targetTemps allocation
      initialMemory sourceJoins sourceState declaration next literal
      clightTail where
  edge := edge
  child := located.afterScalarLiteral notTail edge.execution

end FramedScalarLiteralEdge

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Complete-program scalar-literal edges

This module discharges the target-compatibility premise of the world-indexed
scalar-literal edge from the exact complete generated program. No runtime
global is called by an unboxed scalar assignment, so global resolution and
function-classification premises are intentionally absent.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
Translation-unit evidence shared by every scalar-literal occurrence in one
exact generated declaration.
-/
structure ScalarLiteralProgramEnvironment
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (functionDeclaration : Decl .impure)
    (directContext : Direct.Context) : Type where
  directContext_eq :
    directContext = {
      resolved.context runtimeBoundary with
      currentFunction := functionDeclaration.name
      currentParameters := functionDeclaration.params
    }

namespace ScalarLiteralProgramEnvironment

/--
Construct a complete scalar-literal edge with target compatibility derived
from the exact generated translation unit.
-/
theorem scalarLiteralEdge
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    {sourceValue : Runtime.Value}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (scalar : LiteralLowering.IsScalarLiteral literal)
    (valueShape : declaration.value = .lit literal)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    Nonempty
      (ScalarLiteralEdge program runtime primitives
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState declaration next literal
        clightTail root) := by
  have compatibility :
      LiteralLowering.TargetCompatibility directContext
        LP64ClightContext.context :=
    programLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  exact
    ScalarLiteralEdge.ofLocatedEntry program runtime primitives
      projectionIds located scalar valueShape valueStep notTail compatibility
      literalRefinement

end ScalarLiteralProgramEnvironment

end LeanCodegen.CompCert.V318.Concrete.Runtime
