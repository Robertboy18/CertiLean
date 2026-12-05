/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Let.Erased
import LeanCodegen.Simulation.Concrete.Lexical
import LeanCodegen.Simulation.Let.Erased
import LeanCodegen.Simulation.Concrete.Jump.Setup

/-!
# World-indexed erased jump assignments

This module composes the exact emitted `lean_box(0)` assignment for one erased
LCNF jump argument with its concrete Clight1 execution. The helper call grows
only the target allocation world; the following local store binds the erased
value to the exact generated join-parameter destination.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

/-- An erased jump destination has the concrete runtime object-pointer type. -/
theorem jumpErasedDestinationType
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (ready :
      Direct.ofImpureType parameter.type =
        .ok .leanObjectPointer)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) :
    destination.generatedLocal.binding.type =
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context := by
  have destinationSurfaceType :
      destination.destinationSurfaceType = .leanObjectPointer :=
    Readiness.erasedDestinationType_eq ready
      destination.parameterEmission
  have translatedObject :
      ToClight.ofType LP64ClightContext.context
          destination.destinationSurfaceType =
        .ok
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context) := by
    rw [destinationSurfaceType]
    exact EmitC.RuntimeHeaderClight.ofType_leanObjectPointer LP64ClightContext.context
  exact
    Except.ok.inj
      (destination.generatedLocal.typeTranslation.symm.trans
        translatedObject)

/-- Concrete execution of one erased jump-parameter assignment. -/
structure JumpErasedAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState : Runtime.State)
    (initialMemory : Memory.State)
    (parameter : Param .impure)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)) : Type where
  ready :
    Direct.ofImpureType parameter.type =
      .ok .leanObjectPointer
  lowering :
    Clight1.JumpErasedLowering header
      destination.toJoinParameterLocal fresh
  localEntry :
    JumpLocalEntry (clightModel program runtime)
      LP64ClightContext.context directContext function loweringState
      targetLocals
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation sourceState initialMemory
  targetExecution :
    Clight1ErasedAssignmentExecution program runtime header
      projectionIds function continuation targetLocals targetTemps allocation
      sourceState initialMemory fresh.identifier
      destination.generatedLocal.binding parameter.fvarId

namespace JumpErasedAssignmentExecution

/-- The exact Surface-C statement emitted for this erased argument. -/
def surfaceStatement
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh) :
    Surface.Statement :=
  Clight1.jumpErasedSurfaceStatement
    destination.toJoinParameterLocal
    execution.lowering.zeroExpression

/-- The exact Clight1 statement produced by lowering this assignment. -/
def clightStatement
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (_execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh) :
    Clight.Statement :=
  Clight1.jumpErasedClightStatement header
    destination.toJoinParameterLocal fresh

/-- Checked lowering returns the exact statement and fresh-temporary state. -/
theorem statementLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh) :
    (ToClight.lowerStatement LP64ClightContext.context
      execution.surfaceStatement).run loweringState =
      .ok (execution.clightStatement, fresh.finalState) :=
  execution.lowering.statementLowering

/-- The exact generated call and assignment execute in concrete Clight1. -/
theorem targetSteps
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh)
    (executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Steps
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      (.executing function execution.clightStatement executionContinuation
        targetLocals targetTemps initialMemory)
      ((clightModel program runtime).emptyTrace ::
        ([(clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace] ++
          [(clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace]) ++
        [(clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace])
      (.executing function .skip executionContinuation targetLocals
        (targetTemps.set fresh.identifier (.long Word64.one))
        execution.targetExecution.finalMemory) := by
  have steps :=
    (execution.targetExecution.assignment.rebaseContinuation
      (finalContinuation := executionContinuation)).steps
  simpa [clightStatement,
    Clight1.jumpErasedClightStatement,
    Clight1.BoxCallExecution.CallAssignmentExecution.rebaseContinuation,
    execution.targetExecution.resultValue_eq] using steps

/-- Prepend this exact erased assignment to a certified statement tail. -/
noncomputable def prepend
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory finalMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function
        initialLoweringState parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        initialLoweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation
        initialLoweringState initialLocals initialTemps allocation sourceState
        initialMemory parameter destination fresh)
    {surfaceStatements : List Surface.Statement}
    {clightSuffix : List Clight.Statement}
    (tail :
      SemanticBridge.StatementPrefixExecution
        (clightModel program runtime) LP64ClightContext.context
        fresh.finalState finalLoweringState
        (Clight1FunctionEntry program runtime) function continuation
        initialLocals
        (initialTemps.set fresh.identifier (.long Word64.one))
        execution.targetExecution.finalMemory finalLocals finalTemps
        finalMemory surfaceStatements clightSuffix)
    (tailNonempty :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    SemanticBridge.StatementPrefixExecution
      (clightModel program runtime) LP64ClightContext.context
      initialLoweringState finalLoweringState
      (Clight1FunctionEntry program runtime) function continuation
      initialLocals initialTemps initialMemory finalLocals finalTemps
      finalMemory
      (execution.surfaceStatement :: surfaceStatements) clightSuffix := by
  exact
    SemanticBridge.StatementPrefixExecution.cons tail
      execution.statementLowering
      (execution.targetSteps
        (.sequence
          (Clight.Statement.sourceSeq
            (tail.clightStatements ++ clightSuffix))
          continuation))
      (by
        simp [clightStatement,
          Clight1.jumpErasedClightStatement])
      tailNonempty

/-- The assignment cast leaves the canonical erased target value unchanged. -/
theorem convertedValue_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh) :
    execution.targetExecution.assignment.convertedValue =
      .long Word64.one := by
  have cast := execution.targetExecution.assignment.castResult
  have destinationType :=
    jumpErasedDestinationType execution.ready destination
  rw [execution.targetExecution.resultValue_eq] at cast
  simpa [ToClight.localExpr, destination.generatedLocal.kind,
    Clight.Expr.typeOf, destinationType, clightModel, Scalar.cast,
    classifyCast, RuntimeHeaderClight.objectPointerType,
    InitializationHeaderClight.objectPointerType,
    GeneratedMain.objectPointerType, ToClight.pointerType] using cast.symm

/-- The concrete assignment stores through the exact destination local. -/
theorem assignmentAtDestination
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh) :
    Memory.assign program.composites
      destination.generatedLocal.binding.type
      execution.targetExecution.callMemory
      execution.targetExecution.assignment.block
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield
      execution.targetExecution.assignment.convertedValue
      execution.targetExecution.finalMemory := by
  have evaluateLeft :
      ClightSemantics.EvalLValue (clightModel program runtime)
        targetLocals
        (targetTemps.set fresh.identifier
          execution.targetExecution.assignment.resultValue)
        execution.targetExecution.callMemory
        (.variable destination.generatedLocal.binding.identifier
          destination.generatedLocal.binding.type)
        execution.targetExecution.assignment.block
        execution.targetExecution.assignment.offset
        execution.targetExecution.assignment.bitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      execution.targetExecution.assignment.evaluateLeft
  have location :=
    ClightSemantics.EvalLValue.variable_location_of_local
      evaluateLeft execution.targetExecution.destinationLookup
  rcases location with ⟨_, offset_eq, bitfield_eq⟩
  change
    (clightModel program runtime).assign
      destination.generatedLocal.binding.type
      execution.targetExecution.callMemory
      execution.targetExecution.assignment.block
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield
      execution.targetExecution.assignment.convertedValue
      execution.targetExecution.finalMemory
  simpa [ToClight.localExpr, destination.generatedLocal.kind,
    Clight.Expr.typeOf, offset_eq, bitfield_eq] using
    execution.targetExecution.assignment.assignResult

/-- Read the newly bound erased parameter from its generated Clight local. -/
noncomputable def capturedRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh) :
    AllocationCapturedLocalRead program runtime directContext fresh.finalState
      targetLocals
      (targetTemps.set fresh.identifier (.long Word64.one))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory parameter.fvarId
      Runtime.Value.erased := by
  let rebased :=
    destination.rebaseLoweringState
      (Clight1.JumpErasedLowering.locals_eq execution.lowering)
  have destinationType :=
    jumpErasedDestinationType execution.ready destination
  have convertedValue_eq := execution.convertedValue_eq
  have convertedCasted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type
        execution.targetExecution.assignment.convertedValue :=
    (byValueAssignment program runtime).castedAfterCast
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf] using
            execution.targetExecution.assignment.castResult)
  have assignedDereference :=
    (byValueAssignment program runtime).byValueReadback
      destination.byValue convertedCasted execution.assignmentAtDestination
  rw [convertedValue_eq] at assignedDereference
  exact {
    sourceName := rebased.destinationName
    sourceSurfaceType := rebased.destinationSurfaceType
    sourceBinding := rebased.generatedLocal.binding
    readBlock := execution.targetExecution.assignment.block
    targetValue := .long Word64.one
    argumentEmission := rebased.parameterLocalEmission
    sourceBindingLookup := rebased.generatedLocal.resolves
    sourceTypeTranslation := rebased.generatedLocal.typeTranslation
    sourceKind := rebased.generatedLocal.kind
    sourceLocalLookup := by
      change
        targetLocals destination.generatedLocal.binding.identifier =
          some
            (execution.targetExecution.assignment.block,
              destination.generatedLocal.binding.type)
      exact execution.targetExecution.destinationLookup
    valueRelated := execution.targetExecution.erasedRelated
    targetObjectCasted := by
      intro _
      rw [convertedValue_eq] at convertedCasted
      simpa [rebased] using convertedCasted
    evaluation := by
      have rebasedLookup :
          targetLocals rebased.generatedLocal.binding.identifier =
            some
              (execution.targetExecution.assignment.block,
                rebased.generatedLocal.binding.type) := by
        simpa [rebased] using
          execution.targetExecution.destinationLookup
      have variableRead :
          ClightSemantics.EvalExpr (clightModel program runtime)
            targetLocals
            (targetTemps.set fresh.identifier (.long Word64.one))
            execution.targetExecution.finalMemory
            (.variable rebased.generatedLocal.binding.identifier
              rebased.generatedLocal.binding.type)
            (.long Word64.one) :=
        .lvalue
          (.local rebasedLookup)
          (by
            simpa [rebased, Clight.Expr.typeOf] using
              assignedDereference)
      have decay :=
        generatedLocal_decay_of_impureType rebased.generatedLocal
          (parameterExpression_type rebased.parameterEmission)
      rw [decay]
      simpa [ToClight.localExpr, rebased.generatedLocal.kind] using
        variableRead
  }

/--
The helper call and store preserve older lexical reads and add the erased
join parameter to the child scope.
-/
noncomputable def afterCapturedReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation initialMemory
        sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addParam parameter) fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long Word64.one))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory
      (sourceState.write parameter.fvarId Runtime.Value.erased) := by
  let readsAfterCall :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals
        (targetTemps.set fresh.identifier (.long Word64.one))
        execution.targetExecution.laterAllocation
        execution.targetExecution.callMemory sourceState :=
    reads.transport execution.initialRelation.callerLocals
      execution.targetExecution.allocationExtension
      execution.targetExecution.callPreservation
  exact {
    capture := by
      intro capturedId capturedValue inScope capturedSourceRead
      change
        capturedId = parameter.fvarId ∨ scope.variables capturedId
        at inScope
      by_cases identifier_eq : capturedId = parameter.fvarId
      · subst capturedId
        have capturedValue_eq :
            capturedValue = Runtime.Value.erased := by
          exact Option.some.inj (by
            simpa [Runtime.State.write, Runtime.State.read] using
              capturedSourceRead.symm)
        subst capturedValue
        exact execution.capturedRead
      · have previouslyInScope :
            scope.variables capturedId :=
          inScope.resolve_left identifier_eq
        have name_ne :
            capturedId.name ≠ parameter.fvarId.name := by
          intro name_eq
          apply identifier_eq
          cases capturedId
          cases parameter.fvarId
          simp_all
        have priorRead :
            sourceState.read capturedId = some capturedValue := by
          rw [Runtime.State.read_write_of_name_ne sourceState
            parameter.fvarId capturedId Runtime.Value.erased name_ne]
            at capturedSourceRead
          exact capturedSourceRead
        let prior := readsAfterCall.capture previouslyInScope priorRead
        have emittedNamesDistinct :
            destination.destinationName ≠ prior.sourceName :=
          execution.localEntry.localNamesInjective
            destination.parameterLocalEmission prior.argumentEmission
            (Ne.symm identifier_eq)
        have targetIdentifiersDistinct :
            destination.generatedLocal.binding.identifier ≠
              prior.sourceBinding.identifier :=
          ToClight.Context.SourceIdentifiersInjective.identifiers_ne
            LP64ClightContext.sourceIdentifiersInjective
            emittedNamesDistinct
            (execution.localEntry.loweringIdentifiers
              destination.generatedLocal.resolves)
            (execution.localEntry.loweringIdentifiers
              prior.sourceBindingLookup)
        have blocksDistinct :
            execution.targetExecution.assignment.block ≠
              prior.readBlock := by
          intro blocks_eq
          exact targetIdentifiersDistinct
            (execution.localEntry.localBlocksInjective
              execution.targetExecution.destinationLookup
              prior.sourceLocalLookup blocks_eq)
        let priorAfterAssignment :
            AllocationCapturedLocalRead program runtime directContext
              loweringState targetLocals
              (targetTemps.set fresh.identifier (.long Word64.one))
              execution.targetExecution.laterAllocation
              execution.targetExecution.finalMemory capturedId
              capturedValue :=
          prior.ofDistinctBlockAssignment blocksDistinct
            execution.assignmentAtDestination
        exact
          priorAfterAssignment.rebaseLoweringStatePreserving
            (by
              intro name binding resolution
              simpa [ToClight.FreshTemporaryCertificate.finalState] using
                resolution)
  }

/-- Every captured argument still waiting in the jump survives this step. -/
noncomputable def afterRemainingReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (execution :
      JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh)
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) arguments)
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory arguments sourceValues) :
    AllocationRemainingFVarReads program runtime directContext fresh.finalState
      targetLocals
      (targetTemps.set fresh.identifier (.long Word64.one))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory arguments sourceValues := by
  let readsAfterCall :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals
        (targetTemps.set fresh.identifier (.long Word64.one))
        execution.targetExecution.laterAllocation
        execution.targetExecution.callMemory arguments sourceValues :=
    reads.transport execution.initialRelation.callerLocals
      execution.targetExecution.allocationExtension
      execution.targetExecution.callPreservation
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type
        execution.targetExecution.callMemory
        execution.targetExecution.assignment.block
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield
      execution.targetExecution.assignment.convertedValue
        execution.targetExecution.finalMemory := by
    exact execution.assignmentAtDestination
  let readsAfterAssignment :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals
        (targetTemps.set fresh.identifier (.long Word64.one))
        execution.targetExecution.laterAllocation
        execution.targetExecution.finalMemory arguments sourceValues := by
    induction arguments generalizing sourceValues with
    | nil =>
        cases sourceValues with
        | nil => exact ()
        | cons _ _ => exact nomatch readsAfterCall
    | cons argument arguments inductionHypothesis =>
        cases sourceValues with
        | nil => exact nomatch readsAfterCall
        | cons sourceValue sourceValues =>
            cases argument with
            | erased =>
                exact
                  ((),
                    inductionHypothesis stable.arguments_tail
                      reads.2)
            | fvar capturedId =>
                have emittedNamesDistinct :
                    destination.destinationName ≠
                      readsAfterCall.1.sourceName :=
                  stable.parameter_fvar_emitted_names_ne
                    (by simp) destination.parameterEmission
                    readsAfterCall.1.argumentEmission
                have targetIdentifiersDistinct :
                    destination.generatedLocal.binding.identifier ≠
                      readsAfterCall.1.sourceBinding.identifier :=
                  ToClight.Context.SourceIdentifiersInjective.identifiers_ne
                    LP64ClightContext.sourceIdentifiersInjective
                    emittedNamesDistinct
                    (execution.localEntry.loweringIdentifiers
                      destination.generatedLocal.resolves)
                    (execution.localEntry.loweringIdentifiers
                      readsAfterCall.1.sourceBindingLookup)
                have blocksDistinct :
                    execution.targetExecution.assignment.block ≠
                      readsAfterCall.1.readBlock := by
                  intro blocks_eq
                  exact targetIdentifiersDistinct
                    (execution.localEntry.localBlocksInjective
                      execution.targetExecution.destinationLookup
                      readsAfterCall.1.sourceLocalLookup blocks_eq)
                exact
                  (readsAfterCall.1.ofDistinctBlockAssignment
                      blocksDistinct concreteAssignment,
                    inductionHypothesis stable.arguments_tail
                      reads.2)
            | type _ impossible =>
                cases impossible
  exact
    AllocationRemainingFVarReads.rebaseLoweringStatePreserving
      (by
        intro name binding resolution
        simpa [ToClight.FreshTemporaryCertificate.finalState] using
          resolution)
      readsAfterAssignment

end JumpErasedAssignmentExecution

/--
Construct one erased jump assignment from exact compiler lowering, complete
runtime resolution of `lean_box`, and the current world-indexed relation.
-/
theorem jumpErasedAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {function : Clight.Function}
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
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
    (arguments :
      Clight1.BoxCallExecution.ArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        targetLocals targetTemps initialMemory)
    (target :
      Clight1.BoxCallExecution.ResolvedTarget
        (clightModel program runtime) targetLocals targetTemps initialMemory
        LP64ClightContext.context header)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function loweringState
        targetLocals)
    {parameter : Param .impure}
    (ready :
      Direct.ofImpureType parameter.type =
        .ok .leanObjectPointer)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (zeroExpression : Surface.Expr)
    (zeroEmission :
      Direct.natLiteral directContext 0 = .ok zeroExpression) :
    Nonempty
      (JumpErasedAssignmentExecution program runtime header
        projectionIds directContext function continuation loweringState
        targetLocals targetTemps allocation sourceState initialMemory parameter
        destination fresh) := by
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    destination.allocatedBlock localEntry.functionAllocation
  have destinationType :=
    jumpErasedDestinationType ready destination
  obtain ⟨targetExecution⟩ :=
    clight1ErasedAssignmentOutcome program runtime header projectionIds
      function continuation relation arguments target fresh.identifier
      destination.generatedLocal.binding destination.generatedLocal.kind
      destinationBlock destinationLookup destination.byValue
      (by
        intro memory
        refine ⟨.long Word64.one, ?_⟩
        rw [destinationType]
        rfl)
      parameter.fvarId
  exact ⟨{
    ready := ready
    lowering :=
      Clight1.JumpErasedLowering.ofZeroEmission compatibility
        header destination.toJoinParameterLocal fresh
        zeroExpression zeroEmission
    localEntry := localEntry
    initialRelation := relation
    targetExecution := targetExecution
  }⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime
