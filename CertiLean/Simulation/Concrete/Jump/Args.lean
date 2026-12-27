/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.InitMem.Preserved
public import CertiLean.Simulation.Concrete.Call.Frame
public import CertiLean.Simulation.Concrete.Jump.Erased

import all CertiLean.Simulation.Block.Locals

/-!
# Concrete jump arguments

World-indexed jump arguments: captured assignments, the source arguments across the
assignments, and the argument lists.
-/

@[expose] public section

/-!
## World-indexed captured jump assignments

A captured jump argument is read from its generated caller local
and assigned to the exact generated local of the corresponding join
parameter. Representation readiness makes the source and destination Clight
types equal. Source typing then proves the related concrete value canonical
for that type, so the generated cast is identity.

This module packages the exact cast, concrete scalar store, updated
world-indexed state relation, post-store parameter readback, and preservation
of the surrounding lexical read boundary.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

section JumpCapturedBindingTypesEq

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    (types :
      Readiness.JumpCapturedTypeReadiness directContext parameter argumentId)
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)

include program runtime directContext function loweringState targetLocals targetTemps allocation
    memory parameter argumentId sourceValue types read

/--
The generated caller and join-parameter bindings of one captured jump
argument have literally equal Clight types.
-/
theorem jumpCapturedBindingTypes_eq
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) :
    read.sourceBinding.type =
      destination.generatedLocal.binding.type := by
  have surfaceTypes_eq :
      read.sourceSurfaceType =
        destination.destinationSurfaceType :=
    types.emittedTypes_eq read.argumentEmission
      destination.parameterEmission
  exact
    Except.ok.inj
      (read.sourceTypeTranslation.symm.trans
        ((congrArg (ToClight.ofType LP64ClightContext.context)
          surfaceTypes_eq).trans
            destination.generatedLocal.typeTranslation))

/--
The exact generated caller expression has the destination parameter's Clight
type. In particular, the emitted assignment performs a same-type cast.
-/
theorem jumpCapturedExpressionType_eq
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) :
    (ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)).typeOf =
      destination.generatedLocal.binding.type := by
  cases types with
  | intro sourceType surfaceType sourceTypeLookup sourceTypeEmission
      parameterTypeEmission =>
      have actualSourceTypeEmission :
          Direct.ofImpureType sourceType =
            .ok read.sourceSurfaceType :=
        Direct.Context.local_type read.argumentEmission sourceTypeLookup
      have generatedDecay :=
        generatedLocal_decay_of_impureType
          read.toTargetRead.generatedLocalBindingCertificate actualSourceTypeEmission
      have decay :
          ToClight.decayArray
              (ToClight.localExpr read.sourceBinding) =
            ToClight.localExpr read.sourceBinding := by
        simpa only [
          CapturedLocalReadWith.toTargetRead,
          RuntimeRefinement.CapturedLocalTargetRead.generatedLocalBindingCertificate,
          SemanticBridge.GeneratedLocalBindingCertificate.ofResolution]
          using generatedDecay
      rw [decay]
      simpa [ToClight.localExpr, read.sourceKind, Clight.Expr.typeOf] using
        jumpCapturedBindingTypes_eq
          (.intro sourceType surfaceType sourceTypeLookup sourceTypeEmission
            parameterTypeEmission)
          read destination

end JumpCapturedBindingTypesEq

/--
The typing of the current source state makes the captured concrete value
canonical for the exact generated join-parameter type.
-/
theorem jumpCapturedCanonical
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (types :
      Readiness.JumpCapturedTypeReadiness directContext parameter argumentId)
    (sourceRead :
      sourceState.read argumentId = some sourceValue)
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) :
    Scalar.CanonicalFor destination.generatedLocal.binding.type
      read.targetValue := by
  cases types with
  | intro sourceType surfaceType sourceTypeLookup sourceTypeEmission
      parameterTypeEmission =>
      have typed :
          GeneratedValueType sourceValue sourceType :=
        sourceTyped.generatedAt sourceRead sourceTypeLookup
      have actualSourceTypeEmission :
          Direct.ofImpureType sourceType =
            .ok read.sourceSurfaceType :=
        Direct.Context.local_type read.argumentEmission sourceTypeLookup
      have canonical :
          Scalar.CanonicalFor read.sourceBinding.type read.targetValue :=
        typed.canonicalFor actualSourceTypeEmission
          read.sourceTypeTranslation
          read.valueRelated.representation
      rw [jumpCapturedBindingTypes_eq
        (.intro sourceType surfaceType sourceTypeLookup sourceTypeEmission
          parameterTypeEmission)
        read destination] at canonical
      exact canonical

/-- Concrete execution data for one captured jump-parameter store. -/
structure JumpCapturedAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState : Runtime.State)
    (initialMemory : Memory.State)
    (parameter : Param .impure)
    (argumentId : FVarId)
    (sourceValue : Runtime.Value)
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) : Type where
  types :
    Readiness.JumpCapturedTypeReadiness directContext parameter argumentId
  sourceRead :
    sourceState.read argumentId = some sourceValue
  localEntry :
    JumpLocalEntry (clightModel program runtime)
      LP64ClightContext.context directContext function loweringState
      targetLocals
  destinationBlock : Block
  destinationLookup :
    targetLocals destination.generatedLocal.binding.identifier =
      some
        (destinationBlock, destination.generatedLocal.binding.type)
  cast :
    (clightModel program runtime).cast read.targetValue
        (ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)).typeOf
        destination.generatedLocal.binding.type initialMemory =
      some read.targetValue
  finalMemory : Memory.State
  assignment :
    (clightModel program runtime).assign
      destination.generatedLocal.binding.type initialMemory
      destinationBlock (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield read.targetValue finalMemory
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation
      (sourceState.write parameter.fvarId sourceValue) finalMemory

namespace JumpCapturedAssignmentExecution

/-- The exact Surface-C assignment emitted for one captured jump argument. -/
def surfaceStatement
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    (_execution :
      JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination) :
    Surface.Statement :=
  .assign
    (.local destination.destinationName destination.destinationSurfaceType)
    (.local read.sourceName read.sourceSurfaceType)

/-- Evaluate the exact generated destination l-value before the store. -/
theorem evaluateLeft
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    (execution :
      JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination) :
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

/-- Prepend this exact assignment to an already certified statement tail. -/
noncomputable def prepend
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState finalLoweringState : ToClight.State}
    {targetLocals finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory finalMemory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    (execution :
      JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination)
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {surfaceStatements : List Surface.Statement}
    {clightSuffix : List Clight.Statement}
    (tail :
      SemanticBridge.StatementPrefixExecution
        (clightModel program runtime) LP64ClightContext.context
        loweringState finalLoweringState functionEntry function continuation
        targetLocals targetTemps execution.finalMemory
        finalLocals finalTemps finalMemory surfaceStatements clightSuffix)
    (tailNonempty :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    SemanticBridge.StatementPrefixExecution
      (clightModel program runtime) LP64ClightContext.context
      loweringState finalLoweringState functionEntry function continuation
      targetLocals targetTemps initialMemory finalLocals finalTemps finalMemory
      (execution.surfaceStatement :: surfaceStatements) clightSuffix := by
  have assignmentCast :
      (clightModel program runtime).cast read.targetValue
          (ToClight.decayArray
            (ToClight.localExpr read.sourceBinding)).typeOf
          (ToClight.localExpr
            destination.generatedLocal.binding).typeOf
          initialMemory =
        some read.targetValue := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.cast
  have assignmentAtExpressionType :
      (clightModel program runtime).assign
          (ToClight.localExpr
            destination.generatedLocal.binding).typeOf
          initialMemory execution.destinationBlock
          (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield read.targetValue
          execution.finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.assignment
  exact
    SemanticBridge.StatementPrefixExecution.prependAssignment tail
      (SemanticBridge.lower_local_lvalue LP64ClightContext.context
        loweringState destination.generatedLocal.binding
        destination.destinationName destination.destinationSurfaceType
        destination.generatedLocal.resolves destination.generatedLocal.kind)
      read.toTargetRead.lowerExpression execution.evaluateLeft read.evaluation
      assignmentCast assignmentAtExpressionType tailNonempty

/-- The stored captured value is canonical for the generated destination. -/
theorem convertedCasted
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    (execution :
      JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination) :
    ClightSemantics.CastedValue (clightModel program runtime)
      destination.generatedLocal.binding.type read.targetValue :=
  (byValueAssignment program runtime).castedAfterCast execution.cast

/-- Read the newly bound source parameter through its exact generated local. -/
noncomputable def capturedRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    (execution :
      JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals targetTemps allocation execution.finalMemory parameter.fvarId
      sourceValue := by
  have byValue := destination.byValue
  have assignedDereference :=
    (byValueAssignment program runtime).byValueReadback
      byValue execution.convertedCasted execution.assignment
  have decay :=
    generatedLocal_decay_of_impureType destination.generatedLocal
      (parameterExpression_type destination.parameterEmission)
  exact {
    sourceName := destination.destinationName
    sourceSurfaceType := destination.destinationSurfaceType
    sourceBinding := destination.generatedLocal.binding
    readBlock := execution.destinationBlock
    targetValue := read.targetValue
    argumentEmission := destination.parameterLocalEmission
    sourceBindingLookup := destination.generatedLocal.resolves
    sourceTypeTranslation := destination.generatedLocal.typeTranslation
    sourceKind := destination.generatedLocal.kind
    sourceLocalLookup := execution.destinationLookup
    valueRelated := read.valueRelated
    targetObjectCasted := by
      intro _
      exact execution.convertedCasted
    evaluation := by
      rw [decay]
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        ClightSemantics.EvalExpr.lvalue
          (ClightSemantics.EvalLValue.local execution.destinationLookup)
          assignedDereference
  }

/--
The store preserves every prior lexical read and adds the newly bound join
parameter to the readable scope.
-/
noncomputable def afterCapturedReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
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
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    (execution :
      JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation initialMemory
        sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addParam parameter) loweringState targetLocals targetTemps allocation
      execution.finalMemory
      (sourceState.write parameter.fvarId sourceValue) where
  capture := by
    intro capturedId capturedValue inScope capturedSourceRead
    change
      capturedId = parameter.fvarId ∨ scope.variables capturedId
      at inScope
    by_cases identifier_eq : capturedId = parameter.fvarId
    · subst capturedId
      have capturedValue_eq : capturedValue = sourceValue := by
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
          parameter.fvarId capturedId sourceValue name_ne]
          at capturedSourceRead
        exact capturedSourceRead
      let prior := reads.capture previouslyInScope priorRead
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
          execution.destinationBlock ≠ prior.readBlock := by
        intro blocks_eq
        exact targetIdentifiersDistinct
          (execution.localEntry.localBlocksInjective
            execution.destinationLookup prior.sourceLocalLookup blocks_eq)
      have concreteAssignment :
          Memory.assign program.composites
            destination.generatedLocal.binding.type initialMemory
            execution.destinationBlock
            (clightModel program runtime).zeroOffset
            (clightModel program runtime).fullBitfield read.targetValue
            execution.finalMemory := by
        simpa [clightModel] using execution.assignment
      exact prior.ofDistinctBlockAssignment blocksDistinct concreteAssignment

/-- Every captured argument still waiting in the jump survives this store. -/
noncomputable def afterRemainingReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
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
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}
    (execution :
      JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination)
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) arguments)
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory arguments sourceValues) :
    AllocationRemainingFVarReads program runtime directContext loweringState
      targetLocals targetTemps allocation execution.finalMemory
      arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil => exact ()
      | cons _ _ => exact nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil => exact nomatch reads
      | cons sourceValue sourceValues =>
          cases argument with
          | erased =>
              exact
                ((),
                  inductionHypothesis stable.arguments_tail reads.2)
          | fvar capturedId =>
              have emittedNamesDistinct :
                  destination.destinationName ≠ reads.1.sourceName :=
                stable.parameter_fvar_emitted_names_ne
                  (by simp) destination.parameterEmission
                  reads.1.argumentEmission
              have targetIdentifiersDistinct :
                  destination.generatedLocal.binding.identifier ≠
                    reads.1.sourceBinding.identifier :=
                ToClight.Context.SourceIdentifiersInjective.identifiers_ne
                  LP64ClightContext.sourceIdentifiersInjective
                  emittedNamesDistinct
                  (execution.localEntry.loweringIdentifiers
                    destination.generatedLocal.resolves)
                  (execution.localEntry.loweringIdentifiers
                    reads.1.sourceBindingLookup)
              have blocksDistinct :
                  execution.destinationBlock ≠ reads.1.readBlock := by
                intro blocks_eq
                exact targetIdentifiersDistinct
                  (execution.localEntry.localBlocksInjective
                    execution.destinationLookup reads.1.sourceLocalLookup
                    blocks_eq)
              have concreteAssignment :
                  Memory.assign program.composites
                    destination.generatedLocal.binding.type initialMemory
                    execution.destinationBlock
                    (clightModel program runtime).zeroOffset
                    (clightModel program runtime).fullBitfield
                    read.targetValue execution.finalMemory := by
                simpa [clightModel] using execution.assignment
              exact
                (reads.1.ofDistinctBlockAssignment blocksDistinct
                    concreteAssignment,
                  inductionHypothesis stable.arguments_tail reads.2)
          | type _ impossible =>
              cases impossible

end JumpCapturedAssignmentExecution

/--
Construct one exact captured jump assignment from compiler placement, source
typing, the concrete local frame, and the current world relation.
-/
theorem jumpCapturedAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState initialMemory)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function loweringState
        targetLocals)
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    (types :
      Readiness.JumpCapturedTypeReadiness directContext parameter argumentId)
    (sourceRead :
      sourceState.read argumentId = some sourceValue)
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId sourceValue)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) :
    Nonempty
      (JumpCapturedAssignmentExecution program runtime
        projectionIds directContext function loweringState targetLocals
        targetTemps allocation sourceState initialMemory parameter argumentId
        sourceValue read destination) := by
  rcases destination.allocatedBlock localEntry.functionAllocation with
    ⟨destinationBlock, destinationLookup⟩
  have canonical :
      Scalar.CanonicalFor destination.generatedLocal.binding.type
        read.targetValue :=
    jumpCapturedCanonical sourceTyped types sourceRead read
      destination
  have expressionType :
      (ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)).typeOf =
        destination.generatedLocal.binding.type :=
    jumpCapturedExpressionType_eq types read destination
  have cast :
      (clightModel program runtime).cast read.targetValue
          (ToClight.decayArray
            (ToClight.localExpr read.sourceBinding)).typeOf
          destination.generatedLocal.binding.type initialMemory =
        some read.targetValue := by
    rw [expressionType]
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  obtain ⟨finalMemory, assignment⟩ :=
    relation.callerLocals.toStoresAvailable.scalar
      (value := read.targetValue) destination.byValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type initialMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield read.targetValue
        finalMemory := by
    simpa [clightModel] using assignment
  exact ⟨{
    types := types
    sourceRead := sourceRead
    localEntry := localEntry
    destinationBlock := destinationBlock
    destinationLookup := destinationLookup
    cast := cast
    finalMemory := finalMemory
    assignment := assignment
    finalRelation :=
      relation.writeAssignLocal destinationLookup parameter.fvarId sourceValue
        concreteAssignment
  }⟩

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Source arguments across jump assignments

LCNF evaluates every jump argument in the caller state before generated C
writes the destination parameters from left to right. This module proves that
the still-unconsumed source argument evaluations remain valid after one
parameter write.

The proof uses the same exact emitted-name separation certificate and resolver
emissions that protect the corresponding generated-local reads.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC

/--
Writing one consumed jump parameter preserves evaluation of every remaining
argument. The world-indexed reads provide the exact resolver emission for each
captured argument, while jump-name readiness separates it from the parameter
destination.
-/
theorem evalArgs_afterJumpParameterWrite
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    {writtenValue : Runtime.Value}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) arguments)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter)
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals targetTemps allocation memory arguments sourceValues)
    (evaluation :
      EvalArgs (Runtime.model primitives) sourceState arguments sourceValues) :
    EvalArgs (Runtime.model primitives)
      (sourceState.write parameter.fvarId writtenValue)
      arguments sourceValues := by
  let motive :=
    fun (arguments : List (Arg .impure))
        (sourceValues : List Runtime.Value)
        (_ :
          EvalArgs (Runtime.model primitives) sourceState
            arguments sourceValues) =>
      NameReadiness.JumpCNamesStable directContext
          (parameter :: parameters) arguments →
        AllocationRemainingFVarReads program runtime directContext loweringState
            targetLocals targetTemps allocation memory arguments sourceValues →
          EvalArgs (Runtime.model primitives)
            (sourceState.write parameter.fvarId writtenValue)
            arguments sourceValues
  let nilCase :
      motive [] []
        (EvalArgs.nil
          (rt := Runtime.model primitives)
          (state := sourceState)) := by
    intro _ _
    exact .nil
  let consCase :
      ∀ {argument : Arg .impure}
        {sourceValue : Runtime.Value}
        {arguments : List (Arg .impure)}
        {sourceValues : List Runtime.Value}
        (head :
          EvalArg (Runtime.model primitives) sourceState argument
            sourceValue)
        (tail :
          EvalArgs (Runtime.model primitives) sourceState arguments
            sourceValues),
        motive arguments sourceValues tail →
          motive (argument :: arguments) (sourceValue :: sourceValues)
            (.cons head tail) := by
    intro argument sourceValue arguments sourceValues head tail induction
      stable reads
    let nextHead :
        EvalArg (Runtime.model primitives)
          (sourceState.write parameter.fvarId writtenValue)
          argument sourceValue :=
      @EvalArg.rec (Runtime.model primitives) sourceState
        (fun argument sourceValue _ =>
          NameReadiness.JumpCNamesStable directContext
              (parameter :: parameters) (argument :: arguments) →
            CapturedArgumentRead program runtime directContext
                loweringState targetLocals targetTemps allocation memory
                sourceValue argument →
              EvalArg (Runtime.model primitives)
                (sourceState.write parameter.fvarId writtenValue)
                argument sourceValue)
        (by
          intro _ _
          exact .erased)
        (by
        intro argumentId value sourceRead stable read
        have emittedNamesDistinct :
            destination.destinationName ≠ read.sourceName :=
          stable.parameter_fvar_emitted_names_ne
            (by simp) destination.parameterEmission
            read.argumentEmission
        have identifier_ne :
            argumentId ≠ parameter.fvarId := by
          intro identifier_eq
          subst argumentId
          have emittedExpressionsEqual :
              (.local destination.destinationName
                  destination.destinationSurfaceType : Surface.Expr) =
                .local read.sourceName read.sourceSurfaceType :=
            Except.ok.inj
              (destination.parameterLocalEmission.symm.trans
                read.argumentEmission)
          injection emittedExpressionsEqual with namesEqual
          exact emittedNamesDistinct namesEqual
        have names_ne :
            argumentId.name ≠ parameter.fvarId.name := by
          intro names_eq
          apply identifier_ne
          cases argumentId
          cases parameter.fvarId
          simp_all
        exact .fvar (by
          change
            (sourceState.write parameter.fvarId writtenValue).read
                argumentId =
              some value
          change sourceState.read argumentId = some value at sourceRead
          rw [Runtime.State.read_write_of_name_ne sourceState
            parameter.fvarId argumentId writtenValue names_ne]
          exact sourceRead))
        argument sourceValue head stable reads.1
    exact .cons nextHead (induction stable.arguments_tail reads.2)
  exact
    (@EvalArgs.rec (Runtime.model primitives) sourceState motive nilCase
      consCase arguments sourceValues evaluation)
      stable reads

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed jump argument lists

This module composes the exact generated assignment for every ordinary LCNF
jump argument. Captured heads store an existing generated-local value. Erased
heads execute `lean_box(0)`, extend the concrete allocation world, and store
the resulting object pointer.

The recursive certificate carries the Surface-C assignment
list, its checked Clight lowering and concrete execution, source `bindParams`,
the evolving world-indexed state relation, and the lexical read boundary for
the child join scope.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
The one operational resource not determined solely by the current generated
function relation: exact execution of an erased jump head. Complete-program
runtime/header laws instantiate this interface.
-/
structure JumpArgumentLaws
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function) : Type where
  erased :
    ∀
      {continuation :
        ClightSemantics.Continuation (clightModel program runtime)}
      {loweringState : ToClight.State}
      {targetLocals :
        ClightSemantics.LocalEnvironment (clightModel program runtime)}
      {targetTemps :
        ClightSemantics.TempEnvironment (clightModel program runtime)}
      {allocation : BlockAllocation}
      {sourceState : Runtime.State}
      {memory : Memory.State}
      {parameter : Param .impure},
      GeneratedFunctionStateRelation projectionIds program.composites
          targetLocals allocation sourceState memory →
        JumpLocalEntry (clightModel program runtime)
            LP64ClightContext.context directContext function loweringState
            targetLocals →
          Direct.ofImpureType parameter.type =
              .ok .leanObjectPointer →
            (destination :
              AllocationJumpDestination directContext function
                loweringState parameter) →
              Nonempty
                (Sigma fun fresh :
                    ToClight.FreshTemporaryCertificate
                      LP64ClightContext.context loweringState
                      (RuntimeHeaderClight.objectPointerType
                        LP64ClightContext.context) =>
                  JumpErasedAssignmentExecution program
                    runtime header projectionIds directContext function
                    continuation loweringState targetLocals targetTemps
                    allocation sourceState memory parameter destination fresh)

/-- Final exact target and refinement state after all jump assignments. -/
structure AllocationJumpArgumentsResult
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    {scope : Scope}
    (function : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (clightSuffix : List Clight.Statement)
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure))
    (sourceValues : List Runtime.Value)
    (sourceState finalSourceState : Runtime.State)
    (initialLoweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialAllocation : BlockAllocation)
    (initialMemory : Memory.State) : Type where
  finalLoweringState : ToClight.State
  finalTemps :
    ClightSemantics.TempEnvironment (clightModel program runtime)
  finalAllocation : BlockAllocation
  finalMemory : Memory.State
  surfaceValues : List Surface.Expr
  argumentsEmission :
    arguments.mapM (Direct.emitArg directContext) =
      .ok surfaceValues
  allocationExtension : initialAllocation.Extends finalAllocation
  sourceFrontier_eq :
    finalAllocation.sourceNext = initialAllocation.sourceNext
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals finalAllocation finalSourceState finalMemory
  finalTyped :
    SourceStateTyped directContext finalSourceState
  finalReads :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addParams parameters) finalLoweringState targetLocals finalTemps
      finalAllocation finalMemory finalSourceState
  finalLocalEntry :
    JumpLocalEntry (clightModel program runtime)
      LP64ClightContext.context directContext function finalLoweringState
      targetLocals
  finalLocals_eq :
    finalLoweringState.locals = initialLoweringState.locals
  framePreservation :
    Concrete.Global.ProgramLocalFrameBaseline program runtime targetLocals
        initialMemory →
      Concrete.Global.ProgramLocalFrameBaseline program runtime targetLocals
        finalMemory
  /-- The assignments write only blocks of `targetLocals`, so they keep every set of valid
  blocks disjoint from the local blocks. -/
  reservedPreservation :
    ∀ {reserved : Block → Prop} {earlier : Memory.State},
      (∀ block, reserved block → earlier.validBlock block) →
      (∀ {identifier block type},
        targetLocals identifier = some (block, type) → ¬ reserved block) →
      earlier.PreservesReservedBlocks reserved initialMemory →
      earlier.PreservesReservedBlocks reserved finalMemory
  prefixExecution :
    SemanticBridge.StatementPrefixExecution
      (clightModel program runtime) LP64ClightContext.context
      initialLoweringState finalLoweringState
      (Clight1FunctionEntry program runtime) function continuation
      targetLocals initialTemps initialMemory
      targetLocals finalTemps finalMemory
      (refinedJumpAssignments parameters surfaceValues) clightSuffix
  emission :
    (parameters.zip surfaceValues).mapM
        (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) =
      .ok (refinedJumpAssignments parameters surfaceValues)

/-- Each destination is separate from the reads still to come when it is
written. Earlier arguments have already been read and may name this destination. -/
def OrderedReads (ctx : Direct.Context) :
    List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, _ :: args =>
    NameReadiness.JumpCNamesStable ctx [p] args ∧ OrderedReads ctx ps args
  | _, _ => True

/-- Pairwise separation implies separation in assignment order. -/
theorem OrderedReads.ofStable {ctx : Direct.Context} :
    ∀ {ps args}, NameReadiness.JumpCNamesStable ctx ps args → OrderedReads ctx ps args
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, h => ⟨⟨h.arguments_tail.1, trivial⟩, ofStable h.tail⟩

/-- The assignment simulation needs only separation from future reads. -/
theorem allocationJumpArgumentsOrdered
    (primitives : Runtime.Primitives)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {scope : Scope}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightSuffix : List Clight.Statement}
    (laws :
      JumpArgumentLaws program runtime header projectionIds
        directContext function)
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
      OrderedReads directContext parameters arguments)
    (typesReady :
      Readiness.JumpArgumentTypesReady
        directContext parameters arguments)
    (binding :
      bindParams (Runtime.model primitives) parameters sourceValues
          sourceState =
        some finalSourceState)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals initialAllocation sourceState initialMemory)
    (argumentReads :
      AllocationRemainingFVarReads program runtime directContext
        initialLoweringState targetLocals initialTemps initialAllocation
        initialMemory arguments sourceValues)
    (entryReads :
      ScopedCapturedReadBoundary program runtime directContext scope
        initialLoweringState targetLocals initialTemps initialAllocation
        initialMemory sourceState)
    (destinations :
      AllocationJumpDestinationBoundary directContext function
        initialLoweringState parameters)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function
        initialLoweringState targetLocals)
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    Nonempty
      (AllocationJumpArgumentsResult (scope := scope) program runtime projectionIds
        directContext function continuation clightSuffix parameters arguments
        sourceValues sourceState finalSourceState initialLoweringState
        targetLocals initialTemps initialAllocation initialMemory) := by
  let motive :=
    fun (arguments : List (Arg .impure))
      (sourceValues : List Runtime.Value)
      (_ :
        EvalArgs (Runtime.model primitives) sourceState arguments
          sourceValues) =>
      ∀ {scope : Scope}
        {parameters : List (Param .impure)}
        {sourceState finalSourceState : Runtime.State}
        {initialLoweringState : ToClight.State}
        {initialTemps :
          ClightSemantics.TempEnvironment (clightModel program runtime)}
        {initialAllocation : BlockAllocation}
        {initialMemory : Memory.State},
        EvalArgs (Runtime.model primitives) sourceState arguments
            sourceValues →
          OrderedReads directContext parameters arguments →
            Readiness.JumpArgumentTypesReady directContext parameters
                arguments →
              bindParams (Runtime.model primitives) parameters sourceValues
                  sourceState =
                some finalSourceState →
                (relation :
                  GeneratedFunctionStateRelation projectionIds
                    program.composites targetLocals initialAllocation sourceState
                    initialMemory) →
                  SourceStateTyped directContext sourceState →
                  (argumentReads :
                    AllocationRemainingFVarReads program runtime directContext
                      initialLoweringState targetLocals initialTemps
                      initialAllocation initialMemory arguments sourceValues) →
                    (entryReads :
                      ScopedCapturedReadBoundary program runtime
                        directContext scope initialLoweringState targetLocals
                        initialTemps initialAllocation initialMemory sourceState) →
                      AllocationJumpDestinationBoundary directContext
                          function initialLoweringState parameters →
                        JumpLocalEntry
                            (clightModel program runtime)
                            LP64ClightContext.context directContext function
                            initialLoweringState targetLocals →
                          Nonempty
                            (AllocationJumpArgumentsResult (scope := scope) program
                              runtime projectionIds directContext function
                              continuation clightSuffix parameters arguments
                              sourceValues sourceState finalSourceState
                              initialLoweringState targetLocals initialTemps
                              initialAllocation initialMemory)
  let nilCase :
      motive [] []
        (EvalArgs.nil
          (rt := Runtime.model primitives)
          (state := sourceState)) := by
    intro scope parameters sourceState finalSourceState initialLoweringState
      initialTemps initialAllocation initialMemory _ stable typesReady binding
      relation sourceTyped argumentReads entryReads destinations localEntry
    cases parameters with
    | nil =>
        simp only [bindParams] at binding
        have finalSourceState_eq :
            finalSourceState = sourceState :=
          (Option.some.inj binding).symm
        subst finalSourceState
        exact ⟨{
          finalLoweringState := initialLoweringState
          finalTemps := initialTemps
          finalAllocation := initialAllocation
          finalMemory := initialMemory
          surfaceValues := []
          argumentsEmission := rfl
          allocationExtension := BlockAllocation.Extends.refl initialAllocation
          sourceFrontier_eq := rfl
          finalRelation := relation
          finalTyped := sourceTyped
          finalReads := by
            simpa [Scope.addParams] using entryReads
          finalLocalEntry := localEntry
          finalLocals_eq := rfl
          framePreservation := fun frame => frame
          reservedPreservation := fun _ _ frame => frame
          prefixExecution :=
            SemanticBridge.StatementPrefixExecution.nil
              LP64ClightContext.context initialLoweringState
              (Clight1FunctionEntry program runtime) function continuation
              targetLocals initialTemps initialMemory clightSuffix
          emission := rfl
        }⟩
    | cons parameter parameters =>
        simp [bindParams] at binding
  let consCase :
      ∀ {argument : Arg .impure}
        {sourceValue : Runtime.Value}
        {arguments : List (Arg .impure)}
        {sourceValues : List Runtime.Value}
        (head :
          EvalArg (Runtime.model primitives) sourceState argument
            sourceValue)
        (tail :
          EvalArgs (Runtime.model primitives) sourceState arguments
            sourceValues),
        motive arguments sourceValues tail →
          motive (argument :: arguments) (sourceValue :: sourceValues)
            (.cons head tail) := by
    intro argument sourceValue arguments sourceValues head tail induction
    refine
      @EvalArg.rec (Runtime.model primitives) sourceState
        (fun argument sourceValue head =>
          motive (argument :: arguments) (sourceValue :: sourceValues)
            (.cons head tail))
        ?_ ?_ argument sourceValue head
    · intro scope parameters sourceState finalSourceState
        initialLoweringState initialTemps initialAllocation initialMemory
        currentEvaluation stable typesReady binding relation sourceTyped
        argumentReads entryReads destinations localEntry
      cases parameters with
      | nil =>
          simp [bindParams] at binding
      | cons parameter parameters =>
          simp only [bindParams] at binding
          rcases destinations.head with ⟨destination⟩
          have tailEvaluation :
              EvalArgs (Runtime.model primitives) sourceState arguments
                sourceValues :=
            EvalArgs.tail currentEvaluation
          rcases laws.erased (continuation := continuation) relation localEntry
              typesReady.erasedHeadEmission destination with
            ⟨⟨fresh, execution⟩⟩
          let nextEvaluation :
              EvalArgs (Runtime.model primitives)
                (sourceState.write parameter.fvarId Runtime.Value.erased)
                arguments sourceValues :=
            evalArgs_afterJumpParameterWrite stable.1
              destination argumentReads.tail tailEvaluation
          let nextReads :
              AllocationRemainingFVarReads program runtime directContext
                fresh.finalState targetLocals
                (initialTemps.set fresh.identifier (.long Word64.one))
                execution.targetExecution.laterAllocation
                execution.targetExecution.finalMemory arguments sourceValues :=
            execution.afterRemainingReads stable.1
              argumentReads.tail
          let nextEntryReads :
              ScopedCapturedReadBoundary program runtime directContext
                (scope.addParam parameter) fresh.finalState targetLocals
                (initialTemps.set fresh.identifier (.long Word64.one))
                execution.targetExecution.laterAllocation
                execution.targetExecution.finalMemory
                (sourceState.write parameter.fvarId Runtime.Value.erased) :=
            execution.afterCapturedReads entryReads
          have locals_eq :
              fresh.finalState.locals = initialLoweringState.locals :=
            Clight1.JumpErasedLowering.locals_eq
              execution.lowering
          have nextTyped :
              SourceStateTyped directContext
                (sourceState.write parameter.fvarId Runtime.Value.erased) :=
            sourceTyped.writeEmitted destination.parameterLocalEmission
              (Direct.parameterExpression_type destination.parameterEmission)
              (.tagged 0 parameter.type typesReady.erasedHeadEmission)
          rcases induction nextEvaluation stable.2
              typesReady.erasedTail binding
              execution.targetExecution.finalRelation nextTyped nextReads
              nextEntryReads
              (destinations.tail.rebaseLoweringState locals_eq)
              (localEntry.rebaseLoweringState locals_eq) with
            ⟨tailResult⟩
          let combinedExecution :=
            execution.prepend tailResult.prefixExecution
              (suffixNonempty
                tailResult.prefixExecution.clightStatements)
          exact ⟨{
            finalLoweringState := tailResult.finalLoweringState
            finalTemps := tailResult.finalTemps
            finalAllocation := tailResult.finalAllocation
            finalMemory := tailResult.finalMemory
            surfaceValues :=
              Direct.boxCall execution.lowering.zeroExpression ::
                tailResult.surfaceValues
            argumentsEmission :=
              Readiness.mapM_cons_of_ok execution.lowering.argumentEmission
                tailResult.argumentsEmission
            allocationExtension :=
              BlockAllocation.Extends.trans
                execution.targetExecution.allocationExtension
                tailResult.allocationExtension
            sourceFrontier_eq :=
              tailResult.sourceFrontier_eq.trans
                execution.targetExecution.sourceFrontier
            finalRelation := tailResult.finalRelation
            finalTyped := tailResult.finalTyped
            finalReads := by
              simpa [Scope.addParams] using tailResult.finalReads
            finalLocalEntry := tailResult.finalLocalEntry
            finalLocals_eq :=
              tailResult.finalLocals_eq.trans locals_eq
            framePreservation := fun frame =>
              tailResult.framePreservation <|
                (frame.preserve
                    execution.targetExecution.callPreservation).assignLocal
                  execution.targetExecution.destinationLookup
                  execution.assignmentAtDestination
            reservedPreservation := fun valid unreserved frame =>
              tailResult.reservedPreservation valid unreserved <|
                (frame.trans
                    (execution.targetExecution.callPreservation.preservesReservedBlocks
                      fun block member => frame.validBlock (valid block member))).assignLocation
                  (unreserved execution.targetExecution.destinationLookup)
                  execution.assignmentAtDestination
            prefixExecution := by
              simpa [combinedExecution, refinedJumpAssignments,
                JumpErasedAssignmentExecution.surfaceStatement,
                Clight1.jumpErasedSurfaceStatement,
                destination.parameterEmission] using combinedExecution
            emission :=
              Readiness.mapM_cons_of_ok (by simp only [destination.parameterEmission] <;> rfl)
                tailResult.emission
          }⟩
    · intro argumentId value _sourceRead
      intro scope parameters sourceState finalSourceState
        initialLoweringState initialTemps initialAllocation initialMemory
        currentEvaluation stable typesReady binding relation sourceTyped
        argumentReads entryReads destinations localEntry
      cases parameters with
      | nil =>
          simp [bindParams] at binding
      | cons parameter parameters =>
          simp only [bindParams] at binding
          rcases destinations.head with ⟨destination⟩
          have currentHead :
              EvalArg (Runtime.model primitives) sourceState
                (.fvar argumentId) value :=
            EvalArgs.head currentEvaluation
          have tailEvaluation :
              EvalArgs (Runtime.model primitives) sourceState arguments
                sourceValues :=
            EvalArgs.tail currentEvaluation
          have currentSourceRead :
              sourceState.read argumentId = some value :=
            EvalArg.fvar_read currentHead
          rcases jumpCapturedAssignmentExecution
              program runtime projectionIds sourceTyped relation localEntry
              typesReady.fvarHead currentSourceRead argumentReads.fvarHead
              destination with
            ⟨execution⟩
          let nextEvaluation :
              EvalArgs (Runtime.model primitives)
                (sourceState.write parameter.fvarId value)
                arguments sourceValues :=
            evalArgs_afterJumpParameterWrite stable.1
              destination argumentReads.tail tailEvaluation
          let nextReads :
              AllocationRemainingFVarReads program runtime directContext
                initialLoweringState targetLocals initialTemps initialAllocation
                execution.finalMemory arguments sourceValues :=
            execution.afterRemainingReads stable.1
              argumentReads.tail
          let nextEntryReads :
              ScopedCapturedReadBoundary program runtime directContext
                (scope.addParam parameter) initialLoweringState targetLocals
                initialTemps initialAllocation execution.finalMemory
                (sourceState.write parameter.fvarId value) :=
            execution.afterCapturedReads entryReads
          have nextTyped :
              SourceStateTyped directContext
                (sourceState.write parameter.fvarId value) := by
            cases typesReady.fvarHead with
            | intro sourceType surfaceType sourceTypeLookup
                sourceTypeEmission parameterTypeEmission =>
                intro localId localValue read
                exact
                  (sourceTyped.writeEmitted destination.parameterLocalEmission
                    (sourceTypeEmission.trans
                      (parameterTypeEmission.symm.trans
                        (Direct.parameterExpression_type
                          destination.parameterEmission)))
                    (sourceTyped.generatedAt currentSourceRead
                      sourceTypeLookup)) read
          rcases induction nextEvaluation stable.2 typesReady.fvarTail
              binding execution.finalRelation nextTyped nextReads
              nextEntryReads destinations.tail localEntry with
            ⟨tailResult⟩
          let combinedExecution :=
            execution.prepend tailResult.prefixExecution
              (suffixNonempty
                tailResult.prefixExecution.clightStatements)
          exact ⟨{
            finalLoweringState := tailResult.finalLoweringState
            finalTemps := tailResult.finalTemps
            finalAllocation := tailResult.finalAllocation
            finalMemory := tailResult.finalMemory
            surfaceValues :=
              .local argumentReads.fvarHead.sourceName
                  argumentReads.fvarHead.sourceSurfaceType ::
                tailResult.surfaceValues
            argumentsEmission :=
              Readiness.mapM_cons_of_ok argumentReads.fvarHead.argumentEmission
                tailResult.argumentsEmission
            allocationExtension := tailResult.allocationExtension
            sourceFrontier_eq := tailResult.sourceFrontier_eq
            finalRelation := tailResult.finalRelation
            finalTyped := tailResult.finalTyped
            finalReads := by
              simpa [Scope.addParams] using tailResult.finalReads
            finalLocalEntry := tailResult.finalLocalEntry
            finalLocals_eq := tailResult.finalLocals_eq
            framePreservation := fun frame =>
              tailResult.framePreservation <|
                frame.assignLocal execution.destinationLookup
                  (by
                    simpa [clightModel] using execution.assignment)
            reservedPreservation := fun valid unreserved frame =>
              tailResult.reservedPreservation valid unreserved <|
                frame.assignLocation (unreserved execution.destinationLookup)
                  (by simpa [clightModel, Memory.assign] using execution.assignment)
            prefixExecution := by
              simpa [combinedExecution, refinedJumpAssignments,
                JumpCapturedAssignmentExecution.surfaceStatement,
                destination.parameterEmission] using combinedExecution
            emission :=
              Readiness.mapM_cons_of_ok (by simp only [destination.parameterEmission] <;> rfl)
                tailResult.emission
          }⟩
  exact
    (@EvalArgs.rec (Runtime.model primitives) sourceState motive nilCase
      consCase arguments sourceValues argumentsEvaluated)
      argumentsEvaluated stable typesReady binding relation sourceTyped
      argumentReads entryReads destinations localEntry

/--
Execute every ordinary jump assignment while threading the exact
source state and its typing, lowering state, concrete memory, allocation
world, and child lexical-read boundary. Each parameter write keeps the source
state typed: the bound value has the argument's generated type, which emits
to the same C type as the parameter.
-/
theorem allocationJumpArguments
    (primitives : Runtime.Primitives)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {scope : Scope}
    {function : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightSuffix : List Clight.Statement}
    (laws :
      JumpArgumentLaws program runtime header projectionIds
        directContext function)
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
      Readiness.JumpArgumentTypesReady
        directContext parameters arguments)
    (binding :
      bindParams (Runtime.model primitives) parameters sourceValues
          sourceState =
        some finalSourceState)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals initialAllocation sourceState initialMemory)
    (argumentReads :
      AllocationRemainingFVarReads program runtime directContext
        initialLoweringState targetLocals initialTemps initialAllocation
        initialMemory arguments sourceValues)
    (entryReads :
      ScopedCapturedReadBoundary program runtime directContext scope
        initialLoweringState targetLocals initialTemps initialAllocation
        initialMemory sourceState)
    (destinations :
      AllocationJumpDestinationBoundary directContext function
        initialLoweringState parameters)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function
        initialLoweringState targetLocals)
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    Nonempty
      (AllocationJumpArgumentsResult (scope := scope) program runtime projectionIds
        directContext function continuation clightSuffix parameters arguments
        sourceValues sourceState finalSourceState initialLoweringState
        targetLocals initialTemps initialAllocation initialMemory) :=
  allocationJumpArgumentsOrdered primitives program runtime header projectionIds laws sourceTyped
    argumentsEvaluated (.ofStable stable) typesReady binding relation argumentReads entryReads
    destinations localEntry suffixNonempty

end CertiLean.CompCert.V318.Concrete.Runtime
