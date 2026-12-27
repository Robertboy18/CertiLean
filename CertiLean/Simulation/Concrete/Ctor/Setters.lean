/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Ctor.Alloc
public import CertiLean.Simulation.Concrete.Ctor.Set
public import CertiLean.Simulation.Let.Ctor
public import CertiLean.Simulation.Let.CtorLowering

import all CertiLean.Simulation.Block.Locals

/-!
# Concrete setter sequences

The complete setter suffix of a reference constructor, driven by the source
argument list and the emission lists: initial resources, the head setter, and the
sequence.
-/

@[expose] public section

/-!
## Resources for world-indexed constructor setters

The semantic setter cursor records the evolving allocation world, lowering
state, temporary environment, memory, and pending constructor. The compiler
proof also needs the exact unconsumed LCNF syntax and the literal lists
returned by emission.

This module keeps those concerns separate:

* `ConstructorClight1SetterEnvironment` contains static lowering and
  complete-program call-target evidence;
* `ConstructorClight1SetterResources` aligns one semantic cursor with
  the remaining source arguments, emitted Surface-C arguments and statements,
  generated object read, and world-indexed captured reads.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.ObjectRepresentationReadiness
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.SequentialObjectInitializationRuntime

/--
Static facts reused at every recursive position of one exact setter suffix.
-/
structure ConstructorClight1SetterEnvironment
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (directContext : Direct.Context) : Type where
  compatibility :
    NatLiteralTargetCompatibility directContext
      LP64ClightContext.context
  freshIdentifiers :
    ToClight.FreshIdentifierSupply LP64ClightContext.context
  boxTarget :
    ∀ (targetTemps :
        ClightSemantics.TempEnvironment
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)))
      (memory : Memory.State),
      ResolvedClight1BoxTarget
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        targetLocals targetTemps memory LP64ClightContext.context header
  setterTarget :
    ∀ (targetTemps :
        ClightSemantics.TempEnvironment
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)))
      (memory : Memory.State),
      ResolvedClight1SetterTarget
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        targetLocals targetTemps memory LP64ClightContext.context header

/--
Source syntax, emission, and live target reads at one
semantic setter cursor.
-/
structure ConstructorClight1SetterResources
    (primitives : Runtime.Primitives)
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (directContext : Direct.Context)
    (cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult) : Type where
  installedValues : List SourceValue
  remainingSyntax : List (Arg .impure)
  remainingValues : List SourceValue
  surfaceArguments : List Surface.Expr
  setterStatements : List Surface.Statement
  objectRead :
    GeneratedLocalRead
      (clightContext := LP64ClightContext.context)
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      cursor.loweringState targetLocals cursor.targetTemps cursor.memory
  objectValue_eq :
    objectRead.targetValue = targetResult
  objectType_eq :
    objectRead.binding.type =
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  argumentsReady :
    ObjectArgumentsReady directContext remainingSyntax
  valuesAligned :
    ArgumentValuesAligned (Runtime.model primitives)
      remainingSyntax remainingValues
  fullValues_eq :
    sourceArguments = installedValues ++ remainingValues
  initialized_eq :
    cursor.initialized = installedValues.length
  argumentsEmission :
    remainingSyntax.mapM (Direct.emitArg directContext) =
      .ok surfaceArguments
  settersEmission :
    (surfaceArguments.zipIdx cursor.initialized).mapM
        (ConstructorCorrespondence.emitCtorSetEntry directContext
          (.local objectRead.name objectRead.surfaceType)) =
      .ok setterStatements
  remainingReads :
    AllocationRemainingFVarReads program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      directContext cursor.loweringState targetLocals cursor.targetTemps
      cursor.allocation cursor.memory remainingSyntax remainingValues

namespace ConstructorClight1SetterResources

section HeadField

variable
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    {cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult}

include primitives base program projectionIds targetLocals baseAllocation baseState sourceState
    sourceResult info sourceArguments targetResult directContext cursor

/-- The current remaining value is the cursor's exact constructor field. -/
theorem headField
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor)
    {sourceArgument : SourceValue}
    {remainingValues : List SourceValue}
    (remainingValues_eq :
      resources.remainingValues = sourceArgument :: remainingValues) :
    sourceArguments[cursor.initialized]? = some sourceArgument := by
  calc
    sourceArguments[cursor.initialized]? =
        sourceArguments[resources.installedValues.length]? := by
      rw [resources.initialized_eq]
    _ =
        (resources.installedValues ++
          resources.remainingValues)[resources.installedValues.length]? :=
      congrArg
        (fun values => values[resources.installedValues.length]?)
        resources.fullValues_eq
    _ = some sourceArgument := by
      rw [remainingValues_eq]
      simp

/-- The cursor index and remaining-value length account for the full value. -/
theorem initialized_add_remaining
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor) :
    cursor.initialized + resources.remainingValues.length =
      sourceArguments.length := by
  calc
    cursor.initialized + resources.remainingValues.length =
        resources.installedValues.length +
          resources.remainingValues.length := by
      rw [resources.initialized_eq]
    _ =
        (resources.installedValues ++ resources.remainingValues).length := by
      simp
    _ = sourceArguments.length :=
      (congrArg List.length resources.fullValues_eq).symm

end HeadField

end ConstructorClight1SetterResources

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Head execution for world-indexed constructor setters

The source argument list and the two emission lists determine one
literal generated setter statement. This module executes that statement and
rebuilds all compiler and runtime resources at the successor cursor.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.ObjectRepresentationReadiness
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.SequentialObjectInitializationRuntime

noncomputable section

/--
One exact generated setter step together with the aligned compiler resources
for the unconsumed tail.
-/
structure ConstructorClight1SetterHeadOutcome
    (primitives : Runtime.Primitives)
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (directContext : Direct.Context)
    (cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult)
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor)
    (remainingSyntax : List (Arg .impure)) :
    Type where
  step :
    ConstructorClight1SetterStep base program projectionIds targetLocals
      baseAllocation baseState sourceState sourceResult info sourceArguments
      targetResult directContext cursor
  tailResources :
    ConstructorClight1SetterResources primitives base program
      projectionIds targetLocals baseAllocation baseState sourceState sourceResult
      info sourceArguments targetResult directContext step.nextCursor
  tailRemainingSyntax_eq :
    tailResources.remainingSyntax = remainingSyntax
  setterStatements_eq :
    resources.setterStatements =
      step.surfaceStatement :: tailResources.setterStatements
  tailObjectSurfaceType_eq :
    tailResources.objectRead.surfaceType =
      resources.objectRead.surfaceType
  tailObjectName_eq :
    tailResources.objectRead.name = resources.objectRead.name
  tailObjectBinding_eq :
    tailResources.objectRead.binding = resources.objectRead.binding
  tailObjectTargetValue_eq :
    tailResources.objectRead.targetValue =
      resources.objectRead.targetValue
  loweringLocals_eq :
    step.nextCursor.loweringState.locals =
      cursor.loweringState.locals
  loweringVariables_eq :
    step.nextCursor.loweringState.variables =
      cursor.loweringState.variables
  preserveCapturedReads :
    ∀ {scope : Scope} {readState : Runtime.State},
      ScopedCapturedReadBoundary program
          (ConstructorRuntimeLayer.extend base program projectionIds)
          directContext scope cursor.loweringState targetLocals
          cursor.targetTemps cursor.allocation cursor.memory readState →
        ScopedCapturedReadBoundary program
          (ConstructorRuntimeLayer.extend base program projectionIds)
          directContext scope step.nextCursor.loweringState targetLocals
          step.nextCursor.targetTemps step.nextCursor.allocation
          step.nextCursor.memory readState

/--
The resources of the unconsumed tail after a generated setter `step`, for every cursor and every
step from it: the head source value joins the installed values, and `nextObjectRead` reads the
object at `step.nextCursor` with the surface type, name, binding and target value of the current
object read.
-/
def ConstructorClight1SetterResources.tail
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    {cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult}
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor)
    (step :
      ConstructorClight1SetterStep base program projectionIds targetLocals
        baseAllocation baseState sourceState sourceResult info sourceArguments
        targetResult directContext cursor)
    {currentSyntax : Arg .impure}
    {remainingSyntax : List (Arg .impure)}
    {sourceArgument : SourceValue}
    {remainingValues : List SourceValue}
    {surfaceArguments : List Surface.Expr}
    {setterStatements : List Surface.Statement}
    (nextObjectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        step.nextCursor.loweringState targetLocals step.nextCursor.targetTemps
        step.nextCursor.memory)
    (surfaceType_eq :
      nextObjectRead.surfaceType = resources.objectRead.surfaceType)
    (name_eq : nextObjectRead.name = resources.objectRead.name)
    (binding_eq : nextObjectRead.binding = resources.objectRead.binding)
    (targetValue_eq :
      nextObjectRead.targetValue = resources.objectRead.targetValue)
    (argumentsReady :
      ObjectArgumentsReady directContext (currentSyntax :: remainingSyntax))
    (valuesAligned :
      ArgumentValuesAligned (Runtime.model primitives)
        (currentSyntax :: remainingSyntax) (sourceArgument :: remainingValues))
    (fullValues_eq :
      sourceArguments =
        resources.installedValues ++ sourceArgument :: remainingValues)
    (argumentsEmission :
      remainingSyntax.mapM (Direct.emitArg directContext) =
        .ok surfaceArguments)
    (settersEmission :
      (surfaceArguments.zipIdx (cursor.initialized + 1)).mapM
          (ConstructorCorrespondence.emitCtorSetEntry directContext
            (.local resources.objectRead.name
              resources.objectRead.surfaceType)) =
        .ok setterStatements)
    (remainingReads :
      AllocationRemainingFVarReads program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext step.nextCursor.loweringState targetLocals
        step.nextCursor.targetTemps step.nextCursor.allocation
        step.nextCursor.memory remainingSyntax remainingValues) :
    ConstructorClight1SetterResources primitives base program
      projectionIds targetLocals baseAllocation baseState sourceState
      sourceResult info sourceArguments targetResult directContext
      step.nextCursor where
  installedValues := resources.installedValues ++ [sourceArgument]
  remainingSyntax := remainingSyntax
  remainingValues := remainingValues
  surfaceArguments := surfaceArguments
  setterStatements := setterStatements
  objectRead := nextObjectRead
  objectValue_eq := by
    rw [targetValue_eq]
    exact resources.objectValue_eq
  objectType_eq := by
    rw [binding_eq]
    exact resources.objectType_eq
  argumentsReady := argumentsReady.tail
  valuesAligned := valuesAligned.tail
  fullValues_eq := by
    simpa [List.append_assoc] using fullValues_eq
  initialized_eq := by
    simp [ConstructorClight1SetterStep.nextCursor, resources.initialized_eq]
  argumentsEmission := argumentsEmission
  settersEmission := by
    rw [name_eq, surfaceType_eq]
    exact settersEmission
  remainingReads := remainingReads

namespace ConstructorClight1SetterHeadOutcome

/--
Execute the exact generated setter selected by the head LCNF argument and
advance every world-indexed compiler resource to its tail.
-/
theorem execute
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    {cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult}
    (environment :
      ConstructorClight1SetterEnvironment base program projectionIds
        header targetLocals directContext)
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor)
    {currentSyntax : Arg .impure}
    {remainingSyntax : List (Arg .impure)}
    (remainingSyntax_eq :
      resources.remainingSyntax = currentSyntax :: remainingSyntax) :
    Nonempty
      (ConstructorClight1SetterHeadOutcome primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor
        resources remainingSyntax) := by
  have argumentsReady := resources.argumentsReady
  rw [remainingSyntax_eq] at argumentsReady
  cases remainingValues_eq : resources.remainingValues with
  | nil =>
      have remainingReads := resources.remainingReads
      rw [remainingSyntax_eq, remainingValues_eq] at remainingReads
      exact nomatch remainingReads
  | cons sourceArgument remainingValues =>
      have valuesAligned := resources.valuesAligned
      rw [remainingSyntax_eq, remainingValues_eq] at valuesAligned
      have remainingReads := resources.remainingReads
      rw [remainingSyntax_eq, remainingValues_eq] at remainingReads
      have fullArgumentsEmission := resources.argumentsEmission
      rw [remainingSyntax_eq] at fullArgumentsEmission
      obtain
          ⟨surfaceArgument, surfaceArguments, surfaceArguments_eq,
            argumentEmission, remainingArgumentsEmission⟩ :=
        EmitC.Readiness.mapM_cons_ok fullArgumentsEmission
      have fullSettersEmission := resources.settersEmission
      rw [surfaceArguments_eq] at fullSettersEmission
      simp only [List.zipIdx_cons] at fullSettersEmission
      obtain
          ⟨setterStatement, setterStatements, setterStatements_eq,
            setterEmission, remainingSettersEmission⟩ :=
        EmitC.Readiness.mapM_cons_ok fullSettersEmission
      obtain ⟨indexExpression, indexEmission, setterStatement_eq⟩ :=
        Simulation.emitConstructorSetter_eq_ok directContext
          (.local resources.objectRead.name resources.objectRead.surfaceType)
          surfaceArgument cursor.initialized setterStatement setterEmission
      have fullValues_eq :
          sourceArguments =
            resources.installedValues ++ sourceArgument :: remainingValues := by
        simpa [remainingValues_eq] using resources.fullValues_eq
      have field :
          sourceArguments[cursor.initialized]? = some sourceArgument :=
        resources.headField remainingValues_eq
      cases currentSyntax with
      | fvar argumentId =>
          let valueRead := remainingReads.fvarHead
          rcases argumentsReady.fvarHead with
            ⟨sourceType, typeLookup, objectType⟩
          have emittedValueType :
              valueRead.sourceSurfaceType = .leanObjectPointer :=
            Direct.Context.local_type_of_isObjectType
              valueRead.argumentEmission typeLookup objectType
          let lowering :=
            Clight1.ObjectSet.fvarLoweringCertificate_of_emission
              environment.compatibility header resources.objectRead
              valueRead.toTargetRead cursor.initialized indexExpression
              indexEmission
          have surfaceArgument_eq :
              surfaceArgument =
                .local valueRead.sourceName valueRead.sourceSurfaceType :=
            Except.ok.inj
              (argumentEmission.symm.trans lowering.argumentEmission)
          have loweringIndex_eq :
              lowering.indexExpression = indexExpression :=
            Except.ok.inj
              (lowering.indexEmission.symm.trans indexEmission)
          rcases
              ConstructorFVarSetterExecution.execute
                (primitives := primitives) cursor.pending field
                resources.objectRead resources.objectValue_eq
                resources.objectType_eq valueRead emittedValueType lowering
                (environment.setterTarget cursor.targetTemps cursor.memory) with
            ⟨execution⟩
          let step :=
            ConstructorClight1SetterStep.ofFVar execution
          let nextObjectRead :
              GeneratedLocalRead
                (clightContext := LP64ClightContext.context)
                (clightModel program
                  (ConstructorRuntimeLayer.extend base program projectionIds))
                step.nextCursor.loweringState targetLocals
                step.nextCursor.targetTemps step.nextCursor.memory := by
            dsimp [step, ConstructorClight1SetterStep.nextCursor,
              ConstructorClight1SetterStep.ofFVar]
            exact
              GeneratedLocalRead.ofNonLocalAssignment resources.objectRead rfl
                cursor.pending.freshBlock_not_local
                execution.setterExecution.assignment
          let nextReads :
              AllocationRemainingFVarReads program
                (ConstructorRuntimeLayer.extend base program projectionIds)
                directContext step.nextCursor.loweringState targetLocals
                step.nextCursor.targetTemps step.nextCursor.allocation
                step.nextCursor.memory remainingSyntax remainingValues := by
            dsimp [step, ConstructorClight1SetterStep.nextCursor,
              ConstructorClight1SetterStep.ofFVar]
            exact
              AllocationRemainingFVarReads.ofConstructorFieldAssignment (reads := remainingReads.tail)
                cursor.pending
                execution.setterExecution.assignment
          have nextObjectRead_surfaceType_eq :
              nextObjectRead.surfaceType = resources.objectRead.surfaceType :=
            rfl
          have nextObjectRead_name_eq :
              nextObjectRead.name = resources.objectRead.name :=
            rfl
          have nextObjectRead_binding_eq :
              nextObjectRead.binding = resources.objectRead.binding :=
            rfl
          have nextObjectRead_targetValue_eq :
              nextObjectRead.targetValue =
                resources.objectRead.targetValue :=
            rfl
          let tailResources :=
            resources.tail step nextObjectRead nextObjectRead_surfaceType_eq
              nextObjectRead_name_eq nextObjectRead_binding_eq
              nextObjectRead_targetValue_eq argumentsReady valuesAligned
              fullValues_eq remainingArgumentsEmission remainingSettersEmission nextReads
          exact ⟨{
            step
            tailResources
            tailRemainingSyntax_eq := rfl
            setterStatements_eq := by
              simpa [step, tailResources, ConstructorClight1SetterResources.tail,
                ConstructorClight1SetterStep.ofFVar,
                setterStatement_eq, surfaceArgument_eq, loweringIndex_eq,
                ObjectSetHeaderClight.setterName,
                CertiLean.EmitC.ObjectSet.setterSurfaceParameters]
                using
                setterStatements_eq
            tailObjectSurfaceType_eq := nextObjectRead_surfaceType_eq
            tailObjectName_eq := nextObjectRead_name_eq
            tailObjectBinding_eq := nextObjectRead_binding_eq
            tailObjectTargetValue_eq := nextObjectRead_targetValue_eq
            loweringLocals_eq := rfl
            loweringVariables_eq := rfl
            preserveCapturedReads := by
              intro scope readState reads
              dsimp [step, ConstructorClight1SetterStep.nextCursor,
                ConstructorClight1SetterStep.ofFVar]
              exact
                reads.ofConstructorFieldAssignment cursor.pending
                  execution.setterExecution.assignment
          }⟩
      | erased =>
          have sourceArgument_eq :
              sourceArgument = (Runtime.model primitives).erased :=
            ArgumentValuesAligned.erasedHead valuesAligned
          have fieldErased :
              sourceArguments[cursor.initialized]? =
                some Runtime.Value.erased := by
            simpa [Runtime.model, sourceArgument_eq] using field
          obtain ⟨zeroExpression, zeroEmission, surfaceArgument_eq⟩ :=
            Simulation.emitErasedArgument_eq_ok directContext
              surfaceArgument argumentEmission
          let fresh :=
            environment.freshIdentifiers.certificate cursor.loweringState
              (RuntimeHeaderClight.objectPointerType
                LP64ClightContext.context)
          let lowering :=
            Clight1.ObjectSet.erasedLoweringCertificate_of_emission
              environment.compatibility header resources.objectRead
              cursor.initialized zeroExpression indexExpression zeroEmission
              indexEmission fresh
          have loweringIndex_eq :
              lowering.indexExpression = indexExpression :=
            Except.ok.inj
              (lowering.indexEmission.symm.trans indexEmission)
          have loweringZero_eq :
              lowering.zeroExpression = zeroExpression :=
            Except.ok.inj
              (lowering.zeroEmission.symm.trans zeroEmission)
          rcases
              ConstructorErasedSetterExecution.execute cursor.pending
                fieldErased resources.objectRead resources.objectValue_eq
                resources.objectType_eq fresh lowering
                (environment.boxTarget cursor.targetTemps cursor.memory)
                (fun memory =>
                  environment.setterTarget
                    (cursor.targetTemps.set fresh.identifier
                      (.long Word64.one))
                    memory) with
            ⟨execution⟩
          let step :=
            ConstructorClight1SetterStep.ofErased execution
          let nextObjectRead :
              GeneratedLocalRead
                (clightContext := LP64ClightContext.context)
                (clightModel program
                  (ConstructorRuntimeLayer.extend base program projectionIds))
                step.nextCursor.loweringState targetLocals
                step.nextCursor.targetTemps step.nextCursor.memory := by
            dsimp [step, ConstructorClight1SetterStep.nextCursor,
              ConstructorClight1SetterStep.ofErased]
            exact
              GeneratedLocalRead.ofNonLocalAssignment
                execution.objectReadAfterBox
                (by
                  simp [ToClight.FreshTemporaryCertificate.finalState])
                execution.pendingAfterBox.freshBlock_not_local
                execution.setterExecution.assignment
          let nextReads :
              AllocationRemainingFVarReads program
                (ConstructorRuntimeLayer.extend base program projectionIds)
                directContext step.nextCursor.loweringState targetLocals
                step.nextCursor.targetTemps step.nextCursor.allocation
                step.nextCursor.memory remainingSyntax remainingValues := by
            dsimp [step, ConstructorClight1SetterStep.nextCursor,
              ConstructorClight1SetterStep.ofErased]
            let readsAfterBox :
                AllocationRemainingFVarReads program
                  (ConstructorRuntimeLayer.extend base program projectionIds)
                  directContext cursor.loweringState targetLocals
                  (cursor.targetTemps.set fresh.identifier
                    execution.targetExecution.boxResultValue)
                  cursor.allocation.growTarget execution.boxMemory remainingSyntax
                  remainingValues :=
              AllocationRemainingFVarReads.transport (reads := remainingReads.tail)
                cursor.pending.callerLocals
                cursor.allocation.growTarget_extends execution.boxPreservation
            let readsAfterAssignment :
                AllocationRemainingFVarReads program
                  (ConstructorRuntimeLayer.extend base program projectionIds)
                  directContext cursor.loweringState targetLocals
                  (cursor.targetTemps.set fresh.identifier
                    execution.targetExecution.boxResultValue)
                  cursor.allocation.growTarget execution.setterExecution.finalMemory
                  remainingSyntax remainingValues :=
              readsAfterBox.ofConstructorFieldAssignment
                execution.pendingAfterBox
                execution.setterExecution.assignment
            exact
              readsAfterAssignment.rebaseLoweringStatePreserving
                (by
                  intro name binding lookup
                  simpa [ToClight.FreshTemporaryCertificate.finalState] using
                    lookup)
          have nextObjectRead_surfaceType_eq :
              nextObjectRead.surfaceType = resources.objectRead.surfaceType := by
            calc
              nextObjectRead.surfaceType =
                  execution.objectReadAfterBox.surfaceType := rfl
              _ = resources.objectRead.surfaceType :=
                execution.objectReadAfterBox_surfaceType_eq
          have nextObjectRead_name_eq :
              nextObjectRead.name = resources.objectRead.name := by
            calc
              nextObjectRead.name = execution.objectReadAfterBox.name := rfl
              _ = resources.objectRead.name :=
                execution.objectReadAfterBox_name_eq
          have nextObjectRead_binding_eq :
              nextObjectRead.binding = resources.objectRead.binding := by
            calc
              nextObjectRead.binding =
                  execution.objectReadAfterBox.binding := rfl
              _ = resources.objectRead.binding :=
                execution.objectReadAfterBox_binding_eq
          have nextObjectRead_targetValue_eq :
              nextObjectRead.targetValue =
                resources.objectRead.targetValue := by
            calc
              nextObjectRead.targetValue =
                  execution.objectReadAfterBox.targetValue := rfl
              _ = resources.objectRead.targetValue :=
                execution.objectReadAfterBox_targetValue_eq
          let tailResources :=
            resources.tail step nextObjectRead nextObjectRead_surfaceType_eq
              nextObjectRead_name_eq nextObjectRead_binding_eq
              nextObjectRead_targetValue_eq argumentsReady valuesAligned
              fullValues_eq remainingArgumentsEmission remainingSettersEmission nextReads
          exact ⟨{
            step
            tailResources
            tailRemainingSyntax_eq := rfl
            setterStatements_eq := by
              simpa [step, tailResources, ConstructorClight1SetterResources.tail,
                ConstructorClight1SetterStep.ofErased,
                setterStatement_eq, surfaceArgument_eq, loweringIndex_eq,
                loweringZero_eq, ObjectSetHeaderClight.setterName,
                CertiLean.EmitC.ObjectSet.setterSurfaceParameters]
                using
                setterStatements_eq
            tailObjectSurfaceType_eq := nextObjectRead_surfaceType_eq
            tailObjectName_eq := nextObjectRead_name_eq
            tailObjectBinding_eq := nextObjectRead_binding_eq
            tailObjectTargetValue_eq := nextObjectRead_targetValue_eq
            loweringLocals_eq := by
              simp [step, ConstructorClight1SetterStep.nextCursor,
                ConstructorClight1SetterStep.ofErased,
                ToClight.FreshTemporaryCertificate.finalState]
            loweringVariables_eq := by
              simp [step, ConstructorClight1SetterStep.nextCursor,
                ConstructorClight1SetterStep.ofErased,
                ToClight.FreshTemporaryCertificate.finalState]
            preserveCapturedReads := by
              intro scope readState reads
              dsimp [step, ConstructorClight1SetterStep.nextCursor,
                ConstructorClight1SetterStep.ofErased]
              let readsAfterBox :
                  ScopedCapturedReadBoundary program
                    (ConstructorRuntimeLayer.extend base program projectionIds)
                    directContext scope cursor.loweringState targetLocals
                    (cursor.targetTemps.set fresh.identifier
                      execution.targetExecution.boxResultValue)
                    cursor.allocation.growTarget execution.boxMemory readState :=
                reads.transport cursor.pending.callerLocals
                  cursor.allocation.growTarget_extends execution.boxPreservation
              let readsAfterAssignment :
                  ScopedCapturedReadBoundary program
                    (ConstructorRuntimeLayer.extend base program projectionIds)
                    directContext scope cursor.loweringState targetLocals
                    (cursor.targetTemps.set fresh.identifier
                      execution.targetExecution.boxResultValue)
                    cursor.allocation.growTarget
                    execution.setterExecution.finalMemory readState :=
                readsAfterBox.ofConstructorFieldAssignment
                  execution.pendingAfterBox
                  execution.setterExecution.assignment
              exact
                readsAfterAssignment.rebaseLoweringStatePreserving
                  (by
                    intro name binding lookup
                    simpa [ToClight.FreshTemporaryCertificate.finalState] using
                      lookup)
          }⟩
      | type type impossible =>
          nomatch impossible

end ConstructorClight1SetterHeadOutcome

end

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Initial resources for exact world-indexed constructor setters

The generated reference-constructor prefix first executes `lean_alloc_ctor`
and assigns its result to the destination local. The recursive setter proof
starts immediately afterward. This module constructs that exact index-zero
cursor and aligns it with:

* the original LCNF argument syntax and evaluated source values;
* the literal Surface-C argument and setter lists returned by
  emission;
* the generated destination-local read after assignment; and
* every captured argument read transported through allocation and the
  destination assignment.

The assignment transport uses lexical freshness and the local-name
and local-block injectivity certificates. It therefore does not assume that
assigning the destination preserves the destination block itself.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.ObjectRepresentationReadiness
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.SequentialObjectInitializationRuntime
open CertiLean.EmitC.Simulation

noncomputable section

/--
The exact setter cursor and resources immediately after the
generated constructor allocation and destination assignment.
-/
structure ConstructorClight1SetterInitialResources
    (primitives : Runtime.Primitives)
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (scope : Scope)
    (directContext : Direct.Context)
    (destinationSurfaceType : Surface.CType)
    (destinationName : String)
    (destinationBinding : ToClight.LocalBinding)
    (initialLoweringState : ToClight.State)
    (initialTargetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (initialMemory : Memory.State)
    (setterStatements : List Surface.Statement) : Type where
  cursor :
    ConstructorClight1SetterCursor base program projectionIds
      targetLocals baseAllocation baseState sourceState sourceResult info
      sourceArguments targetResult
  resources :
    ConstructorClight1SetterResources primitives base program
      projectionIds targetLocals baseAllocation baseState sourceState sourceResult
      info sourceArguments targetResult directContext cursor
  priorCapturedReads :
    ScopedCapturedReadBoundary program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      directContext scope cursor.loweringState targetLocals
      cursor.targetTemps cursor.allocation cursor.memory baseState
  resourcesObjectSurfaceType_eq :
    resources.objectRead.surfaceType = destinationSurfaceType
  resourcesObjectName_eq :
    resources.objectRead.name = destinationName
  resourcesObjectBinding_eq :
    resources.objectRead.binding = destinationBinding
  cursor_eq :
    cursor.allocation = baseAllocation.extend
  cursorInitialized_eq :
    cursor.initialized = 0
  cursorLoweringState_eq :
    cursor.loweringState = initialLoweringState
  cursorTargetTemps_eq :
    cursor.targetTemps = initialTargetTemps
  cursorMemory_eq :
    cursor.memory = initialMemory
  resourcesSetterStatements_eq :
    resources.setterStatements = setterStatements

namespace ConstructorClight1SetterInitialResources

/--
Construct the initial exact setter resources from the concrete allocation and
binding execution plus the real emission and source evaluation.
-/
theorem ofBinding
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    {header :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {scope : Scope}
    {declaration : LetDecl .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {sourceArguments : List SourceValue}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals baseAllocation baseState initialMemory)
    (capturedReads :
      ScopedCapturedReadBoundary program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext scope loweringState targetLocals targetTemps baseAllocation
        initialMemory baseState)
    (binderFresh :
      scope.Fresh declaration.fvarId)
    (argumentsInScope :
      Every (ArgReady scope) arguments.toList)
    (variableNamesAccounted :
      VariableNamesAccounted scope)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (argumentsReady :
      ObjectArgumentsReady directContext arguments.toList)
    (argumentsEvaluated :
      EvalArgs (Runtime.model primitives) baseState arguments.toList
        sourceArguments)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
    (lowering :
      ReferenceConstructorAllocationLowering header destination
        info arguments fresh)
    (binding :
      ConstructorLocalBindingExecution base program projectionIds header
        targetLocals targetTemps baseAllocation baseState initialMemory info
        sourceArguments loweringState destination.destinationSurfaceType
        (Direct.binderName declaration.binderName)
        destination.generatedLocal fresh declaration.fvarId) :
    Nonempty
      (ConstructorClight1SetterInitialResources primitives base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        scope directContext destination.destinationSurfaceType
        (Direct.binderName declaration.binderName)
        destination.generatedLocal.binding fresh.finalState
        (targetTemps.set fresh.identifier binding.assignment.resultValue)
        binding.finalMemory lowering.setterStatements) := by
  let resultTemps :=
    targetTemps.set fresh.identifier binding.assignment.resultValue
  let readsAfterCall :
      ScopedCapturedReadBoundary program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext scope loweringState targetLocals resultTemps
        baseAllocation.extend binding.assignment.callMemory baseState :=
    capturedReads.transport state.callerLocals baseAllocation.extend_extends
      binding.callPreservation
  let readsAfterAssignment :
      ScopedCapturedReadBoundary program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext scope loweringState targetLocals resultTemps
        baseAllocation.extend binding.finalMemory baseState :=
    readsAfterCall.ofDistinctBlockAssignment
      (assignment := binding.assignment.assignResult)
      (by
        intro argumentId argumentValue inScope sourceRead
        let read := readsAfterCall.capture inScope sourceRead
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
          (localBlocksInjective binding.assignment.localLookup
            read.sourceLocalLookup blocks_eq))
  let finalCapturedReads :
      ScopedCapturedReadBoundary program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext scope fresh.finalState targetLocals resultTemps
        baseAllocation.extend binding.finalMemory baseState :=
    readsAfterAssignment.rebaseLoweringStatePreserving
      (by
        intro name localBinding resolution
        simpa [ToClight.FreshTemporaryCertificate.finalState] using
          resolution)
  let remainingReads :
      AllocationRemainingFVarReads program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext fresh.finalState targetLocals resultTemps
        baseAllocation.extend binding.finalMemory arguments.toList
        sourceArguments :=
    finalCapturedReads.argReads argumentsEvaluated argumentsInScope
  let cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero) := {
    allocation := baseAllocation.extend
    initialized := 0
    loweringState := fresh.finalState
    targetTemps := resultTemps
    memory := binding.finalMemory
    pending := binding.pending
  }
  let resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        directContext cursor := {
    installedValues := []
    remainingSyntax := arguments.toList
    remainingValues := sourceArguments
    surfaceArguments := lowering.surfaceArguments
    setterStatements := lowering.setterStatements
    objectRead := binding.read
    objectValue_eq := binding.readValue_eq
    objectType_eq := by
      change
        binding.read.generatedLocal.binding.type =
          RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context
      rw [binding.readBinding_eq, destinationType]
    argumentsReady := argumentsReady
    valuesAligned := ArgumentValuesAligned.ofEvalArgs argumentsEvaluated
    fullValues_eq := rfl
    initialized_eq := rfl
    argumentsEmission := by
      simpa only [Direct.emitArgs] using lowering.argumentsEmission
    settersEmission := by
      rw [binding.readName_eq, binding.readSurfaceType_eq]
      rw [← SemanticBridge.ctorSetStatements_eq_mapM]
      exact lowering.setterEmission
    remainingReads := remainingReads
  }
  exact ⟨{
    cursor
    resources
    priorCapturedReads := finalCapturedReads
    resourcesObjectSurfaceType_eq := binding.readSurfaceType_eq
    resourcesObjectName_eq := binding.readName_eq
    resourcesObjectBinding_eq := binding.readBinding_eq
    cursor_eq := rfl
    cursorInitialized_eq := rfl
    cursorLoweringState_eq := rfl
    cursorTargetTemps_eq := rfl
    cursorMemory_eq := rfl
    resourcesSetterStatements_eq := rfl
  }⟩

end ConstructorClight1SetterInitialResources

end

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Clight1 constructor-setter sequences

This module composes exact captured and erased cursor steps into the generated
Surface-C statement prefix and its Clight1 execution. The outcome is
independent of the suffix that follows the setters.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge

/--
Suffix-independent exact execution of every setter remaining at one cursor.
-/
structure ConstructorClight1SetterSequenceOutcome
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (directContext : Direct.Context)
    (cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult) : Type where
  finalCursor :
    ConstructorClight1SetterCursor base program projectionIds
      targetLocals baseAllocation baseState sourceState sourceResult info
      sourceArguments targetResult
  finished :
    finalCursor.initialized = sourceArguments.length
  allocationExtension :
    cursor.allocation.Extends finalCursor.allocation
  sourceFrontier_eq :
    finalCursor.allocation.sourceNext = cursor.allocation.sourceNext
  surfaceStatements : List Surface.Statement
  statementCount :
    cursor.initialized + surfaceStatements.length = sourceArguments.length
  statementPrefix :
    ∀ (function : Clight.Function)
        (continuation :
          ClightSemantics.Continuation
            (clightModel program
              (ConstructorRuntimeLayer.extend base program projectionIds)))
        (clightSuffix : List Clight.Statement),
      (∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) →
      Nonempty
        (StatementPrefixExecution
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds))
          LP64ClightContext.context
          cursor.loweringState finalCursor.loweringState
          (Clight1FunctionEntry program
            (ConstructorRuntimeLayer.extend base program projectionIds))
          function continuation
          targetLocals cursor.targetTemps cursor.memory
          targetLocals finalCursor.targetTemps finalCursor.memory
          surfaceStatements clightSuffix)
  stateRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals finalCursor.allocation sourceState finalCursor.memory
  valueRelation :
    finalCursor.allocation.ValueRelation sourceResult targetResult
  /-- Readback of the initialized part of the fresh constructor's scalar area. -/
  initializedReads :
    ScalarReads (.initial info.ssize) sourceArguments (List.replicate info.usize 0)
      (List.replicate info.ssize 0) cursor.memory baseAllocation.targetNext →
    ScalarReads (.initial info.ssize) sourceArguments (List.replicate info.usize 0)
      (List.replicate info.ssize 0) finalCursor.memory baseAllocation.targetNext
  /-- The setters keep the scalar heap relation of the fixed source heap. -/
  scalarHeap :
    EmbeddedConstructorScalarHeapRelation cursor.allocation.embedding
        sourceState.heap cursor.memory →
      EmbeddedConstructorScalarHeapRelation finalCursor.allocation.embedding
        sourceState.heap finalCursor.memory
  /-- The setters store only into the object block `baseAllocation.targetNext`: every other block
  valid at `cursor` keeps its contents and permissions. -/
  preservation :
    cursor.memory.PreservesReservedBlocks
      (fun block => cursor.memory.validBlock block ∧ block ≠ baseAllocation.targetNext)
      finalCursor.memory

namespace ConstructorClight1SetterSequenceOutcome

end ConstructorClight1SetterSequenceOutcome

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Emitter-driven constructor-setter sequences

This module removes the abstract per-step availability premise from the
Clight1 constructor-setter sequence. Recursion follows the literal remaining
LCNF syntax, and each recursive step is supplied by the
emission and world-indexed resources.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge

noncomputable section

/--
The suffix-independent semantic outcome whose Surface-C statements are the
literal list returned by emission.
-/
structure ConstructorClight1SetterEmittedSequenceOutcome
    (primitives : Runtime.Primitives)
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (directContext : Direct.Context)
    (cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult)
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor) :
    Type where
  outcome :
    ConstructorClight1SetterSequenceOutcome base program projectionIds
      targetLocals baseAllocation baseState sourceState sourceResult info
      sourceArguments targetResult directContext cursor
  surfaceStatements_eq :
    outcome.surfaceStatements = resources.setterStatements
  clightStatements : List Clight.Statement
  lowering :
    (ToClight.lowerStatements LP64ClightContext.context
      outcome.surfaceStatements).run cursor.loweringState =
        .ok (clightStatements, outcome.finalCursor.loweringState)
  finalObjectRead :
    GeneratedLocalRead
      (clightContext := LP64ClightContext.context)
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      outcome.finalCursor.loweringState targetLocals
      outcome.finalCursor.targetTemps outcome.finalCursor.memory
  finalObjectSurfaceType_eq :
    finalObjectRead.surfaceType = resources.objectRead.surfaceType
  finalObjectName_eq :
    finalObjectRead.name = resources.objectRead.name
  finalObjectBinding_eq :
    finalObjectRead.binding = resources.objectRead.binding
  finalObjectTargetValue_eq :
    finalObjectRead.targetValue = resources.objectRead.targetValue
  loweringLocals_eq :
    outcome.finalCursor.loweringState.locals =
      cursor.loweringState.locals
  loweringVariables_eq :
    outcome.finalCursor.loweringState.variables =
      cursor.loweringState.variables
  preserveCapturedReads :
    ∀ {scope : Scope} {readState : Runtime.State},
      ScopedCapturedReadBoundary program
          (ConstructorRuntimeLayer.extend base program projectionIds)
          directContext scope cursor.loweringState targetLocals
          cursor.targetTemps cursor.allocation cursor.memory readState →
        ScopedCapturedReadBoundary program
          (ConstructorRuntimeLayer.extend base program projectionIds)
          directContext scope outcome.finalCursor.loweringState targetLocals
          outcome.finalCursor.targetTemps outcome.finalCursor.allocation
          outcome.finalCursor.memory readState

namespace ConstructorClight1SetterEmittedSequenceOutcome

private theorem executeFrom
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    (environment :
      ConstructorClight1SetterEnvironment base program projectionIds
        header targetLocals directContext)
    (remainingSyntax : List (Arg .impure))
    (cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult)
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor)
    (remainingSyntax_eq :
      resources.remainingSyntax = remainingSyntax) :
    Nonempty
      (ConstructorClight1SetterEmittedSequenceOutcome primitives base
        program projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor
        resources) := by
  cases remainingSyntax with
  | nil =>
      have remainingValues_eq : resources.remainingValues = [] := by
        cases remainingValues_eq : resources.remainingValues with
        | nil =>
            rfl
        | cons sourceArgument remainingValues =>
            have remainingReads := resources.remainingReads
            rw [remainingSyntax_eq, remainingValues_eq] at remainingReads
            exact nomatch remainingReads
      have surfaceArguments_eq : resources.surfaceArguments = [] := by
        have emission := resources.argumentsEmission
        rw [remainingSyntax_eq] at emission
        simpa using Except.ok.inj emission
      have setterStatements_eq : resources.setterStatements = [] := by
        have emission := resources.settersEmission
        rw [surfaceArguments_eq] at emission
        simpa using Except.ok.inj emission
      have initialized_eq :
          cursor.initialized = sourceArguments.length := by
        simpa [remainingValues_eq] using
          resources.initialized_add_remaining
      rcases cursor.pending.stateRelation_and_valueRelation initialized_eq with
        ⟨stateRelation, valueRelation⟩
      let outcome :
          ConstructorClight1SetterSequenceOutcome base program
            projectionIds targetLocals baseAllocation baseState sourceState
            sourceResult info sourceArguments targetResult directContext
            cursor := {
        finalCursor := cursor
        finished := initialized_eq
        allocationExtension := BlockAllocation.Extends.refl cursor.allocation
        sourceFrontier_eq := rfl
        surfaceStatements := []
        statementCount := by
          simpa using initialized_eq
        statementPrefix := by
          intro function continuation clightSuffix _suffixNonempty
          exact
            ⟨StatementPrefixExecution.nil LP64ClightContext.context
              cursor.loweringState
              (Clight1FunctionEntry program
                (ConstructorRuntimeLayer.extend base program projectionIds))
              function continuation targetLocals cursor.targetTemps
              cursor.memory clightSuffix⟩
        stateRelation
        valueRelation
        initializedReads := id
        scalarHeap := id
        preservation := Memory.State.PreservesReservedBlocks.refl _ cursor.memory
      }
      exact ⟨{
        outcome
        surfaceStatements_eq := by
          simpa [outcome] using setterStatements_eq.symm
        clightStatements := []
        lowering := by
          rw [ToClight.lowerStatements]
          change
            Except.ok ([], cursor.loweringState) =
              Except.ok ([], cursor.loweringState)
          rfl
        finalObjectRead := by
          simpa [outcome] using resources.objectRead
        finalObjectSurfaceType_eq := rfl
        finalObjectName_eq := rfl
        finalObjectBinding_eq := rfl
        finalObjectTargetValue_eq := rfl
        loweringLocals_eq := rfl
        loweringVariables_eq := rfl
        preserveCapturedReads := by
          intro scope readState reads
          simpa [outcome] using reads
      }⟩
  | cons currentSyntax remainingSyntax =>
      rcases
          ConstructorClight1SetterHeadOutcome.execute environment
            resources remainingSyntax_eq with
        ⟨head⟩
      rcases
          executeFrom environment remainingSyntax head.step.nextCursor
            head.tailResources head.tailRemainingSyntax_eq with
        ⟨tail⟩
      let outcome :
          ConstructorClight1SetterSequenceOutcome base program
            projectionIds targetLocals baseAllocation baseState sourceState
            sourceResult info sourceArguments targetResult directContext
            cursor := {
        finalCursor := tail.outcome.finalCursor
        finished := tail.outcome.finished
        allocationExtension :=
          BlockAllocation.Extends.trans head.step.allocationExtension
            tail.outcome.allocationExtension
        sourceFrontier_eq :=
          tail.outcome.sourceFrontier_eq.trans head.step.sourceFrontier_eq
        surfaceStatements :=
          head.step.surfaceStatement :: tail.outcome.surfaceStatements
        statementCount := by
          change
            cursor.initialized +
                (head.step.surfaceStatement ::
                  tail.outcome.surfaceStatements).length =
              sourceArguments.length
          simp only [List.length_cons]
          have tailCount := tail.outcome.statementCount
          dsimp [ConstructorClight1SetterStep.nextCursor] at tailCount
          omega
        statementPrefix := by
          intro function continuation clightSuffix suffixNonempty
          rcases
              tail.outcome.statementPrefix function continuation clightSuffix
                suffixNonempty with
            ⟨tailPrefix⟩
          exact
            ⟨StatementPrefixExecution.cons tailPrefix head.step.lowering
              (head.step.execution function
                (.sequence
                  (Clight.Statement.sourceSeq
                    (tailPrefix.clightStatements ++ clightSuffix))
                  continuation))
              head.step.clightStatement_ne_skip
              (suffixNonempty tailPrefix.clightStatements)⟩
        stateRelation := tail.outcome.stateRelation
        valueRelation := tail.outcome.valueRelation
        initializedReads := fun r => tail.outcome.initializedReads (head.step.initializedReads r)
        scalarHeap := fun scalarHeap =>
          tail.outcome.scalarHeap (head.step.scalarHeap scalarHeap)
        preservation :=
          head.step.preservation.trans
            (tail.outcome.preservation.mono fun _ member =>
              ⟨head.step.preservation.validBlock member.1, member.2⟩)
      }
      exact ⟨{
        outcome
        surfaceStatements_eq := by
          change
            head.step.surfaceStatement ::
                tail.outcome.surfaceStatements =
              resources.setterStatements
          rw [tail.surfaceStatements_eq]
          exact head.setterStatements_eq.symm
        clightStatements :=
          head.step.clightStatement :: tail.clightStatements
        lowering := by
          exact
            ToClight.lowerStatements_cons LP64ClightContext.context
              head.step.surfaceStatement tail.outcome.surfaceStatements
              cursor.loweringState head.step.finalLoweringState
              tail.outcome.finalCursor.loweringState
              head.step.clightStatement tail.clightStatements
              head.step.lowering
              (by
                simpa [ConstructorClight1SetterStep.nextCursor] using
                  tail.lowering)
        finalObjectRead := by
          simpa [outcome] using tail.finalObjectRead
        finalObjectSurfaceType_eq :=
          tail.finalObjectSurfaceType_eq.trans
            head.tailObjectSurfaceType_eq
        finalObjectName_eq :=
          tail.finalObjectName_eq.trans head.tailObjectName_eq
        finalObjectBinding_eq :=
          tail.finalObjectBinding_eq.trans head.tailObjectBinding_eq
        finalObjectTargetValue_eq :=
          tail.finalObjectTargetValue_eq.trans
            head.tailObjectTargetValue_eq
        loweringLocals_eq :=
          tail.loweringLocals_eq.trans head.loweringLocals_eq
        loweringVariables_eq :=
          tail.loweringVariables_eq.trans head.loweringVariables_eq
        preserveCapturedReads := by
          intro scope readState reads
          simpa [outcome] using
            tail.preserveCapturedReads
              (head.preserveCapturedReads reads)
      }⟩
termination_by remainingSyntax.length
decreasing_by simp_all

/--
Execute the entire literal emitted setter suffix from one exact
world-indexed resource cursor.
-/
theorem execute
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    (environment :
      ConstructorClight1SetterEnvironment base program projectionIds
        header targetLocals directContext)
    {cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult}
    (resources :
      ConstructorClight1SetterResources primitives base program
        projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor) :
    Nonempty
      (ConstructorClight1SetterEmittedSequenceOutcome primitives base
        program projectionIds targetLocals baseAllocation baseState sourceState
        sourceResult info sourceArguments targetResult directContext cursor
        resources) :=
  executeFrom environment resources.remainingSyntax cursor resources rfl

end ConstructorClight1SetterEmittedSequenceOutcome

end

end CertiLean.CompCert.V318.Concrete.Runtime
