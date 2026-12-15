/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Ctor.Setters
import CertiLean.Simulation.Concrete.Entry
import CertiLean.Simulation.Program

/-!
# The concrete reference-constructor edge

The world-indexed prefix of a reference constructor, the recursive relation and
lexical entry after it, the complete edge, and its complete-program form.
-/

/-!
## World-indexed reference-constructor prefixes

A reference-constructor let emits one allocation assignment followed
by the indexed `lean_ctor_set` suffix. This module joins:

* the literal allocation statement returned by `Direct.emitLet`;
* its exact Clight1 allocation-call and destination-assignment execution; and
* the exact recursive setter execution driven by the original LCNF arguments.

The resulting certificate starts before the allocation statement and ends
after every generated setter, with the completed source state, target memory,
allocation world, state relation, and constructor-value relation.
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
open CertiLean.EmitC.Simulation

noncomputable section

/--
Emission and execution of the complete generated reference-constructor
prefix: allocation assignment followed by every emitted setter.
-/
structure ConstructorClight1ReferenceConstructorPrefixOutcome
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
    (initialLoweringState : ToClight.State)
    (initialTargetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (initialMemory : Memory.State)
    (declaration : LetDecl .impure)
    (destination :
      LetLocal directContext LP64ClightContext.context
        initialLoweringState declaration) : Type where
  finalCursor :
    ConstructorClight1SetterCursor base program projectionIds
      targetLocals baseAllocation baseState sourceState sourceResult info
      sourceArguments targetResult
  finished :
    finalCursor.initialized = sourceArguments.length
  allocationExtension :
    baseAllocation.Extends finalCursor.allocation
  sourceFrontier_eq :
    finalCursor.allocation.sourceNext = baseAllocation.extend.sourceNext
  surfaceStatements : List Surface.Statement
  emission :
    Direct.emitLet directContext declaration = .ok surfaceStatements
  statementCount :
    surfaceStatements.length = sourceArguments.length + 1
  clightStatements : List Clight.Statement
  lowering :
    (ToClight.lowerStatements LP64ClightContext.context
      surfaceStatements).run initialLoweringState =
        .ok (clightStatements, finalCursor.loweringState)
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
          initialLoweringState finalCursor.loweringState
          (Clight1FunctionEntry program
            (ConstructorRuntimeLayer.extend base program projectionIds))
          function continuation
          targetLocals initialTargetTemps initialMemory
          targetLocals finalCursor.targetTemps finalCursor.memory
          surfaceStatements clightSuffix)
  stateRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals finalCursor.allocation sourceState finalCursor.memory
  valueRelation :
    finalCursor.allocation.ValueRelation sourceResult targetResult
  finalObjectRead :
    GeneratedLocalRead
      (clightContext := LP64ClightContext.context)
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      finalCursor.loweringState targetLocals finalCursor.targetTemps
      finalCursor.memory
  finalObjectSurfaceType_eq :
    finalObjectRead.surfaceType = destination.destinationSurfaceType
  finalObjectName_eq :
    finalObjectRead.name = Direct.binderName declaration.binderName
  finalObjectBinding_eq :
    finalObjectRead.binding = destination.generatedLocal.binding
  finalObjectType_eq :
    finalObjectRead.binding.type =
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  finalObjectTargetValue_eq :
    finalObjectRead.targetValue = targetResult
  loweringLocals_eq :
    finalCursor.loweringState.locals =
      initialLoweringState.locals
  loweringVariables_eq :
    finalCursor.loweringState.variables =
      initialLoweringState.variables
  priorCapturedReads :
    ScopedCapturedReadBoundary program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      directContext scope finalCursor.loweringState targetLocals
      finalCursor.targetTemps finalCursor.allocation finalCursor.memory baseState
  /-- For a constructor with no `size_t` field and fewer than eight scalar
  bytes, the prefix takes the scalar heap relation before allocation to that
  of the final source heap. -/
  scalarHeap :
    info.usize = 0 → info.ssize < 8 →
      EmbeddedConstructorScalarHeapRelation baseAllocation.embedding baseState.heap
          initialMemory →
        EmbeddedConstructorScalarHeapRelation finalCursor.allocation.embedding
          sourceState.heap finalCursor.memory
  /-- The prefix stores only into blocks of `targetLocals` and into the object block
  `baseAllocation.targetNext`: every block of `reserved`, when each is valid in `initialMemory`, is not
  the object block and is not a block of `targetLocals`, keeps its contents and permissions. -/
  preservation :
    ∀ {reserved : Block → Prop},
      (∀ block, reserved block →
        initialMemory.validBlock block ∧ block ≠ baseAllocation.targetNext) →
      (∀ {identifier block type},
        targetLocals identifier = some (block, type) → ¬ reserved block) →
      initialMemory.PreservesReservedBlocks reserved finalCursor.memory

namespace ConstructorClight1ReferenceConstructorPrefixOutcome

/--
The completed constructor prefix preserves every older lexical read and adds
the freshly bound constructor result to the child scope.
-/
noncomputable def afterCapturedReads
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState : Runtime.State}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {scope : Scope}
    {directContext : Direct.Context}
    {initialLoweringState : ToClight.State}
    {initialTargetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {initialMemory : Memory.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        initialLoweringState declaration}
    (outcome :
      ConstructorClight1ReferenceConstructorPrefixOutcome base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        scope directContext initialLoweringState initialTargetTemps
        initialMemory declaration destination)
    (binderFresh : scope.Fresh declaration.fvarId)
    (variableNamesAccounted :
      VariableNamesAccounted scope) :
    ScopedCapturedReadBoundary program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      directContext (scope.addVariable declaration.fvarId)
      outcome.finalCursor.loweringState targetLocals
      outcome.finalCursor.targetTemps outcome.finalCursor.allocation
      outcome.finalCursor.memory
      ((baseState.allocateConstructor info sourceArguments).1.write
        declaration.fvarId
        (baseState.allocateConstructor info sourceArguments).2) := by
  let capturedRead :
      AllocationCapturedLocalRead program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext outcome.finalCursor.loweringState targetLocals
        outcome.finalCursor.targetTemps outcome.finalCursor.allocation
        outcome.finalCursor.memory declaration.fvarId
        (baseState.allocateConstructor info sourceArguments).2 := {
    sourceName := outcome.finalObjectRead.name
    sourceSurfaceType := outcome.finalObjectRead.surfaceType
    sourceBinding := outcome.finalObjectRead.binding
    readBlock := outcome.finalObjectRead.readBlock
    targetValue := outcome.finalObjectRead.targetValue
    argumentEmission := by
      rw [outcome.finalObjectName_eq,
        outcome.finalObjectSurfaceType_eq]
      exact destination.localEmission
    sourceBindingLookup :=
      outcome.finalObjectRead.generatedLocal.resolves
    sourceTypeTranslation :=
      outcome.finalObjectRead.generatedLocal.typeTranslation
    sourceKind :=
      outcome.finalObjectRead.generatedLocal.kind
    sourceLocalLookup :=
      outcome.finalObjectRead.localLookup
    valueRelated := by
      rw [outcome.finalObjectTargetValue_eq]
      exact outcome.valueRelation
    targetObjectCasted := by
      intro _surfaceType_eq
      rw [outcome.finalObjectType_eq,
        outcome.finalObjectTargetValue_eq]
      exact
        (CertiLean.CompCert.V318.Concrete.Laws.pointerMemory program
          (ConstructorRuntimeLayer.extend base program projectionIds)
          ).pointerCasted _ _ initialMemory.nextBlock Offset.zero
    evaluation :=
      outcome.finalObjectRead.evaluation
  }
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
            argumentValue =
              (baseState.allocateConstructor info sourceArguments).2 := by
          exact Option.some.inj (by
            simpa [Runtime.State.write, Runtime.State.read] using
              sourceRead.symm)
        subst argumentValue
        exact capturedRead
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
            baseState.read argumentId = some argumentValue := by
          rw [Runtime.State.read_write_of_name_ne
            (baseState.allocateConstructor info sourceArguments).1
            declaration.fvarId argumentId
            (baseState.allocateConstructor info sourceArguments).2
            name_ne] at sourceRead
          simpa using sourceRead
        exact
          outcome.priorCapturedReads.capture previouslyInScope priorRead
  }

/--
Prepend the allocation execution to the emitter-driven setter
sequence.
-/
theorem execute
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    {allocationHeader :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds}
    {setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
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
    (environment :
      ConstructorClight1SetterEnvironment base program projectionIds
        setterHeader targetLocals directContext)
    (lowering :
      ReferenceConstructorAllocationLowering allocationHeader
        destination info arguments fresh)
    (binding :
      ConstructorLocalBindingExecution base program projectionIds
        allocationHeader targetLocals targetTemps baseAllocation baseState
        initialMemory info sourceArguments loweringState
        destination.destinationSurfaceType
        (Direct.binderName declaration.binderName)
        destination.generatedLocal fresh declaration.fvarId)
    (initial :
      ConstructorClight1SetterInitialResources primitives base program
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
        binding.finalMemory lowering.setterStatements) :
    Nonempty
      (ConstructorClight1ReferenceConstructorPrefixOutcome base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        scope directContext loweringState targetTemps initialMemory declaration
        destination) := by
  rcases
      ConstructorClight1SetterEmittedSequenceOutcome.execute environment
        initial.resources with
    ⟨setters⟩
  let allocationStep :=
    lowering.toGeneratedStatementStep binding.assignment
  let allocationStatement :=
    referenceConstructorAllocationSurfaceStatement destination
      lowering.tagExpression lowering.sizeExpression
      lowering.scalarSizeExpression
  let surfaceStatements :=
    allocationStatement :: setters.outcome.surfaceStatements
  have initialToFinal :
      baseAllocation.extend.Extends setters.outcome.finalCursor.allocation := by
    rw [← initial.cursor_eq]
    exact setters.outcome.allocationExtension
  exact ⟨{
    finalCursor := setters.outcome.finalCursor
    finished := setters.outcome.finished
    allocationExtension :=
      BlockAllocation.Extends.trans baseAllocation.extend_extends initialToFinal
    sourceFrontier_eq := by
      calc
        setters.outcome.finalCursor.allocation.sourceNext =
            initial.cursor.allocation.sourceNext :=
          setters.outcome.sourceFrontier_eq
        _ = baseAllocation.extend.sourceNext :=
          congrArg BlockAllocation.sourceNext initial.cursor_eq
    surfaceStatements
    emission := by
      calc
        Direct.emitLet directContext declaration =
            .ok (allocationStatement :: lowering.setterStatements) := by
          simpa [allocationStatement] using lowering.prefixEmission
        _ = .ok surfaceStatements := by
          change
            Except.ok
                (allocationStatement :: lowering.setterStatements) =
              Except.ok
                (allocationStatement ::
                  setters.outcome.surfaceStatements)
          rw [setters.surfaceStatements_eq,
            initial.resourcesSetterStatements_eq]
    statementCount := by
      have setterCount := setters.outcome.statementCount
      rw [initial.cursorInitialized_eq] at setterCount
      simp only [Nat.zero_add] at setterCount
      change
        (allocationStatement ::
          setters.outcome.surfaceStatements).length =
            sourceArguments.length + 1
      simp only [List.length_cons]
      omega
    clightStatements :=
      allocationStep.clightStatement :: setters.clightStatements
    lowering := by
      exact
        ToClight.lowerStatements_cons LP64ClightContext.context
          allocationStatement setters.outcome.surfaceStatements
          loweringState fresh.finalState
          setters.outcome.finalCursor.loweringState
          allocationStep.clightStatement setters.clightStatements
          allocationStep.lowering
          (by
            simpa only [initial.cursorLoweringState_eq] using
              setters.lowering)
    statementPrefix := by
      intro function continuation clightSuffix suffixNonempty
      rcases
          setters.outcome.statementPrefix function continuation clightSuffix
            suffixNonempty with
        ⟨setterPrefix⟩
      have setterPrefixEq :
          StatementPrefixExecution
            (clightModel program
              (ConstructorRuntimeLayer.extend base program projectionIds))
            LP64ClightContext.context
            fresh.finalState setters.outcome.finalCursor.loweringState
            (Clight1FunctionEntry program
              (ConstructorRuntimeLayer.extend base program projectionIds))
            function continuation
            targetLocals
              (targetTemps.set fresh.identifier
                binding.assignment.resultValue)
              binding.finalMemory
            targetLocals setters.outcome.finalCursor.targetTemps
              setters.outcome.finalCursor.memory
            setters.outcome.surfaceStatements clightSuffix := by
        simpa only [initial.cursorLoweringState_eq,
          initial.cursorTargetTemps_eq, initial.cursorMemory_eq] using
          setterPrefix
      exact
        ⟨StatementPrefixExecution.cons setterPrefixEq
          allocationStep.lowering
          (allocationStep.execution
            (Clight1FunctionEntry program
              (ConstructorRuntimeLayer.extend base program projectionIds))
            function
            (.sequence
              (Clight.Statement.sourceSeq
                (setterPrefixEq.clightStatements ++ clightSuffix))
              continuation))
          allocationStep.nonSkip
          (suffixNonempty setterPrefixEq.clightStatements)⟩
    stateRelation := setters.outcome.stateRelation
    valueRelation := setters.outcome.valueRelation
    finalObjectRead := setters.finalObjectRead
    finalObjectSurfaceType_eq :=
      setters.finalObjectSurfaceType_eq.trans
        initial.resourcesObjectSurfaceType_eq
    finalObjectName_eq :=
      setters.finalObjectName_eq.trans initial.resourcesObjectName_eq
    finalObjectBinding_eq :=
      setters.finalObjectBinding_eq.trans initial.resourcesObjectBinding_eq
    finalObjectType_eq := by
      calc
        setters.finalObjectRead.binding.type =
            initial.resources.objectRead.binding.type :=
          congrArg ToClight.LocalBinding.type
            setters.finalObjectBinding_eq
        _ =
            RuntimeHeaderClight.objectPointerType
              LP64ClightContext.context :=
          initial.resources.objectType_eq
    finalObjectTargetValue_eq :=
      setters.finalObjectTargetValue_eq.trans
        initial.resources.objectValue_eq
    loweringLocals_eq := by
      calc
        setters.outcome.finalCursor.loweringState.locals =
            initial.cursor.loweringState.locals :=
          setters.loweringLocals_eq
        _ = fresh.finalState.locals :=
          congrArg ToClight.State.locals initial.cursorLoweringState_eq
        _ = loweringState.locals := by
          simp [ToClight.FreshTemporaryCertificate.finalState]
    loweringVariables_eq := by
      calc
        setters.outcome.finalCursor.loweringState.variables =
            initial.cursor.loweringState.variables :=
          setters.loweringVariables_eq
        _ = fresh.finalState.variables :=
          congrArg ToClight.State.variables initial.cursorLoweringState_eq
        _ = loweringState.variables := by
          simp [ToClight.FreshTemporaryCertificate.finalState]
    priorCapturedReads := by
      simpa using
        setters.preserveCapturedReads initial.priorCapturedReads
    scalarHeap := fun noUSize small scalarHeap =>
      setters.outcome.scalarHeap
        (by
          rw [initial.cursor_eq, initial.cursorMemory_eq]
          exact binding.scalarHeap noUSize small scalarHeap)
    preservation := by
      intro reserved older localsUnreserved
      have bindingFrame :
          initialMemory.PreservesReservedBlocks reserved binding.finalMemory :=
        (binding.callPreservation.preservesReservedBlocks fun block member =>
            (older block member).1).assignLocation
          (localsUnreserved binding.assignment.localLookup)
          binding.assignment.assignResult
      have settersFrame := setters.outcome.preservation
      rw [initial.cursorMemory_eq] at settersFrame
      exact
        bindingFrame.trans
          (settersFrame.mono fun block member =>
            ⟨bindingFrame.validBlock (older block member).1, (older block member).2⟩)
  }⟩

end ConstructorClight1ReferenceConstructorPrefixOutcome

end

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Recursive lexical entry after a reference-constructor prefix

This module connects the exact allocation-and-setter execution certificate for
a reference constructor to the lexical certificate required by the
let continuation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace ConstructorClight1ReferenceConstructorPrefixOutcome

/--
The completed reference-constructor prefix produces the world-indexed lexical
entry for the let continuation. The destination is transported through the
setter lowering, while the captured-read boundary adds the constructor result
to the child scope.
-/
theorem afterLexicalEntry
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState : Runtime.State}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {initialLoweringState : ToClight.State}
    {initialTargetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {initialMemory : Memory.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        initialLoweringState declaration}
    (entry :
      AllocationLexicalEntry program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext functionReturnType initialLoweringState targetLocals
        initialTargetTemps baseAllocation initialMemory sourceJoins baseState
        (.let declaration next) root)
    (outcome :
      ConstructorClight1ReferenceConstructorPrefixOutcome base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        entry.scope directContext initialLoweringState initialTargetTemps
        initialMemory declaration destination) :
    Nonempty
      (AllocationLexicalEntry program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext functionReturnType outcome.finalCursor.loweringState
        targetLocals outcome.finalCursor.targetTemps outcome.finalCursor.allocation
        outcome.finalCursor.memory sourceJoins
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        next root) := by
  have binderFresh :
      entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl _ fresh _ =>
        exact fresh
  let finalDestination :
      LetLocal directContext LP64ClightContext.context
        outcome.finalCursor.loweringState declaration :=
    LetLocal.rebaseLoweringState
      (by
        intro name binding lookup
        simpa only [outcome.loweringLocals_eq] using lookup)
      (by
        intro item member
        simpa only [outcome.loweringVariables_eq] using member)
      destination
  let childReads :=
    outcome.afterCapturedReads binderFresh entry.variableNamesAccounted
  exact
    entry.letNext outcome.loweringLocals_eq finalDestination childReads

end ConstructorClight1ReferenceConstructorPrefixOutcome

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Recursive relation after a reference-constructor prefix

This module lifts the exact world-indexed reference-constructor prefix through
the recursive invariant, checked basic-block lowering, and the
generated-function code region.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace AllocationEntryInvariant

/--
Advance the complete recursive invariant through an exact allocation and
setter prefix for a reference constructor.
-/
theorem afterReferenceConstructor
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {initialTargetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {baseState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {destination :
      LetLocal directContext LP64ClightContext.context
        initialLoweringState declaration}
    (entry :
      AllocationEntryInvariant program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext function initialLoweringState
        targetLocals initialTargetTemps baseAllocation initialMemory sourceJoins
        baseState (.let declaration next) root)
    (lexicalEntry :
      AllocationLexicalEntry program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext function.returnType initialLoweringState targetLocals
        initialTargetTemps baseAllocation initialMemory sourceJoins baseState
        (.let declaration next) root)
    (outcome :
      ConstructorClight1ReferenceConstructorPrefixOutcome base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        lexicalEntry.scope directContext initialLoweringState
        initialTargetTemps initialMemory declaration destination) :
    AllocationEntryInvariant program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      projectionIds directContext function outcome.finalCursor.loweringState
      targetLocals outcome.finalCursor.targetTemps outcome.finalCursor.allocation
      outcome.finalCursor.memory sourceJoins
      ((baseState.allocateConstructor info sourceArguments).1.write
        declaration.fvarId
        (baseState.allocateConstructor info sourceArguments).2)
      next root := by
  exact
    entry.afterTargetStep outcome.loweringLocals_eq outcome.stateRelation
      (ConstructorClight1ReferenceConstructorPrefixOutcome.afterLexicalEntry
        lexicalEntry outcome)
      entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

namespace AllocationEntryRelation

/--
Advance the checked recursive relation through an exact reference-constructor
prefix.
-/
theorem afterReferenceConstructor
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {initialTargetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {baseState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {destination :
      LetLocal directContext LP64ClightContext.context
        initialLoweringState declaration}
    (entry :
      AllocationEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext function initialLoweringState
        targetLocals initialTargetTemps baseAllocation initialMemory sourceJoins
        baseState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (lexicalEntry :
      AllocationLexicalEntry program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext function.returnType initialLoweringState targetLocals
        initialTargetTemps baseAllocation initialMemory sourceJoins baseState
        (.let declaration next) root)
    (outcome :
      ConstructorClight1ReferenceConstructorPrefixOutcome base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        lexicalEntry.scope directContext initialLoweringState
        initialTargetTemps initialMemory declaration destination) :
    AllocationEntryRelation program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      projectionIds directContext function outcome.finalCursor.loweringState
      targetLocals outcome.finalCursor.targetTemps outcome.finalCursor.allocation
      outcome.finalCursor.memory sourceJoins
      ((baseState.allocateConstructor info sourceArguments).1.write
        declaration.fvarId
        (baseState.allocateConstructor info sourceArguments).2)
      next root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix = outcome.surfaceStatements :=
    Except.ok.inj (prefixEmission.symm.trans outcome.emission)
  subst surfacePrefix
  have notTailProp :
      ¬Direct.isTailCall directContext (.let declaration next) := by
    simp only [notTail, Bool.false_eq_true, not_false_eq_true]
  let preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name
              outcome.finalCursor.loweringState.locals =
            some binding :=
    fun {name binding} lookup => by
      simpa only [outcome.loweringLocals_eq] using lookup
  let preservesVariable :
      ∀ {item},
        item ∈ initialLoweringState.variables →
          item ∈ outcome.finalCursor.loweringState.variables :=
    fun {item} member => by
      simpa only [outcome.loweringVariables_eq] using member
  exact {
    invariant :=
      entry.invariant.afterReferenceConstructor lexicalEntry outcome
    checkedLowering :=
      entry.checkedLowering.afterPrefix parentEmission childEmission
        outcome.lowering
    declaredLocals :=
      DeclaredLocals.rebaseLoweringState preservesLocal
        preservesVariable
        (DeclaredLocals.letNext entry.declaredLocals notTailProp)
  }

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
Advance a located recursive entry through an exact reference-constructor
prefix while retaining its occurrence in the enclosing generated function.
-/
theorem afterReferenceConstructor
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {initialLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {initialTargetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {baseState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context
        initialLoweringState declaration}
    (located :
      LocatedEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext function functionStringTable
        functionContinuation initialLoweringState targetLocals
        initialTargetTemps baseAllocation initialMemory sourceJoins baseState
        (.let declaration next) clightTail root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (lexicalEntry :
      AllocationLexicalEntry program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext function.returnType initialLoweringState targetLocals
        initialTargetTemps baseAllocation initialMemory sourceJoins baseState
        (.let declaration next) root)
    (outcome :
      ConstructorClight1ReferenceConstructorPrefixOutcome base program
        projectionIds targetLocals baseAllocation baseState
        ((baseState.allocateConstructor info sourceArguments).1.write
          declaration.fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2 info
        sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero)
        lexicalEntry.scope directContext initialLoweringState
        initialTargetTemps initialMemory declaration destination) :
    LocatedEntryRelation program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      projectionIds directContext function functionStringTable
      functionContinuation outcome.finalCursor.loweringState targetLocals
      outcome.finalCursor.targetTemps outcome.finalCursor.allocation
      outcome.finalCursor.memory sourceJoins
      ((baseState.allocateConstructor info sourceArguments).1.write
        declaration.fvarId
        (baseState.allocateConstructor info sourceArguments).2)
      next clightTail root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix = outcome.surfaceStatements :=
    Except.ok.inj (prefixEmission.symm.trans outcome.emission)
  subst surfacePrefix
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  have prefixLabelsEmpty :
      Clight.StatementList.declaredLabels outcome.clightStatements = [] :=
    RuntimeRefinement.LocatedEntryRelation.emittedLetPrefixLabelsEmpty
      outcome.emission outcome.lowering
  rcases
      region.afterPrefix parentEmission childEmission childJoinEmission
        outcome.lowering prefixLabelsEmpty with
    ⟨childRegion⟩
  exact {
    entry :=
      located.entry.afterReferenceConstructor notTail lexicalEntry outcome
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed reference-constructor edges

This module packages the exact source step, emission, Clight1
lowering, concrete runtime execution, and recursive child relation for one
non-tail reference-constructor let.

The source allocation is normalized to `Runtime.State.allocateConstructor`.
On the target side, the certificate retains the exact generated
`lean_alloc_ctor` call and destination assignment followed by every generated
`lean_ctor_set` statement.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.ObjectRepresentationReadiness
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

noncomputable section

/--
All source, lowering, concrete target-execution, and recursive-entry witnesses
for one non-tail reference-constructor edge.
-/
structure ReferenceConstructorEdge
    (primitives : Runtime.Primitives)
    (base : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    (allocationHeader :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (info : CtorInfo)
    (arguments : Array (Arg .impure))
    (clightTail : List Clight.Statement)
    (root : Option LexicalRoot := none) : Type where
  valueShape :
    declaration.value = .ctor info arguments
  reference :
    ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)
  sourceArguments : List SourceValue
  sourceStep :
    EvalLet (Runtime.model primitives) sourceState declaration.type
      declaration.value
      (sourceState.allocateConstructor info sourceArguments).1
      (sourceState.allocateConstructor info sourceArguments).2
  argumentsEvaluated :
    EvalArgs (Runtime.model primitives) sourceState arguments.toList
      sourceArguments
  destination :
    LetLocal directContext LP64ClightContext.context loweringState
      declaration
  fresh :
    ToClight.FreshTemporaryCertificate LP64ClightContext.context
      loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  lowering :
    ReferenceConstructorAllocationLowering allocationHeader
      destination info arguments fresh
  allocation :
    ConstructorAllocationExecution base program projectionIds
      allocationHeader targetLocals targetTemps baseAllocation sourceState
      initialMemory info sourceArguments
  binding :
    ConstructorLocalBindingExecution base program projectionIds
      allocationHeader targetLocals targetTemps baseAllocation sourceState
      initialMemory info sourceArguments loweringState
      destination.destinationSurfaceType
      (Direct.binderName declaration.binderName)
      destination.generatedLocal fresh declaration.fvarId
  scope : Scope
  initialResources :
    ConstructorClight1SetterInitialResources primitives base program
      projectionIds targetLocals baseAllocation sourceState
      ((sourceState.allocateConstructor info sourceArguments).1.write
        declaration.fvarId
        (sourceState.allocateConstructor info sourceArguments).2)
      (sourceState.allocateConstructor info sourceArguments).2 info
      sourceArguments
      (.pointer initialMemory.nextBlock Offset.zero)
      scope directContext destination.destinationSurfaceType
      (Direct.binderName declaration.binderName)
      destination.generatedLocal.binding fresh.finalState
      (targetTemps.set fresh.identifier binding.assignment.resultValue)
      binding.finalMemory lowering.setterStatements
  outcome :
    ConstructorClight1ReferenceConstructorPrefixOutcome base program
      projectionIds targetLocals baseAllocation sourceState
      ((sourceState.allocateConstructor info sourceArguments).1.write
        declaration.fvarId
        (sourceState.allocateConstructor info sourceArguments).2)
      (sourceState.allocateConstructor info sourceArguments).2 info
      sourceArguments
      (.pointer initialMemory.nextBlock Offset.zero)
      scope directContext loweringState targetTemps
      initialMemory declaration destination
  child :
    LocatedEntryRelation program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      projectionIds directContext function functionStringTable
      functionContinuation outcome.finalCursor.loweringState targetLocals
      outcome.finalCursor.targetTemps outcome.finalCursor.allocation
      outcome.finalCursor.memory sourceJoins
      ((sourceState.allocateConstructor info sourceArguments).1.write
        declaration.fvarId
        (sourceState.allocateConstructor info sourceArguments).2)
      next clightTail root

namespace ReferenceConstructorEdge

/--
Construct the complete edge from the exact located entry, the
typing of the current source state, the static setter environment, and
allocator target resolution.
-/
theorem ofLocatedEntry
    (primitives : Runtime.Primitives)
    (base : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    (allocationHeader :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {sourceValue : Runtime.Value}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (environment :
      ConstructorClight1SetterEnvironment base program projectionIds
        setterHeader targetLocals directContext)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (located :
      LocatedEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps baseAllocation
        initialMemory sourceJoins sourceState (.let declaration next)
        clightTail root)
    (valueShape :
      declaration.value = .ctor info arguments)
    (reference :
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (target :
      ConstructorAllocationExecution.ResolvedTarget
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        targetLocals targetTemps initialMemory LP64ClightContext.context
        allocationHeader) :
    Nonempty
      (ReferenceConstructorEdge primitives base program
        allocationHeader setterHeader projectionIds directContext function
        functionStringTable functionContinuation loweringState targetLocals
        targetTemps baseAllocation initialMemory sourceJoins sourceState declaration
        next info arguments clightTail root) := by
  have constructorStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.ctor info arguments) evaluatedState sourceValue := by
    simpa only [valueShape] using valueStep
  rcases
      (EvalLet.constructor_iff
        (Runtime.model primitives) sourceState evaluatedState declaration.type
        info arguments sourceValue).mp constructorStep with
    ⟨sourceArguments, argumentsEvaluated, sourceAllocation⟩
  change
    Runtime.ConstructorAllocation info sourceArguments sourceState
      evaluatedState sourceValue at sourceAllocation
  replace sourceAllocation :=
    Runtime.ConstructorAllocation.allocate_of_reference reference sourceAllocation
  have evaluatedState_eq :
      evaluatedState =
        (sourceState.allocateConstructor info sourceArguments).1 := by
    simpa using (congrArg Prod.fst sourceAllocation).symm
  have sourceValue_eq :
      sourceValue =
        (sourceState.allocateConstructor info sourceArguments).2 := by
    simpa using (congrArg Prod.snd sourceAllocation).symm
  subst evaluatedState
  subst sourceValue
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectResult :
      Direct.isObjectType declaration.type = true :=
    lexicalEntry.objectRepresentationsReady.letDecl_value
      |>.referenceConstructorResult valueShape reference
  rcases
      lexicalEntry.objectRepresentationsReady.letDecl_value
        |>.constructorArguments valueShape with
    ⟨argumentsReady⟩
  have letReady :=
    CertiLean.CodeReady.letDecl_value lexicalEntry.ready
  rw [valueShape] at letReady
  rw [lexicalEntry.limits_eq_lean64] at letReady
  have evaluatedArgumentsLength :
      sourceArguments.length = arguments.size := by
    simpa using EvalArgs.length_eq argumentsEvaluated
  have sourceArgumentsLength :
      sourceArguments.length = info.size :=
    evaluatedArgumentsLength.trans letReady.2.1
  have sourceObjectArguments :
      Runtime.allObjectValues sourceArguments :=
    sourceTyped.allObjectValues_of_evalArgs argumentsReady
      argumentsEvaluated
  let argumentReads :=
    ScopedCapturedReadBoundary.evalArgsRemainingFVarReads
      letReady.2.2 lexicalEntry.capturedReads argumentsEvaluated
  obtain
      ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    environment.freshIdentifiers.certificate loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  rcases
      ReferenceConstructorAllocationLowering.ofEmission
        environment.compatibility allocationHeader destination valueShape
        reference prefixEmission fresh with
    ⟨lowering⟩
  have destinationSurfaceType :
      destination.destinationSurfaceType = .leanObjectPointer := by
    exact
      Except.ok.inj
        (destination.typeEmission.symm.trans
          (Direct.ofImpureType_of_isObjectType declaration.type objectResult))
  have translatedObject :
      ToClight.ofType LP64ClightContext.context
          destination.destinationSurfaceType =
        .ok
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context) := by
    rw [destinationSurfaceType]
    exact
      CertiLean.EmitC.RuntimeHeaderClight.ofType_leanObjectPointer LP64ClightContext.context
  have destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context :=
    Except.ok.inj
      (destination.generatedLocal.typeTranslation.symm.trans
        translatedObject)
  have generatedCasts :=
    CompCertLp64GeneratedNatCastLaws.toGeneratedNatLiteralCastLaws
      (clightContext := LP64ClightContext.context)
      (generatedNatCasts program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      (by rfl)
  have indexCasts :
      ObjectSetExecution.NatLiteralUnsignedCastAvailable
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        LP64ClightContext.context :=
    GeneratedNatLiteralCastLaws.toNatLiteralUInt32CastAvailable
      generatedCasts
  rcases
      constructorScalarSizeArgumentExecution program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        info.usize info.ssize with
    ⟨scalarSize⟩
  rcases
      ConstructorAllocationExecution.argumentsExecute indexCasts scalarSize
        with
    ⟨targetArguments⟩
  rcases
      ConstructorAllocationExecution.execute
        located.entry.invariant.state letReady.1 sourceArgumentsLength
        sourceObjectArguments
        (argumentReads.valuesAllocatedBelow argumentsEvaluated)
        target targetArguments with
    ⟨allocation⟩
  rcases
      ConstructorLocalBindingExecution.execute allocation destinationType
        destinationBlock destinationLookup declaration.fvarId with
    ⟨binding⟩
  have binderFresh :
      lexicalEntry.scope.Fresh declaration.fvarId := by
    cases lexicalEntry.ready with
    | letDecl _ fresh _ => exact fresh
  rcases
      ConstructorClight1SetterInitialResources.ofBinding
        located.entry.invariant.state lexicalEntry.capturedReads binderFresh
        letReady.2.2 lexicalEntry.variableNamesAccounted
        located.entry.invariant.localEntry.loweringIdentifiers
        located.entry.invariant.localEntry.localNamesInjective
        located.entry.invariant.localEntry.localBlocksInjective
        argumentsReady argumentsEvaluated destinationType lowering binding
        with
    ⟨initialResources⟩
  rcases
      ConstructorClight1ReferenceConstructorPrefixOutcome.execute
        environment lowering binding initialResources with
    ⟨outcome⟩
  exact ⟨{
    valueShape
    reference
    sourceArguments
    sourceStep := valueStep
    argumentsEvaluated
    destination
    fresh
    lowering
    allocation
    binding
    scope := lexicalEntry.scope
    initialResources
    outcome
    child :=
      located.afterReferenceConstructor notTail lexicalEntry outcome
  }⟩

end ReferenceConstructorEdge

end

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Complete-program reference-constructor edges

This module discharges every translation-unit premise of the world-indexed
reference-constructor edge. The exact complete generated Clight1 program
supplies:

* source-to-Clight target compatibility at the selected declaration;
* global resolution of `lean_alloc_ctor`, `lean_box`, and `lean_ctor_set`;
* function-entry non-shadowing for all three runtime identifiers; and
* the concrete LP64 fresh-temporary supply.

The typing of the current source state remains an explicit premise. It
connects evaluated LCNF arguments to their world-indexed object
representations and is carried along the execution by the enclosing source
simulation rather than by the translation-unit wrapper.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
Translation-unit evidence shared by every recursive reference-constructor
occurrence in one exact generated function.
-/
structure ReferenceConstructorProgramEnvironment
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
    (program : CheckedProgram)
    (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (functionDeclaration : Decl .impure)
    (directContext : Direct.Context)
    (function : Clight.Function) : Type where
  checkedProgramInput :
    program.input = certified.program
  directContext_eq :
    directContext = {
      resolved.context runtimeBoundary with
      currentFunction := functionDeclaration.name
      currentParameters := functionDeclaration.params
    }
  functionNames :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model :=
        clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
      (clightContext := LP64ClightContext.context)
      directContext function

namespace ReferenceConstructorProgramEnvironment

/--
Retain exactly the allocator declaration facts from the source-stage object
setter header.
-/
theorem allocationHeader
    {runtimeHeader : Program.HeaderBoundary}
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader) :
    ConstructorAllocation.HeaderBoundaryCertificate
      LP64ClightContext.context runtimeHeader setterHeader.ids where
  allocCtorIdentifier_eq :=
    setterHeader.initialization.allocCtorIdentifier_eq
  allocCtorMember :=
    setterHeader.initialization.allocCtorMember

/-- Concrete global laws for the constructor runtime layer at one memory. -/
def globalLaws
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
    {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext function)
    (memory : Memory.State) :
    LeanObjectTagClight.ProgramGlobalEnvironmentLaws
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      certified.program memory := by
  rw [← environment.checkedProgramInput]
  exact
    globalEnvironment program
      (ConstructorRuntimeLayer.extend base program projectionIds) memory

/--
Build the static lowering and call-target environment used by every setter in
one constructor suffix.
-/
def setterEnvironment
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
    {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {blockAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps blockAllocation
        initialMemory sourceJoins sourceState code clightTail root) :
    ConstructorClight1SetterEnvironment base program projectionIds
      setterHeader targetLocals directContext where
  compatibility :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  freshIdentifiers :=
    LP64ClightContext.freshIdentifierSupply
  boxTarget := by
    intro temps memory
    exact
      resolvedClight1BoxTarget_of_function_entry certified setterHeader
        (environment.globalLaws memory)
        (functionClassification program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        located.entry.invariant.localEntry.functionAllocation
        (environment.functionNames.runtimeIdentifierAbsent
          ObjectSetHeaderClight.boxName setterHeader.boxIdentifier
          ObjectSetFunctionNames.boxGeneratedNameSeparation
          setterHeader.boxIdentifier_eq)
  setterTarget := by
    intro temps memory
    exact
      resolvedClight1SetterTarget_of_function_entry certified setterHeader
        (environment.globalLaws memory)
        (functionClassification program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        located.entry.invariant.localEntry.functionAllocation
        (environment.functionNames.runtimeIdentifierAbsent
          ObjectSetHeaderClight.setterName setterHeader.setterIdentifier
          ObjectSetFunctionNames.setterGeneratedNameSeparation
          setterHeader.setterIdentifier_eq)

/-- Resolve the exact external allocator at one recursive function entry. -/
def resolvedAllocationTarget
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
    {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext function)
    {initializationIds : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds)
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {blockAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps blockAllocation
        initialMemory sourceJoins sourceState code clightTail root) :
    ConstructorAllocationExecution.ResolvedTarget
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      targetLocals targetTemps initialMemory LP64ClightContext.context
      header :=
  ConstructorAllocationExecution.resolvedTarget_of_function_entry certified
    header (environment.globalLaws initialMemory)
    (functionClassification program
      (ConstructorRuntimeLayer.extend base program projectionIds))
    located.entry.invariant.localEntry.functionAllocation
    (environment.functionNames.allocCtorIdentifierAbsent header)

/--
Construct a complete reference-constructor edge with every translation-unit
and global-call premise derived from the exact generated Clight1 program.
-/
theorem referenceConstructorEdge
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
    {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {blockAllocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {sourceValue : Runtime.Value}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (located :
      LocatedEntryRelation program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps blockAllocation
        initialMemory sourceJoins sourceState (.let declaration next)
        clightTail root)
    (valueShape :
      declaration.value = .ctor info arguments)
    (reference :
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false) :
    Nonempty
      (ReferenceConstructorEdge primitives base program
        (allocationHeader setterHeader) setterHeader projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps blockAllocation initialMemory sourceJoins
        sourceState declaration next info arguments clightTail root) := by
  let allocation := allocationHeader setterHeader
  let setters := environment.setterEnvironment setterHeader located
  let target :=
    environment.resolvedAllocationTarget allocation located
  exact
    ReferenceConstructorEdge.ofLocatedEntry primitives base
      program allocation setterHeader projectionIds setters sourceTyped
      located valueShape reference valueStep notTail target

end ReferenceConstructorProgramEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
