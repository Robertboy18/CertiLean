/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Entry
import CertiLean.Simulation.Concrete.Let.BoxCall

/-!
# The concrete scalar-boxing edge

The world-indexed scalar-boxing let: its exact execution, the recursive relation and
entry after it, the edge, and its complete-program form.
-/

/-!
## World-indexed execution of scalar boxing

This module joins the real explicit-boxing emitter with the concrete source
and Clight1 executions. It covers all seven scalar rows selected by the emitter:

* `UInt8` and `UInt16` execute the reconstructed internal `lean_box`;
* `UInt32` executes the nonallocating specialized runtime helper;
* `UInt64`, `USize`, `Float`, and `Float32` execute their allocating helpers.

The certificate retains the exact source-stage lowering, source box step,
generated caller assignment, later allocation world, and lexical read
boundary required by the recursive continuation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.Simulation

/-- Repackage an exact world-indexed local read as the compiler argument. -/
noncomputable def scalarBoxingArgument
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation memory
        valueId sourceValue) :
    ScalarBoxingArgument directContext LP64ClightContext.context
      loweringState valueId where
  sourceName := read.sourceName
  sourceSurfaceType := read.sourceSurfaceType
  generatedLocal := read.generatedLocalBindingCertificate
  localEmission := read.argumentEmission

/--
Source, lowering, concrete helper, and caller assignment witness for
one explicit scalar box.
-/
structure ScalarBoxingExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (type : Correspondence.ScalarBoxingType)
    (header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type))
    (valueId : Lean.FVarId)
    (sourceValue sourceResult : Runtime.Value)
    (read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue) : Type where
  lowering :
    CertiLean.EmitC.Clight1.Simulation.BoxLetLowering
      type header destination (scalarBoxingArgument read) fresh
  sourceEvaluation :
    EvalLet (Runtime.model primitives) sourceState declaration.type
      declaration.value evaluatedState sourceResult
  concreteEvaluation :
    Runtime.BoxEvaluation .little type.expr sourceValue sourceState
      evaluatedState sourceResult
  objectType :
    Direct.isObjectType declaration.type = true
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation sourceState initialMemory
  targetExecution :
    ScalarBoxingAssignmentExecution base program type header
      projectionIds caller continuation targetLocals targetTemps allocation
      sourceState evaluatedState initialMemory destination fresh valueId
      sourceValue sourceResult read

namespace ScalarBoxingExecution

/-- Scalar boxing does not change any pre-existing source local binding. -/
theorem evaluatedRead_eq
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds caller continuation targetLocals targetTemps allocation
        sourceState evaluatedState initialMemory destination fresh valueId
        sourceValue sourceResult read)
    (identifier : Lean.FVarId) :
    evaluatedState.read identifier = sourceState.read identifier := by
  have box := execution.concreteEvaluation
  generalize typeEquality : type.expr = boxType at box
  cases box <;> rfl

/-- The concrete source box result is always object represented. -/
theorem sourceResultIsObject
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds caller continuation targetLocals targetTemps allocation
        sourceState evaluatedState initialMemory destination fresh valueId
        sourceValue sourceResult read) :
    sourceResult.IsObject := by
  have box := execution.concreteEvaluation
  generalize typeEquality : type.expr = boxType at box
  cases box <;> trivial

/--
After the helper call and destination assignment, the newly bound object is
readable through its exact generated Clight local.
-/
noncomputable def capturedRead
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds caller continuation targetLocals targetTemps allocation
        sourceState evaluatedState initialMemory destination fresh valueId
        sourceValue sourceResult read) :
    AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend base)
      directContext fresh.finalState targetLocals
      (targetTemps.set fresh.identifier
        execution.targetExecution.runtimeOutcome.resultValue)
      execution.targetExecution.runtimeOutcome.laterAllocation
      execution.targetExecution.finalMemory declaration.fvarId sourceResult := by
  let rebased :=
    LetLocal.rebaseAfterFreshTemporary fresh destination
  have destinationType :=
    letObjectDestinationType destination execution.objectType
  have byValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .pointer LP64ClightContext.context.leanObjectType Clight.noAttr
  have canonical :
      Scalar.CanonicalFor destination.generatedLocal.binding.type
        execution.targetExecution.runtimeOutcome.resultValue := by
    rw [destinationType]
    exact
      execution.targetExecution.valueRelated.canonicalFor_objectPointer
        execution.sourceResultIsObject _ _
  have casted :
      ClightSemantics.CastedValue
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        destination.generatedLocal.binding.type
        execution.targetExecution.runtimeOutcome.resultValue := by
    intro memory
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have assignedDereference :=
    (byValueAssignment program (ScalarBoxingRuntimeLayer.extend base))
      |>.byValueReadback byValue casted
        execution.targetExecution.assignment
  exact {
    sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := rebased.destinationSurfaceType
    sourceBinding := rebased.generatedLocal.binding
    readBlock := execution.targetExecution.block
    targetValue := execution.targetExecution.runtimeOutcome.resultValue
    argumentEmission := rebased.localEmission
    sourceBindingLookup := rebased.generatedLocal.resolves
    sourceTypeTranslation := rebased.generatedLocal.typeTranslation
    sourceKind := rebased.generatedLocal.kind
    sourceLocalLookup := by
      change
        targetLocals destination.generatedLocal.binding.identifier =
          some
            (execution.targetExecution.block,
              destination.generatedLocal.binding.type)
      exact execution.targetExecution.destinationLookup
    valueRelated := execution.targetExecution.valueRelated
    targetObjectCasted := by
      intro _
      exact casted
    evaluation := by
      have variableRead :
          ClightSemantics.EvalExpr
            (clightModel program (ScalarBoxingRuntimeLayer.extend base))
            targetLocals
            (targetTemps.set fresh.identifier
              execution.targetExecution.runtimeOutcome.resultValue)
            execution.targetExecution.finalMemory
            (.variable destination.generatedLocal.binding.identifier
              destination.generatedLocal.binding.type)
            execution.targetExecution.runtimeOutcome.resultValue :=
        .lvalue
          (.local execution.targetExecution.destinationLookup)
          (by
            simpa only [Clight.Expr.typeOf] using assignedDereference)
      rw [
        LetLocal.rebaseAfterFreshTemporary_binding
          fresh destination]
      simpa [ToClight.localExpr, destination.generatedLocal.kind,
        ToClight.decayArray, Clight.Expr.typeOf, destinationType,
        RuntimeHeaderClight.objectPointerType,
        InitializationHeaderClight.objectPointerType,
        GeneratedMain.objectPointerType, ToClight.pointerType] using
          variableRead
  }

/--
The helper and destination assignment preserve every older lexical read and
add the newly bound boxed object to the child scope.
-/
noncomputable def afterCapturedReads
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds caller continuation targetLocals targetTemps allocation
        sourceState evaluatedState initialMemory destination fresh valueId
        sourceValue sourceResult read)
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
      ScopedCapturedReadBoundary program
        (ScalarBoxingRuntimeLayer.extend base) directContext scope
        loweringState targetLocals targetTemps allocation initialMemory
        sourceState) :
    ScopedCapturedReadBoundary program
      (ScalarBoxingRuntimeLayer.extend base) directContext
      (scope.addVariable declaration.fvarId) fresh.finalState targetLocals
      (targetTemps.set fresh.identifier
        execution.targetExecution.runtimeOutcome.resultValue)
      execution.targetExecution.runtimeOutcome.laterAllocation
      execution.targetExecution.finalMemory
      (evaluatedState.write declaration.fvarId sourceResult) := by
  let readsAfterCall :
      ScopedCapturedReadBoundary program
        (ScalarBoxingRuntimeLayer.extend base) directContext scope
        loweringState targetLocals
        (targetTemps.set fresh.identifier
          execution.targetExecution.runtimeOutcome.resultValue)
        execution.targetExecution.runtimeOutcome.laterAllocation
        execution.targetExecution.runtimeOutcome.finalMemory sourceState :=
    reads.transport execution.initialRelation.callerLocals
      execution.targetExecution.allocationExtension
      execution.targetExecution.runtimeOutcome.preservation
  let readsAfterAssignment :
      ScopedCapturedReadBoundary program
        (ScalarBoxingRuntimeLayer.extend base) directContext scope
        loweringState targetLocals
        (targetTemps.set fresh.identifier
          execution.targetExecution.runtimeOutcome.resultValue)
        execution.targetExecution.runtimeOutcome.laterAllocation
        execution.targetExecution.finalMemory sourceState :=
    readsAfterCall.ofDistinctBlockAssignment
      (assignment := execution.targetExecution.assignment)
      (by
        intro argumentId argumentValue inScope sourceRead
        let oldRead := readsAfterCall.capture inScope sourceRead
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId inScope
        have argument_ne :
            argumentId ≠ declaration.fvarId := by
          intro identifier_eq
          subst argumentId
          exact (binderFresh.name_ne argumentUsed) rfl
        have emittedNamesDistinct :
            Direct.binderName declaration.binderName ≠ oldRead.sourceName :=
          localNamesInjective destination.localEmission
            oldRead.argumentEmission (Ne.symm argument_ne)
        have targetIdentifiersDistinct :
            destination.generatedLocal.binding.identifier ≠
              oldRead.sourceBinding.identifier :=
          ToClight.Context.SourceIdentifiersInjective.identifiers_ne
            LP64ClightContext.sourceIdentifiersInjective
            emittedNamesDistinct
            (loweringIdentifiers destination.generatedLocal.resolves)
            (loweringIdentifiers oldRead.sourceBindingLookup)
        intro blocks_eq
        exact targetIdentifiersDistinct
          (localBlocksInjective
            execution.targetExecution.destinationLookup
            oldRead.sourceLocalLookup blocks_eq))
  let rebasedReads :
      ScopedCapturedReadBoundary program
        (ScalarBoxingRuntimeLayer.extend base) directContext scope
        fresh.finalState targetLocals
        (targetTemps.set fresh.identifier
          execution.targetExecution.runtimeOutcome.resultValue)
        execution.targetExecution.runtimeOutcome.laterAllocation
        execution.targetExecution.finalMemory sourceState :=
    readsAfterAssignment.rebaseLoweringStatePreserving
      (by
        intro name binding resolution
        simpa [ToClight.FreshTemporaryCertificate.finalState] using
          resolution)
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
            argumentValue = sourceResult := by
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
        have evaluatedRead :
            evaluatedState.read argumentId = some argumentValue := by
          rw [Runtime.State.read_write_of_name_ne
            evaluatedState declaration.fvarId argumentId sourceResult
            name_ne] at sourceRead
          exact sourceRead
        have priorRead :
            sourceState.read argumentId = some argumentValue := by
          rw [← execution.evaluatedRead_eq argumentId]
          exact evaluatedRead
        exact rebasedReads.capture previouslyInScope priorRead
  }

end ScalarBoxingExecution

/--
Assemble the scalar-boxing edge from checked lowering and
concrete source/target evidence.
-/
theorem scalarBoxingExecution
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (lowering :
      CertiLean.EmitC.Clight1.Simulation.BoxLetLowering
        type header destination (scalarBoxingArgument read) fresh)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceResult)
    (box :
      Runtime.BoxEvaluation .little type.expr sourceValue sourceState
        evaluatedState sourceResult)
    (objectType :
      Direct.isObjectType declaration.type = true)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState initialMemory)
    (target :
      ResolvedBoxTarget
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        targetLocals targetTemps initialMemory LP64ClightContext.context type
        header)
    (typeLookup :
      directContext.localType valueId = some type.expr)
    (destinationBlock : Block)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (ScalarBoxingExecution base program primitives type
        header projectionIds caller continuation targetLocals targetTemps
        allocation sourceState evaluatedState initialMemory destination fresh
        valueId sourceValue sourceResult read) := by
  have destinationType :=
    letObjectDestinationType destination objectType
  obtain ⟨targetExecution⟩ :=
    ScalarBoxingAssignmentExecution.execute relation target
      typeLookup box destination.generatedLocal.kind destinationType
      destinationBlock destinationLookup
  exact ⟨{
    lowering
    sourceEvaluation := valueStep
    concreteEvaluation := box
    objectType
    initialRelation := relation
    targetExecution
  }⟩

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Recursive world-indexed entry after scalar boxing

This module lifts the exact source/lowering/Clight1 scalar-boxing execution
through the lexical certificate expected by the recursive continuation. It
covers the three tagged-immediate rows and the four allocating scalar rows.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Simulation

/--
An exact scalar-boxing edge produces the complete lexical entry for its
continuation in the later allocation world.
-/
theorem
    ScalarBoxingExecution.afterLexicalEntry
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds caller continuation targetLocals targetTemps allocation
        sourceState evaluatedState initialMemory destination fresh valueId
        sourceValue sourceResult read)
    (entry :
      AllocationLexicalEntry program
        (ScalarBoxingRuntimeLayer.extend base) directContext caller.returnType
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState
        (.let declaration next) root)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective) :
    Nonempty
      (AllocationLexicalEntry program
        (ScalarBoxingRuntimeLayer.extend base) directContext caller.returnType
        fresh.finalState targetLocals
        (targetTemps.set fresh.identifier
          execution.targetExecution.runtimeOutcome.resultValue)
        execution.targetExecution.runtimeOutcome.laterAllocation
        execution.targetExecution.finalMemory sourceJoins
        (evaluatedState.write declaration.fvarId sourceResult) next root) := by
  have binderFresh :
      entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl valueReady fresh nextReady =>
        exact fresh
  have loweringLocalsEqual :
      fresh.finalState.locals = loweringState.locals :=
    LetPrefix.emitLet_lowering_locals_eq
      LP64ClightContext.context execution.lowering.prefixEmission
        execution.lowering.prefixLowering
  have loweringVariablesEqual :
      fresh.finalState.variables = loweringState.variables := by
    simp [ToClight.FreshTemporaryCertificate.finalState]
  let rebasedDestination :=
    LetLocal.rebaseLoweringState
      (finalState := fresh.finalState)
      (by
        intro name binding resolution
        simpa only [loweringLocalsEqual] using resolution)
      (by
        intro item membership
        simpa only [loweringVariablesEqual] using membership)
      destination
  let childReads :=
    execution.afterCapturedReads entry.scope binderFresh
      entry.variableNamesAccounted loweringIdentifiers localNamesInjective
      localBlocksInjective entry.capturedReads
  exact
    entry.letNext loweringLocalsEqual rebasedDestination childReads

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Recursive relation after scalar boxing

This module advances the recursive world relation, checked current-block
lowering, generated-code occurrence, and complete-program frame through the
exact Clight1 scalar-boxing call and destination store.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Simulation

namespace AllocationEntryInvariant

/-- Advance the complete recursive invariant through one scalar-boxing let. -/
theorem afterScalarBoxing
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (entry :
      AllocationEntryInvariant program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        caller loweringState targetLocals targetTemps allocation initialMemory
        sourceJoins sourceState (.let declaration next) root)
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds caller continuation targetLocals targetTemps allocation
        sourceState evaluatedState initialMemory destination fresh valueId
        sourceValue sourceResult read) :
    AllocationEntryInvariant program
      (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext caller
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier
        execution.targetExecution.runtimeOutcome.resultValue)
      execution.targetExecution.runtimeOutcome.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next root := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have childLexicalEntry :=
    execution.afterLexicalEntry lexicalEntry
      entry.localEntry.loweringIdentifiers
      entry.localEntry.localNamesInjective
      entry.localEntry.localBlocksInjective
  have loweringLocalsEqual :
      fresh.finalState.locals = loweringState.locals :=
    LetPrefix.emitLet_lowering_locals_eq
      LP64ClightContext.context execution.lowering.prefixEmission
        execution.lowering.prefixLowering
  exact
    entry.afterTargetStep loweringLocalsEqual
      execution.targetExecution.finalRelation childLexicalEntry
      entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

namespace AllocationEntryRelation

/-- Advance the checked current-block relation through scalar boxing. -/
theorem afterScalarBoxing
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (entry :
      AllocationEntryRelation program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        caller loweringState targetLocals targetTemps allocation initialMemory
        sourceJoins sourceState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds caller continuation targetLocals targetTemps allocation
        sourceState evaluatedState initialMemory destination fresh valueId
        sourceValue sourceResult read) :
    AllocationEntryRelation program
      (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext caller
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier
        execution.targetExecution.runtimeOutcome.resultValue)
      execution.targetExecution.runtimeOutcome.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [scalarBoxingSurfaceStatement destination
          (Direct.runtimeFunctionWithPrototype
            type.boxOperation
            (boxSurfaceResult type)
            (boxSurfaceParameters type))
          (.local read.sourceName read.sourceSurfaceType)
          (boxSurfaceResult type)] :=
    Except.ok.inj
      (prefixEmission.symm.trans execution.lowering.prefixEmission)
  subst surfacePrefix
  have notTailProp :
      ¬Direct.isTailCall directContext (.let declaration next) := by
    simp only [notTail, Bool.false_eq_true, not_false_eq_true]
  have loweringLocalsEqual :
      fresh.finalState.locals = loweringState.locals :=
    LetPrefix.emitLet_lowering_locals_eq
      LP64ClightContext.context execution.lowering.prefixEmission
        execution.lowering.prefixLowering
  have loweringVariablesEqual :
      fresh.finalState.variables = loweringState.variables := by
    simp [ToClight.FreshTemporaryCertificate.finalState]
  let preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name loweringState.locals = some binding →
          ToClight.findLocal? name fresh.finalState.locals = some binding :=
    fun {name binding} lookup => by
      simpa only [loweringLocalsEqual] using lookup
  let preservesVariable :
      ∀ {item},
        item ∈ loweringState.variables →
          item ∈ fresh.finalState.variables :=
    fun {item} member => by
      simpa only [loweringVariablesEqual] using member
  exact {
    invariant := entry.invariant.afterScalarBoxing execution
    checkedLowering :=
      entry.checkedLowering.afterPrefix parentEmission childEmission
        execution.lowering.prefixLowering
    declaredLocals :=
      DeclaredLocals.rebaseLoweringState preservesLocal
        preservesVariable
        (DeclaredLocals.letNext entry.declaredLocals notTailProp)
  }

end AllocationEntryRelation

namespace LocatedEntryRelation

/-- Advance a located entry through the exact scalar-boxing statement. -/
theorem afterScalarBoxing
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (located :
      LocatedEntryRelation program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds function executionContinuation targetLocals targetTemps
        allocation sourceState evaluatedState initialMemory destination fresh
        valueId sourceValue sourceResult read) :
    LocatedEntryRelation program
      (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
      function functionStringTable functionContinuation fresh.finalState
      targetLocals
      (targetTemps.set fresh.identifier
        execution.targetExecution.runtimeOutcome.resultValue)
      execution.targetExecution.runtimeOutcome.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next
      clightTail root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [scalarBoxingSurfaceStatement destination
          (Direct.runtimeFunctionWithPrototype
            type.boxOperation
            (boxSurfaceResult type)
            (boxSurfaceParameters type))
          (.local read.sourceName read.sourceSurfaceType)
          (boxSurfaceResult type)] :=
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
        [scalarBoxingClightStatement destination
          (boxFunctionExpression type header)
          (ToClight.decayArray (ToClight.localExpr read.sourceBinding))
          (boxClightResult LP64ClightContext.context type) fresh] = [] := by
    simp [Clight.StatementList.declaredLabels,
      Clight.Statement.declaredLabels,
      scalarBoxingClightStatement]
  rcases
      region.afterPrefix parentEmission childEmission childJoinEmission
        execution.lowering.prefixLowering prefixLabelsEmpty with
    ⟨childRegion⟩
  exact {
    entry := located.entry.afterScalarBoxing notTail execution
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

open CertiLean.EmitC.Clight1.ScalarBoxingExecution in
/--
The scalar-boxing execution of a non-tail `let x := box y` from a located entry of the `let`, at
the runtime `ScalarBoxingRuntimeLayer.extend base`, for each of the seven scalar types the emitter
boxes: the type `type` that source readiness selects (`type.expr = sourceType`), the source read
of `y`, the destination local, the fresh temporary, the captured read of `y`, and the source step,
the concrete box evaluation, the call of the selected `lean_box*` helper and the assignment of its
result to the destination local (`ScalarBoxingExecution`, under `executionContinuation`).
`headers` gives the header certificate of the helper of each boxed type and `targets` resolves
each selected helper at the target state; `boxingRefinement` states that every box step of the
primitive set is a concrete box step.
-/
theorem boxLetExecution
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {sourceResult : Runtime.Value}
    {sourceType : Lean.Expr}
    {valueId : Lean.FVarId}
    {clightTail : List Clight.Statement}
    (headers :
      ∀ type,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (located :
      LocatedEntryRelation program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail root)
    (valueShape :
      declaration.value = .box sourceType valueId)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceResult)
    (boxingRefinement :
      Runtime.BoxingRefinement primitives)
    (littleEndian :
      primitives.byteOrder = .little)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (targets :
      ∀ type
        (header :
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader type),
        ResolvedBoxTarget
          (clightModel program (ScalarBoxingRuntimeLayer.extend base))
          targetLocals targetTemps initialMemory LP64ClightContext.context
          type header) :
    ∃ type : Correspondence.ScalarBoxingType, type.expr = sourceType ∧
      ∃ sourceInput : Runtime.Value, sourceState.read valueId = some sourceInput ∧
        ∃ (destination :
            LetLocal directContext LP64ClightContext.context loweringState declaration)
          (fresh :
            ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
              (boxClightResult LP64ClightContext.context type))
          (read :
            AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend base)
              directContext loweringState targetLocals targetTemps allocation initialMemory
              valueId sourceInput),
          Nonempty
            (ScalarBoxingExecution base program primitives type (headers type)
              projectionIds function executionContinuation targetLocals targetTemps
              allocation sourceState evaluatedState initialMemory destination fresh valueId
              sourceInput sourceResult read) := by
  have boxStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.box sourceType valueId) evaluatedState sourceResult := by
    simpa only [valueShape] using valueStep
  rcases
      (EvalLet.box_iff (Runtime.model primitives) sourceState evaluatedState
        declaration.type sourceType valueId sourceResult).mp boxStep with
    ⟨sourceInput, sourceRead, sourceBox⟩
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have letReady :=
    CertiLean.CodeReady.letDecl_value lexicalEntry.ready
  rw [valueShape] at letReady
  obtain ⟨type, type_eq⟩ :=
    Correspondence.ScalarBoxingType.of_boxingScalarType letReady.box_type
  have selectedShape :
      declaration.value = .box type.expr valueId := by
    simpa only [type_eq] using valueShape
  have refinedBox :
      Runtime.BoxEvaluation primitives.byteOrder sourceType sourceInput
        sourceState evaluatedState sourceResult :=
    boxingRefinement.box sourceType sourceInput sourceState evaluatedState
      sourceResult sourceBox
  have concreteEvaluation :
      Runtime.BoxEvaluation .little type.expr sourceInput sourceState
        evaluatedState sourceResult := by
    rw [littleEndian] at refinedBox
    simpa only [type_eq] using refinedBox
  let read := lexicalEntry.capturedReads.capture letReady.1 sourceRead
  have objectType : Direct.isObjectType declaration.type = true :=
    ScalarBoxingReadiness.LetReady.boxResult
      lexicalEntry.scalarBoxingReady.letDecl_value valueShape
  have typeLookup : directContext.localType valueId = some type.expr :=
    sourceTyped.scalarBoxingType sourceRead concreteEvaluation
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (boxClightResult LP64ClightContext.context type)
  obtain ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  rcases
      Clight1.Simulation.BoxLetLowering.ofEmission type (headers type)
        destination (scalarBoxingArgument read) selectedShape
        prefixEmission fresh with
    ⟨lowering⟩
  exact
    ⟨type, type_eq, sourceInput, sourceRead, destination, fresh, read,
      scalarBoxingExecution (caller := function) (continuation := executionContinuation)
        lowering valueStep concreteEvaluation objectType located.entry.invariant.state
        (targets type (headers type)) typeLookup destinationBlock destinationLookup⟩

end LocatedEntryRelation

namespace FramedLocatedEntryRelation

/--
Advance a framed located entry through one scalar-boxing statement. The
selected helper and destination assignment preserve the complete-program frame
at the child.
-/
def afterScalarBoxing
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue}
    (entry :
      FramedLocatedEntryRelation program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      ScalarBoxingExecution base program primitives type header
        projectionIds function executionContinuation targetLocals targetTemps
        allocation sourceState evaluatedState initialMemory destination fresh
        valueId sourceValue sourceResult read) :
    FramedLocatedEntryRelation program
      (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
      function functionStringTable functionContinuation fresh.finalState
      targetLocals
      (targetTemps.set fresh.identifier
        execution.targetExecution.runtimeOutcome.resultValue)
      execution.targetExecution.runtimeOutcome.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next
      clightTail where
  located := entry.located.afterScalarBoxing notTail execution
  frame := execution.targetExecution.finalFrame entry.frame

end FramedLocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed scalar-boxing edges

This module packages the exact non-tail edge for an explicit
`.box`. Source readiness selects one of the seven scalar rows, the source
primitive is refined to concrete little-endian boxing, and the generated
Clight1 helper call is followed through its destination assignment and framed
recursive continuation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
All source, lowering, concrete target-execution, and recursive-entry witnesses
for one non-tail scalar-boxing let.
-/
structure ScalarBoxingEdge
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState evaluatedState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (sourceResult : Runtime.Value)
    (sourceType : Lean.Expr)
    (valueId : Lean.FVarId)
    (clightTail : List Clight.Statement) : Type where
  type : Correspondence.ScalarBoxingType
  type_eq :
    type.expr = sourceType
  header :
    Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
      LP64ClightContext.context runtimeHeader type
  valueShape :
    declaration.value = .box sourceType valueId
  sourceInput : Runtime.Value
  sourceRead :
    sourceState.read valueId = some sourceInput
  concreteEvaluation :
    Runtime.BoxEvaluation .little type.expr sourceInput sourceState
      evaluatedState sourceResult
  destination :
    LetLocal directContext LP64ClightContext.context loweringState
      declaration
  fresh :
    ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
      (boxClightResult LP64ClightContext.context type)
  read :
    AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend base)
      directContext loweringState targetLocals targetTemps allocation initialMemory
      valueId sourceInput
  execution :
    ScalarBoxingExecution base program primitives type header
      projectionIds function executionContinuation targetLocals targetTemps
      allocation sourceState evaluatedState initialMemory destination fresh valueId
      sourceInput sourceResult read
  child :
    FramedLocatedEntryRelation program
      (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
      function functionStringTable functionContinuation fresh.finalState
      targetLocals
      (targetTemps.set fresh.identifier
        execution.targetExecution.runtimeOutcome.resultValue)
      execution.targetExecution.runtimeOutcome.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next clightTail

namespace ScalarBoxingEdge

/--
Construct the complete scalar-boxing edge from an exact framed located entry,
the typing of the current source state, concrete source boxing, and the
selected generated helper.
-/
theorem ofLocatedEntry
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : Runtime.Value}
    {sourceType : Lean.Expr}
    {valueId : Lean.FVarId}
    {clightTail : List Clight.Statement}
    (headers :
      ∀ type,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (located :
      FramedLocatedEntryRelation program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (valueShape :
      declaration.value = .box sourceType valueId)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceResult)
    (boxingRefinement :
      Runtime.BoxingRefinement primitives)
    (littleEndian :
      primitives.byteOrder = .little)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (targets :
      ∀ type
        (header :
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader type),
        ResolvedBoxTarget
          (clightModel program (ScalarBoxingRuntimeLayer.extend base))
          targetLocals targetTemps initialMemory LP64ClightContext.context
          type header) :
    Nonempty
      (ScalarBoxingEdge
        (runtimeHeader := runtimeHeader) base program primitives projectionIds
        directContext function functionStringTable functionContinuation
        executionContinuation loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState evaluatedState declaration next
        sourceResult sourceType valueId clightTail) := by
  obtain ⟨type, type_eq, sourceInput, sourceRead, destination, fresh, read, ⟨execution⟩⟩ :=
    located.located.boxLetExecution (executionContinuation := executionContinuation) headers
      sourceTyped valueShape valueStep boxingRefinement littleEndian notTail targets
  exact ⟨{
    type
    type_eq
    header := headers type
    valueShape
    sourceInput
    sourceRead
    concreteEvaluation := execution.concreteEvaluation
    destination
    fresh
    read
    execution
    child := located.afterScalarBoxing notTail execution
  }⟩

end ScalarBoxingEdge

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Complete-program scalar-boxing edges

This module specializes the world-indexed scalar-boxing edge to one actual
emitted declaration in a complete generated Clight1 program. A checked
source-stage runtime-header build supplies all seven helper boundaries. The
complete program, concrete global laws, function classification, and emitted
function-name separation then resolve each selected helper at the current
function entry.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.Simulation

/--
Translation-unit evidence shared by every explicit scalar-boxing let in one
exact emitted declaration occurrence.
-/
structure ScalarBoxingProgramEnvironment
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
    (functionDeclaration : Decl .impure)
    {occurrenceMemory : Memory.State}
    (occurrenceGlobalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        certified.program occurrenceMemory)
    (occurrence :
      ProgramSimulation.EmittedDeclarationOccurrence certified
        occurrenceGlobalLaws functionDeclaration)
    (directContext : Direct.Context) : Type where
  importedInitializationFunctions : List String
  runtimeHeaderBuild :
    Clight1.RuntimeHeader.build LP64ClightContext.context
        importedInitializationFunctions =
      .ok runtimeHeader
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
      (model := clightModel program (ScalarBoxingRuntimeLayer.extend base))
      (clightContext := LP64ClightContext.context)
      directContext occurrence.selection.loweredFunction.function

namespace ScalarBoxingProgramEnvironment

/-- Concrete complete-program global laws at any current memory. -/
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
    {functionDeclaration : Decl .impure}
    {occurrenceMemory : Memory.State}
    {occurrenceGlobalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        certified.program occurrenceMemory}
    {occurrence :
      ProgramSimulation.EmittedDeclarationOccurrence certified
        occurrenceGlobalLaws functionDeclaration}
    {directContext : Direct.Context}
    (environment :
      ScalarBoxingProgramEnvironment certified program
        base functionDeclaration occurrenceGlobalLaws occurrence directContext)
    (memory : Memory.State) :
    LeanObjectTagClight.ProgramGlobalEnvironmentLaws
      (clightModel program (ScalarBoxingRuntimeLayer.extend base))
      certified.program memory := by
  rw [← environment.checkedProgramInput]
  exact
    globalEnvironment program (ScalarBoxingRuntimeLayer.extend base) memory

/--
Select the exact source-stage header boundary for one of the seven supported
scalar-boxing rows.
-/
noncomputable def header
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
    {functionDeclaration : Decl .impure}
    {occurrenceMemory : Memory.State}
    {occurrenceGlobalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        certified.program occurrenceMemory}
    {occurrence :
      ProgramSimulation.EmittedDeclarationOccurrence certified
        occurrenceGlobalLaws functionDeclaration}
    {directContext : Direct.Context}
    (environment :
      ScalarBoxingProgramEnvironment certified program
        base functionDeclaration occurrenceGlobalLaws occurrence directContext)
    (type : Correspondence.ScalarBoxingType) :
    Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
      LP64ClightContext.context runtimeHeader type :=
  Classical.choice
    (Clight1.ScalarBoxingHeader.boxCertificate_of_build
      LP64ClightContext.context environment.importedInitializationFunctions
      runtimeHeader type environment.runtimeHeaderBuild)

/-- Resolve one selected scalar-boxing helper at the recursive function entry. -/
noncomputable def resolvedTarget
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
    {functionDeclaration : Decl .impure}
    {occurrenceMemory : Memory.State}
    {occurrenceGlobalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        certified.program occurrenceMemory}
    {occurrence :
      ProgramSimulation.EmittedDeclarationOccurrence certified
        occurrenceGlobalLaws functionDeclaration}
    {directContext : Direct.Context}
    (environment :
      ScalarBoxingProgramEnvironment certified program
        base functionDeclaration occurrenceGlobalLaws occurrence directContext)
    (type : Correspondence.ScalarBoxingType)
    (header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        occurrence.selection.loweredFunction.function
        occurrence.selection.loweredFunction.stringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState code clightTail) :
    ResolvedBoxTarget
      (clightModel program (ScalarBoxingRuntimeLayer.extend base))
      targetLocals targetTemps initialMemory LP64ClightContext.context type
      header := by
  apply
    Clight1.ScalarBoxingExecution.resolvedBoxTarget_of_function_entry certified
      type header (environment.globalLaws initialMemory)
      (functionClassification program (ScalarBoxingRuntimeLayer.extend base))
      located.entry.invariant.localEntry.functionAllocation
  exact
    environment.functionNames.runtimeIdentifierAbsent
      type.boxOperation
      (Clight1.ScalarBoxing.boxIdentifier type header)
      (ScalarBoxingFunctionNames.boxGeneratedNameSeparation type)
      (Clight1.ScalarBoxing.boxIdentifier_eq type header)

/--
Construct the exact complete-program scalar-boxing edge for one selected
emitted declaration.
-/
theorem scalarBoxingEdge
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
    {primitives : Runtime.Primitives}
    {functionDeclaration : Decl .impure}
    {occurrenceMemory : Memory.State}
    {occurrenceGlobalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        certified.program occurrenceMemory}
    {occurrence :
      ProgramSimulation.EmittedDeclarationOccurrence certified
        occurrenceGlobalLaws functionDeclaration}
    {directContext : Direct.Context}
    (environment :
      ScalarBoxingProgramEnvironment certified program
        base functionDeclaration occurrenceGlobalLaws occurrence directContext)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : Runtime.Value}
    {sourceType : Lean.Expr}
    {valueId : Lean.FVarId}
    {clightTail : List Clight.Statement}
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (located :
      FramedLocatedEntryRelation program
        (ScalarBoxingRuntimeLayer.extend base) projectionIds directContext
        occurrence.selection.loweredFunction.function
        occurrence.selection.loweredFunction.stringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail)
    (valueShape :
      declaration.value = .box sourceType valueId)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceResult)
    (boxingRefinement :
      Runtime.BoxingRefinement primitives)
    (littleEndian :
      primitives.byteOrder = .little)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false) :
    Nonempty
      (ScalarBoxingEdge
        (runtimeHeader := runtimeHeader) base program primitives projectionIds
        directContext occurrence.selection.loweredFunction.function
        occurrence.selection.loweredFunction.stringTable functionContinuation
        executionContinuation loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState evaluatedState declaration next
        sourceResult sourceType valueId clightTail) := by
  exact
    ScalarBoxingEdge.ofLocatedEntry environment.header
      sourceTyped located valueShape valueStep boxingRefinement littleEndian
      notTail
      (fun type header =>
        environment.resolvedTarget type header located.located)

end ScalarBoxingProgramEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
