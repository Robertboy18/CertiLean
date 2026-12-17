/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Let.Edge
import CertiLean.Simulation.Leaf

/-!
# Concrete terminal edges

The world-indexed `return` and `unreachable` terminals and the root-indexed result
relation. The `unreachable` terminal reaches the Clight call of the noreturn
`lean_internal_panic_unreachable` (`AllocationEntryRelation.unreachableSimulation`).
-/

/-!
## Root-indexed results of world-indexed execution

The recursive generated-body simulation uses one fixed result relation while
individual instructions may extend the finite source-address to target-block
world. This relation therefore remembers the root world and existentially
selects the final extending world.

A returned target state has already released its generated local blocks, so
the result retains the runtime `AllocationStateRelation` but not the live-local
allocation invariant. An unreachable source result is related to the Clight
state that calls the external `lean_internal_panic_unreachable` with no
arguments, with the runtime `AllocationStateRelation` at the memory of the call.
That runtime function is noreturn, so the relation only claims that the call
is reached.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/--
Terminal source/Clight relation rooted at an initial allocation world,
for a function body whose return goes to `returnContinuation`.

A returned source value and state are related to a Clight `returning` state
exactly when its continuation is `returnContinuation` and some world
extending `rootAllocation` relates the source state to the final memory and the
source value to the returned C value. An unreachable source result is related
to a call of the external function named `lean_internal_panic_unreachable`
with no arguments, at a memory related to the source state in a world
extending `rootAllocation`. No other pair is related.
-/
def ResultRelation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) →
      Prop
  | .returned sourceValue sourceState,
      .returning targetValue continuation finalMemory =>
        continuation = returnContinuation ∧
          ∃ finalAllocation,
            rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock targetLocals)
                finalAllocation sourceState finalMemory ∧
              finalAllocation.ValueRelation sourceValue targetValue
  | .unreachable sourceState,
      .calling (.external external _ _ _) [] _ finalMemory =>
        RuntimeRefinement.NamedExternal LP64ClightContext.context
            "lean_internal_panic_unreachable" external ∧
          ∃ finalAllocation,
            rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock targetLocals)
                finalAllocation sourceState finalMemory
  | _, _ =>
      False

namespace ResultRelation

/--
Package a returned value and cleaned memory from the current world, for a
`returning` state whose continuation is the expected return continuation.
-/
theorem returned
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation finalAllocation : BlockAllocation}
    {sourceValue : Runtime.Value}
    {sourceState : Runtime.State}
    {targetValue : Value}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {finalMemory : Memory.State}
    (extension : rootAllocation.Extends finalAllocation)
    (state :
      AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
        sourceState finalMemory)
    (value : finalAllocation.ValueRelation sourceValue targetValue) :
    ResultRelation program runtime primitives projectionIds
      continuation targetLocals rootAllocation
      (.returned sourceValue sourceState)
      (.returning targetValue continuation finalMemory) :=
  ⟨rfl, finalAllocation, extension, state, value⟩

/--
Package an unreachable result: a call of the external function named
`lean_internal_panic_unreachable` with no arguments, at a memory related to the
source state in an extending world, for every return continuation.
-/
theorem unreachable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation finalAllocation : BlockAllocation}
    {sourceState : Runtime.State}
    {external : Clight.ExternalFunction}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {returnContinuation continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {finalMemory : Memory.State}
    (named :
      RuntimeRefinement.NamedExternal LP64ClightContext.context
        "lean_internal_panic_unreachable" external)
    (extension : rootAllocation.Extends finalAllocation)
    (state :
      AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
        sourceState finalMemory) :
    ResultRelation program runtime primitives projectionIds
      returnContinuation targetLocals rootAllocation
      (.unreachable sourceState)
      (.calling (.external external argumentTypes resultType convention) []
        continuation finalMemory) :=
  ⟨named, finalAllocation, extension, state⟩

end ResultRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed return

A return reads one generated local, casts that value to the exact
generated function-result type, releases every automatic local block, and
enters the Clight returning state. The source value and cleaned target memory
remain related at the current allocation world.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

namespace AllocationEntryRelation

/--
The concrete resources of a terminal `return fvarId` for every result relation: from an entry of
the `return`, a source state typed by `directContext` and the read of `fvarId`, the generated
local is read, cast to the function-result type and every automatic local block is released, when
`related` relates the returned source value and state to the Clight returning state at the memory
of every cleanup of the entry and every target value related to the source value.
-/
theorem returnLeafResourcesOf
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        lowered.function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.return fvarId) root)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceRead : sourceState.read fvarId = some sourceValue)
    (related :
      ∀ {targetValue : (clightModel program runtime).Value}
        (cleanup :
          GeneratedFunctionLocalCleanup program runtime projectionIds targetLocals allocation
            sourceState targetMemory),
        allocation.ValueRelation sourceValue targetValue →
        resultRelation (.returned sourceValue sourceState)
          (.returning targetValue continuation.callContinuation cleanup.finalMemory)) :
    Nonempty
      (ReturnLeafResources resultRelation
        directContext LP64ClightContext.context loweringState functionEntry
        lowered continuation targetLocals targetTemps targetMemory sourceJoins
        sourceState fvarId sourceValue) := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables fvarId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  rcases entry.invariant.returnsReady with
    ⟨resultSourceType,
      ⟨resultSurfaceType, resultSourceEmission, resultTargetEmission⟩,
      codeReady⟩
  rcases codeReady.returned with
    ⟨localSourceType, returnSurfaceType, localTypeLookup,
      localTypeEmission, resultTypeEmission⟩
  have typed :
      GeneratedValueType sourceValue localSourceType :=
    sourceTyped.generatedAt sourceRead localTypeLookup
  have readTypeEmission :
      Direct.ofImpureType localSourceType =
        .ok read.sourceSurfaceType :=
    Direct.Context.local_type read.argumentEmission localTypeLookup
  have readSurface_eq_return :
      read.sourceSurfaceType = returnSurfaceType :=
    Except.ok.inj (readTypeEmission.symm.trans localTypeEmission)
  have returnSurface_eq_result :
      returnSurfaceType = resultSurfaceType :=
    Except.ok.inj (resultTypeEmission.symm.trans resultSourceEmission)
  have localTargetEmission :
      ToClight.ofType LP64ClightContext.context returnSurfaceType =
        .ok lowered.function.returnType := by
    simpa only [returnSurface_eq_result] using resultTargetEmission
  have bindingType_eq :
      read.sourceBinding.type = lowered.function.returnType := by
    apply Except.ok.inj
    exact
      read.sourceTypeTranslation.symm.trans
        (by
          simpa only [readSurface_eq_return] using localTargetEmission)
  have canonical :
      Scalar.CanonicalFor lowered.function.returnType read.targetValue :=
    typed.canonicalFor localTypeEmission localTargetEmission
      read.valueRelated.representation
  have noDecay :
      ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
        ToClight.localExpr read.sourceBinding :=
    generatedLocal_decay_of_impureType
      read.toTargetRead.generatedLocalBindingCertificate readTypeEmission
  have localExprType :
      (ToClight.localExpr read.sourceBinding).typeOf =
        read.sourceBinding.type := by
    simp [ToClight.localExpr, read.sourceKind, Clight.Expr.typeOf]
  have expressionType_eq :
      (ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)).typeOf =
          lowered.function.returnType := by
    rw [noDecay]
    exact localExprType.trans bindingType_eq
  have cast :
      (clightModel program runtime).cast read.targetValue
          (ToClight.decayArray
            (ToClight.localExpr read.sourceBinding)).typeOf
          lowered.function.returnType targetMemory =
        some read.targetValue := by
    rw [expressionType_eq]
    exact
      Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical
  rcases
      entry.invariant.state.cleanup
        entry.invariant.localEntry.localBlocksInjective with
    ⟨cleanup⟩
  have resultRelated := related cleanup read.valueRelated
  exact
    ⟨{
      binding := read.sourceBinding
      targetMemory := cleanup.finalMemory
      sourceName := read.sourceName
      sourceType := read.sourceSurfaceType
      expressionValue := read.targetValue
      targetValue := read.targetValue
      sourceRead := sourceRead
      emitterLocal := read.argumentEmission
      loweringLocal := read.sourceBindingLookup
      evaluation := read.evaluation
      cast := cast
      freeLocals := cleanup.freeLocals
      resultRelated := resultRelated
    }⟩

/--
Construct the exact concrete resources for a terminal return: `returnLeafResourcesOf` at
`ResultRelation`.
-/
theorem returnLeafResources
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        lowered.function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.return fvarId))
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceRead : sourceState.read fvarId = some sourceValue) :
    Nonempty
      (ReturnLeafResources
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation targetLocals rootAllocation)
        directContext LP64ClightContext.context loweringState functionEntry
        lowered continuation targetLocals targetTemps targetMemory sourceJoins
        sourceState fvarId sourceValue) :=
  entry.returnLeafResourcesOf sourceTyped sourceRead fun cleanup valueRelated =>
    ResultRelation.returned rootExtension cleanup.state valueRelated

/--
Construct the exact recursive derivation for a return, followed by
the Clight statements `clightTail`.
-/
theorem returnSimulation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        lowered.function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.return fvarId))
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceRead : sourceState.read fvarId = some sourceValue)
    (clightTail : List Clight.Statement := []) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (ResultRelation program runtime primitives
            projectionIds continuation.callContinuation targetLocals rootAllocation)
          (.returned sourceValue sourceState))
        directContext LP64ClightContext.context loweringState functionEntry
        lowered.function continuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.return fvarId)
        (.returned sourceValue sourceState) clightTail) := by
  rcases
      entry.returnLeafResources sourceTyped rootExtension sourceRead with
    ⟨resources⟩
  exact ⟨resources.recursive clightTail⟩

/--
Construct the concrete resources for a terminal unreachable. The
complete program resolves the emitted call of `lean_internal_panic_unreachable`
to the external declaration retained by `header`, the emitted function names
keep that global atom free of generated locals, and the entry state relation
holds at the memory of the call. Nothing is assumed about the call returning.
-/
theorem unreachableLeafResources
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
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
    {loweringState : ToClight.State}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {type : Lean.Expr}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        lowered.function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.unreach type))
    (rootExtension : rootAllocation.Extends allocation) :
    Nonempty
      (UnreachableLeafResources
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation targetLocals rootAllocation)
        directContext LP64ClightContext.context loweringState functionEntry
        lowered continuation targetLocals targetTemps targetMemory sourceJoins
        sourceState type) := by
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← environment.checkedProgramInput]
    exact Laws.globalEnvironment program runtime targetMemory
  let target :=
    UnreachableExecution.resolvedTarget
      (temps := targetTemps) certified header globalLaws
      (Laws.functionClassification program runtime)
      (entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (environment.functionNames.unreachableIdentifierAbsent header)))
  have classify :
      (clightModel program runtime).classifyFunction
          (UnreachableExecution.functionExpression header).typeOf =
        some ([], .void, Clight.defaultCallingConvention) := by
    simpa [UnreachableExecution.functionExpression,
      GeneratedMain.voidNoArgumentFunctionType, Clight.Expr.typeOf] using
      target.target.classify
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps targetMemory
        (UnreachableExecution.functionExpression header)
        target.target.functionValue := by
    simpa [UnreachableExecution.functionExpression,
      GeneratedMain.voidNoArgumentFunctionType] using
      target.target.evaluateFunction
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some
          (.external (UnreachableExecution.external LP64ClightContext.context)
            [] .void Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq,
      UnreachableExecution.fundef_eq_external]
  have named :
      RuntimeRefinement.NamedExternal LP64ClightContext.context
        "lean_internal_panic_unreachable"
        (UnreachableExecution.external LP64ClightContext.context) :=
    ⟨_, rfl⟩
  exact
    ⟨{
      functionLoweringState := loweringState
      finalLoweringState := loweringState
      clightFunction := UnreachableExecution.functionExpression header
      clightArguments := []
      argumentTypes := []
      resultType := .void
      convention := Clight.defaultCallingConvention
      external := UnreachableExecution.external LP64ClightContext.context
      functionValue := target.target.functionValue
      argumentValues := []
      functionLowering := by
        simpa [UnreachableHeaderClight.name] using
          UnreachableExecution.lowerFunction header loweringState
      argumentsLowering :=
        UnreachableExecution.lowerArguments LP64ClightContext.context
          loweringState
      classification := classify
      functionEvaluation := evaluateFunction
      argumentsEvaluation :=
        UnreachableExecution.evaluateArguments targetLocals targetTemps
          targetMemory
      functionLookup := findFunction
      resultRelated :=
        ResultRelation.unreachable named rootExtension
          entry.invariant.state.runtime
    }⟩

/--
Construct the exact recursive derivation for an unreachable: the
emitted block reaches the Clight call of the noreturn
`lean_internal_panic_unreachable`, and the pinned world-indexed result
relation holds at that call.
-/
theorem unreachableSimulation
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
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
    {loweringState : ToClight.State}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {type : Lean.Expr}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        lowered.function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.unreach type))
    (rootExtension : rootAllocation.Extends allocation) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (ResultRelation program runtime primitives
            projectionIds continuation.callContinuation targetLocals rootAllocation)
          (.unreachable sourceState))
        directContext LP64ClightContext.context loweringState functionEntry
        lowered.function continuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.unreach type)
        (.unreachable sourceState)) := by
  rcases
      entry.unreachableLeafResources (primitives := primitives)
        (functionEntry := functionEntry) (continuation := continuation)
        environment header rootExtension with
    ⟨resources⟩
  exact ⟨resources.recursive⟩

end AllocationEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
