/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Cases.If
import LeanCodegen.Simulation.Concrete.Data.ScalarHeap

/-!
# Recursive simulations that keep the scalar heap relation

`ScalarLocatedRecursive` is `LocatedRecursive` with one more invariant: the
located entry also has `EmbeddedConstructorScalarHeapRelation`, the `size_t`
and scalar readback of every constructor object of the source heap in the
block its address maps to, and a returned result relates the final memory by
it as well (`ScalarResultRelation`).

`ScalarResultRelation` is `ResultRelation` with
`EmbeddedConstructorScalarHeapRelation` of the returned source state and the
final memory added to its returned case; every other case is
`ResultRelation` itself.

The steps of `LocatedRecursive` that do not touch constructor objects are
restated here for `ScalarLocatedRecursive`:

* `return` (`returnScalarRecursive`): freeing the local blocks leaves every
  heap block unchanged (`EmbeddedConstructorScalarHeapRelation.freeLocals`);
* boxed-scalar, small-natural and scalar-literal `let`s
  (`boxedScalarLetScalarRecursive`, `naturalLetScalarRecursive`,
  `scalarLetScalarRecursive`): the runtime call preserves the existing blocks
  and the assignment writes a local block
  (`EmbeddedConstructorScalarHeapRelation.callAssignLocal`);
* the byte `if` (`scalarIfScalarRecursive`), which runs its arm in the same
  memory: `scalarIfSimulation` (Cases/If.lean) with the invariant passed to
  the arm.

The byte `switch` needs no copy: `scalarSwitchSimulation` is generic in the
result relation.

`DataLocatedRecursive readback` states both properties at once: at `true` it
is `ScalarLocatedRecursive` and at `false` it gives `LocatedRecursive`, with
the result relation `DataResultRelation readback`. The steps that allocate or
write constructor objects (Data/Ctor.lean, Data/Box.lean, Data/ScalarSet.lean)
are proved once for both values; they keep the scalar heap relation only when
`readback` is `true`.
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

/--
`ResultRelation` with the scalar heap relation added to its
returned case: a returned source value and state are related to a Clight
returning state when its continuation is `returnContinuation`, some world
extending `rootAllocation` relates the state, the
value and the final memory, and every constructor object of the returned
source heap has its `size_t` and scalar area related in the final memory
(`EmbeddedConstructorScalarHeapRelation`). Every other pair of results is
related as by `ResultRelation`.
-/
def ScalarResultRelation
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
              finalAllocation.ValueRelation sourceValue targetValue ∧
              EmbeddedConstructorScalarHeapRelation finalAllocation.embedding
                sourceState.heap finalMemory
  | result, state =>
      ResultRelation program runtime primitives projectionIds
        returnContinuation targetLocals rootAllocation result state

/--
`ScalarLocatedRecursive … code` is `LocatedRecursive … code` with the scalar
heap relation as one more premise and one more conclusion: from every located
world-indexed entry of `code` whose memory relates the `size_t` and scalar
area of every constructor object of the source heap
(`EmbeddedConstructorScalarHeapRelation`), with a typed source state and a
world that `rootAllocation` extends, every source execution of `code` with result
`sourceResult` has a recursive generated-body simulation under
`executionContinuation` for the result relation `ScalarResultRelation`
rooted at `rootAllocation`, pinned to `sourceResult`. It is `LocatedRecursiveWith` with no root
frame and no invariant at the entry premise `EmbeddedConstructorScalarHeapRelation` and the result
relation `ScalarResultRelation`.
-/
def ScalarLocatedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (code : Code .impure) : Prop :=
  LocatedRecursiveWith none none program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation sourceJoins sourceResult
    (ScalarResultRelation program runtime primitives
      projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
    code (entryPremises := [fun allocation sourceState targetMemory =>
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory])

/--
The result relation of a data body: `ScalarResultRelation` when `readback` is
`true` and `ResultRelation` when it is `false`.
-/
def DataResultRelation
    (readback : Bool)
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
      Prop :=
  match readback with
  | true =>
      ScalarResultRelation program runtime primitives projectionIds
        returnContinuation targetLocals rootAllocation
  | false =>
      ResultRelation program runtime primitives projectionIds
        returnContinuation targetLocals rootAllocation

/--
`DataLocatedRecursive readback … code`: from every located world-indexed
entry of `code` with a typed source state and a world that `rootAllocation`
extends, whose memory relates the `size_t` and scalar area of every
constructor object of the source heap (`EmbeddedConstructorScalarHeapRelation`)
if `readback` is `true`, every source execution of `code` with result
`sourceResult` has a recursive generated-body simulation under
`executionContinuation` for the result relation `DataResultRelation readback`
at the call continuation of `executionContinuation`, rooted at `rootAllocation`
and pinned to `sourceResult`. At `true` it gives `ScalarLocatedRecursive`
(`toScalarLocatedRecursive`); at `false` it gives
`LocatedRecursive` (`toLocatedRecursive`). It is `LocatedRecursiveWith` with no root frame and
no invariant at the entry premise `readback = true → EmbeddedConstructorScalarHeapRelation …` and
the result relation `DataResultRelation readback`.
-/
def DataLocatedRecursive
    (readback : Bool)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (code : Code .impure) : Prop :=
  LocatedRecursiveWith none none program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation sourceJoins sourceResult
    (DataResultRelation readback program runtime primitives
      projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
    code (entryPremises := [fun allocation sourceState targetMemory =>
      readback = true →
        EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory])

namespace DataLocatedRecursive

variable {program : CheckedProgram}
variable {runtime : Runtime.Interface}
variable {primitives : Runtime.Primitives}
variable {projectionIds : ProjectionHeaderClight.Identifiers}
variable {directContext : Direct.Context}
variable {lowered : ToClight.LoweredFunction}
variable {functionContinuation executionContinuation :
  ClightSemantics.Continuation (clightModel program runtime)}
variable {targetLocals :
  ClightSemantics.LocalEnvironment (clightModel program runtime)}
variable {rootAllocation : BlockAllocation}
variable {sourceJoins : JoinEnv}
variable {sourceResult : ExecResult (Runtime.model primitives)}
variable {code : Code .impure}

/-- `DataLocatedRecursive true` gives `ScalarLocatedRecursive`. -/
theorem toScalarLocatedRecursive
    (recursive :
      DataLocatedRecursive true program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult code) :
    ScalarLocatedRecursive program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult code :=
  fun located scalars sourceTyped rootExtension sourceExecution =>
    recursive located (fun _ => scalars) sourceTyped rootExtension
      sourceExecution

/-- `DataLocatedRecursive false` gives `LocatedRecursive`. -/
theorem toLocatedRecursive
    (recursive :
      DataLocatedRecursive false program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult code) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult code :=
  fun located sourceTyped rootExtension sourceExecution =>
    recursive located (fun readback_eq => nomatch readback_eq) sourceTyped
      rootExtension sourceExecution

end DataLocatedRecursive

namespace AllocationEntryRelation

/--
The return leaf resources of `returnLeafResourcesOf` for the result relation
`ScalarResultRelation`, from an entry whose memory relates the scalar areas
of the source heap.
-/
theorem scalarReturnLeafResources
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
    (scalars :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
        targetMemory)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceRead : sourceState.read fvarId = some sourceValue) :
    Nonempty
      (ReturnLeafResources
        (ScalarResultRelation program runtime primitives projectionIds
          continuation.callContinuation targetLocals rootAllocation)
        directContext LP64ClightContext.context loweringState functionEntry
        lowered continuation targetLocals targetTemps targetMemory sourceJoins
        sourceState fvarId sourceValue) :=
  entry.returnLeafResourcesOf sourceTyped sourceRead fun cleanup valueRelated =>
    ⟨rfl, allocation, rootExtension, cleanup.state, valueRelated,
      EmbeddedConstructorScalarHeapRelation.freeLocals scalars
        entry.invariant.state.runtime (by exact cleanup.freeLocals)⟩

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
A `return` has the recursive simulation property `ScalarLocatedRecursive`
under every execution continuation.
-/
theorem returnScalarRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (fvarId : FVarId) :
    ScalarLocatedRecursive program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult (.return fvarId) := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    scalars sourceTyped rootExtension sourceExecution
  obtain ⟨sourceValue, sourceRead, rfl⟩ :=
    (Exec.return_iff _ _ _ _ _).mp sourceExecution
  rcases
      located.entry.scalarReturnLeafResources scalars sourceTyped
        rootExtension sourceRead with
    ⟨resources⟩
  exact ⟨resources.recursive⟩

/--
A `let` of a value that lowers to `lean_box(index)` for an index below `2 ^ 31`
(`Clight1.BoxedScalarValue index`) with an object-represented destination
extends `ScalarLocatedRecursive` of its continuation code to the `let`, as
`LocatedRecursiveWith.boxedScalarLet` does for `LocatedRecursive`.
-/
theorem boxedScalarLetScalarRecursive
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
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      ScalarLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult next) :
    ScalarLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let declaration next) := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    scalars sourceTyped rootExtension sourceExecution
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    valueShape.isTailCall_let
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨evaluatedState_eq, value_eq⟩ := valueShape.evalLet_result valueStep
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.boxedScalarLetEdge (primitives := primitives) boxHeader
      projectionIds
      (executionContinuation := executionContinuation)
      located valueShape fit valueStep objectType notTail
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId (.tagged index)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (valueShape.letResultTypeReady objectType) literalRefinement
      valueStep
  obtain ⟨child⟩ :=
    nextRecursive edge.child
      (EmbeddedConstructorScalarHeapRelation.callAssignLocal
        (source := sourceState) scalars
        located.entry.invariant.state.runtime
        edge.execution.targetExecution.allocationExtension
        edge.execution.targetExecution.callPreservation
        ⟨_, _, edge.execution.targetExecution.destinationLookup⟩
        edge.execution.targetExecution.assignment.assignResult)
      childTyped
      (rootExtension.trans
        edge.execution.targetExecution.allocationExtension)
      nextExecution
  obtain ⟨_, steps⟩ :=
    edge.execution.targetStepsAt
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ []))
        executionContinuation)
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail
        edge.execution.lowering.prefixEmission
        child.simulation.emission)
      edge.execution.lowering.statementLowering steps
      (by simp [Clight1.boxedScalarLetClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
A `let` of a natural literal below `UInt32.size` with an object-represented destination extends
`ScalarLocatedRecursive` of its continuation code to the `let`, as `LocatedRecursiveWith.naturalLet`
does for `LocatedRecursive`: `naturalLetSimulation` with the scalar heap relation carried across the
call and the assignment.
-/
theorem naturalLetScalarRecursive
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
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      ScalarLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult next) :
    ScalarLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let declaration next) := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    scalars sourceTyped rootExtension sourceExecution
  exact
    naturalLetSimulation environment literalHeader literalRefinement valueShape range objectType
      located sourceTyped sourceExecution fun edge _ childTyped nextExecution =>
        nextRecursive edge.child
          (EmbeddedConstructorScalarHeapRelation.callAssignLocal
            (source := sourceState) scalars
            located.entry.invariant.state.runtime
            edge.execution.targetExecution.allocationExtension
            edge.execution.targetExecution.callPreservation
            ⟨_, _, edge.execution.targetExecution.destinationLookup⟩
            edge.execution.targetExecution.assignment.assignResult)
          childTyped
          (rootExtension.trans edge.execution.targetExecution.allocationExtension)
          nextExecution

/--
A `let` of an unboxed scalar literal extends `ScalarLocatedRecursive` of its
continuation code to the `let`, as `LocatedRecursiveWith.scalarLet` does for
`LocatedRecursive`.
-/
theorem scalarLetScalarRecursive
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
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (nextRecursive :
      ScalarLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult next) :
    ScalarLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let declaration next) := by
  intro loweringState targetTemps allocation targetMemory sourceState located
    scalars sourceTyped rootExtension sourceExecution
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have literalStep := valueStep
  rw [valueShape] at literalStep
  have concrete :=
    literalRefinement _ _ _ _ (EvalLet.literal_inv literalStep)
  have sourceResult_eq :
      evaluatedState = sourceState ∧
        value = scalarLiteralSourceValue literal := by
    cases scalarLiteral <;> cases concrete <;> exact ⟨rfl, rfl⟩
  obtain ⟨evaluatedState_eq, value_eq⟩ := sourceResult_eq
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.scalarLiteralEdge program runtime primitives
      projectionIds located scalarLiteral valueShape valueStep notTail
      literalRefinement
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have literalReady : LiteralTypeReady declaration.type literal :=
    CodeReady.letDecl_literalType lexicalEntry.ready valueShape
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId
          (scalarLiteralSourceValue literal)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (by rw [valueShape]; cases scalarLiteral <;> exact literalReady)
      literalRefinement valueStep
  obtain ⟨child⟩ :=
    nextRecursive edge.child
      (EmbeddedConstructorScalarHeapRelation.callAssignLocal
        (source := sourceState) scalars
        located.entry.invariant.state.runtime
        (BlockAllocation.Extends.refl allocation) (.refl targetMemory)
        ⟨_, _, edge.execution.targetExecution.destinationLookup⟩
        edge.execution.targetExecution.assignment)
      childTyped rootExtension nextExecution
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail
        edge.execution.lowering.prefixEmission
        child.simulation.emission)
      edge.execution.lowering.statementLowering
      (edge.execution.targetSteps
        (functionEntry := Clight1FunctionEntry program runtime)
        lowered.function
        (.sequence
          (Clight.Statement.sourceSeq
            (child.simulation.clightStatements ++ []))
          executionContinuation))
      (by simp [scalarLiteralClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
**Optimized `if` on a byte.** A `cases` block on a discriminant of LCNF type
`UInt8` whose alternatives the emitter lowers to a C `if`
(`caseAlternativesUseSwitch alternatives = false`, that is `[ctor, ctor]` or
`[ctor, default]`) has the recursive simulation property `ScalarLocatedRecursive`
when every arm emits no nested join point and has it, at the same
continuations: `scalarIfSimulation` at the result relation of
`ScalarLocatedRecursive`, the arm running in the memory of the block.
-/
theorem scalarIfScalarRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ScalarLocatedRecursive program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation sourceJoins sourceResult alt.getCode) :
    ScalarLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  intro loweringState targetTemps allocation targetMemory sourceState located scalars
    sourceTyped rootExtension execution
  obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
  exact scalarIfSimulation shape compatibility discriminantType armsJoins located sourceTyped
    execution fun alt mem _ armLocated armExecution =>
      armsRecursive alt mem armLocated scalars sourceTyped rootExtension armExecution

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
