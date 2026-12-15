/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CountedCalls
import CertiLean.Simulation.Concrete.Heap.CountedOnceRead
import CertiLean.Simulation.Concrete.Heap.CountedSet
import CertiLean.Simulation.Concrete.Heap.CountedPap
import CertiLean.Simulation.Concrete.Heap.Unbox
import CertiLean.Simulation.Concrete.Data.IsSharedLet
import CertiLean.Simulation.Concrete.Heap.ObjectSet
import CertiLean.Simulation.Concrete.Call.Entries

/-!
# Counted let and setter steps of the certified body constructors

The counted forms (`CountedLocatedRecursiveWith`, `Heap/Run.lean`) of the `let` and scalar setter
steps of `CalleeBodyReady.framedLocatedRecursive` (`Body/Callee.lean`) that had only a framed form,
at every result relation:

* `countedBoxedScalarLetRecursiveWith`, `countedBoxedScalarLetRecursive` (its case at the premise
  `True`): a `let` of a value that lowers to `lean_box(index)` for an index
  below `2 ^ 31` (`Clight1.BoxedScalarValue index`), with an object-represented destination; the
  step is the edge `boxedScalarLetEdge`, a call that preserves every existing block followed by an
  assignment to the destination local, so the counts carry over (`CountsReady.preserveTarget`,
  `CountsReady.assign`);
* `countedErasedLetRecursive`: the erased case, at the index `0`;
* `countedNaturalLetRecursiveWith`: a `let` of a natural literal below `UInt32.size` with an
  object-represented destination, by the edge `naturalLetEdge`, with the same count argument and
  one further entry premise that the target step of every such edge carries over;
  `countedNaturalLetRecursive` is its case at the premise `True`;
* `countedUnreachableRecursive`: `unreach type` at a returned source result, which no run of
  `unreach type` reaches (`Exec.unreachable_iff`).
* `ScalarSetters.countedScalarSetRecursiveWith` and `.countedUSizeSetRecursiveWith`: one `sset` or
  `uset`, along either setter route of the header (`ScalarSetters`), with one further entry premise
  that the store keeps (`KeepsReplaceStore`, `KeepsPreserveTarget`);
* `ScalarSetChain.countedRecursiveWith`, `ScalarSetChain.countedRecursive` (its case at the premise
  `True`), `countedReferenceConstructorLetStripRecursiveWith` and
  `countedReferenceConstructorLetStripRecursive` (its case at the facts and the premise `True`): a
  chain of scalar field stores after a reference constructor `let`, by the counted setter steps,
  and the constructor `let` followed by its chain, at every fact that the constructor step gives
  and the stores keep, with one further entry premise that the constructor step and the stores
  keep.

The setter steps and the chains hold under lexical entries anchored at every root `root`. All
results are operational refinement statements (claim level (1)), for every program.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain

namespace LocatedEntryRelation

section CountedLetEdges

variable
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
  {reserved : Block → Prop}
  {rootMemory : Memory.State}
  {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (Runtime.model primitives)}
  {resultRelation :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}

/--
`LocatedRecursiveWith.boxedScalarLet` (`StraightLine.lean`) for the counted simulations with one
further entry premise `extra`, at every result relation `resultRelation`, Clight tail `clightTail`
and lexical root `root`: a `let` of a value that lowers to `lean_box(index)` for an index below
`2 ^ 31` (`Clight1.BoxedScalarValue index`), with an object-represented destination, extends a
simulation of its continuation `next` under the entry premises `CountsReady headroom`, `nextFact`
and `extra` to one of the `let` under `CountsReady headroom`, `fact` and `extra`, when every
evaluation of the `let` from a state with `fact`, followed by the write of `x`, reaches a state
with `nextFact` (`transport`), and `extra` carries over the target step of every edge
`BoxedScalarLetEdge` from a located entry of the `let` (`extraTransport`). The source step keeps
the heap; the target step calls the source-stage `lean_box(index)`, which preserves every existing
block, and assigns the result to the destination local, whose block holds no heap object, so the
counts carry over (`CountsReady.preserveTarget`, `CountsReady.assign`).
-/
theorem countedBoxedScalarLetRecursiveWith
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
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
            root →
          ∀ edge : BoxedScalarLetEdge program runtime primitives boxHeader projectionIds
              directContext lowered.function lowered.stringTable functionContinuation
              executionContinuation loweringState targetLocals targetTemps allocation
              targetMemory sourceJoins sourceState declaration next clightTail index root,
            extra allocation sourceState targetMemory →
              extra edge.execution.targetExecution.laterAllocation
                (sourceState.write declaration.fvarId (.tagged index))
                edge.execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    valueShape.isTailCall_let
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have childHolds := transport holds valueStep
  obtain ⟨evaluatedState_eq, value_eq⟩ :=
    valueShape.evalLet_result valueStep
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.boxedScalarLetEdge (primitives := primitives) boxHeader
      projectionIds
      (executionContinuation := executionContinuation)
      located valueShape fit valueStep objectType notTail
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId
          (.tagged index)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (valueShape.letResultTypeReady objectType) literalRefinement
      valueStep
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved
        edge.execution.targetExecution.finalMemory :=
    (rootFrame.trans
        (edge.execution.targetExecution.callPreservation.preservesReservedBlocks
          fun block member => rootFrame.validBlock (reservedValid block member))).assignLocation
      (localsUnreserved edge.execution.targetExecution.destinationLookup)
      edge.execution.targetExecution.assignment.assignResult
  have childCounts :
      CountsReady headroom edge.execution.targetExecution.laterAllocation
        (sourceState.write declaration.fvarId (.tagged index))
        edge.execution.targetExecution.finalMemory :=
    (counts.preserveTarget located.entry.invariant.state.runtime
        edge.execution.targetExecution.allocationExtension
        edge.execution.targetExecution.callPreservation).assign
      (by rw [CertiLean.Runtime.State.write_heap])
      edge.execution.targetExecution.finalRelation.runtime
      edge.execution.targetExecution.destinationLookup
      edge.execution.targetExecution.assignment.assignResult
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved edge.child childCounts
      childHolds (extraTransport located edge extraHolds) childTyped
      (rootExtension.trans edge.execution.targetExecution.allocationExtension) childFrame
      nextExecution
  obtain ⟨_, steps⟩ :=
    edge.execution.targetStepsAt
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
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
`LocatedRecursiveWith.boxedScalarLet` (`StraightLine.lean`) for the counted simulations, at every
result relation `resultRelation`, Clight tail `clightTail` and lexical root `root`: a `let` of a
value that lowers to `lean_box(index)` for an index below `2 ^ 31`
(`Clight1.BoxedScalarValue index`), with an object-represented destination, extends a counted
simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of the `let` at
`headroom` and the fact `fact`, when every evaluation of the `let` from a state with `fact`,
followed by the write of `x`, reaches a state with `nextFact` (`transport`). The source step keeps
the heap; the target step calls the source-stage `lean_box(index)`, which preserves every existing
block, and assigns the result to the destination local, whose block holds no heap object, so the
counts carry over: `countedBoxedScalarLetRecursiveWith` at the further entry premise `True`.
-/
theorem countedBoxedScalarLetRecursive
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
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
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  exact
    countedBoxedScalarLetRecursiveWith environment boxHeader literalRefinement valueShape fit
      objectType (extra := fun _ _ _ => True) transport (fun _ _ _ => trivial)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located))
      reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial

/--
`countedBoxedScalarLetRecursive` at the index `0` (`Clight1.BoxedScalarValue.of_erased`): an erased
`let` with an object-represented destination extends a counted simulation of its continuation at
`headroom` and `nextFact` to the `let` at `headroom` and `fact`, at every result relation, Clight
tail and lexical root, when every evaluation of the `let` from a state with `fact`, followed by the
write of `x`, reaches a state with `nextFact` (`transport`).
-/
theorem countedErasedLetRecursive
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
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
    (valueShape : declaration.value = .erased)
    (objectType : Direct.isObjectType declaration.type = true)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail :=
  countedBoxedScalarLetRecursive environment boxHeader literalRefinement (.of_erased valueShape)
    (by decide) objectType transport nextRecursive

/--
`LocatedRecursiveWith.naturalLet` (`StraightLine.lean`) for the counted simulations with one further
entry premise `extra`, at every result relation `resultRelation`, Clight tail `clightTail` and
lexical root `root`: a `let` of a natural literal below `UInt32.size` with an object-represented
destination extends a simulation of its continuation `next` under the entry premises
`CountsReady headroom`, `nextFact` and `extra` to one of the `let` under `CountsReady headroom`,
`fact` and `extra`, when every evaluation of the `let` from a state with `fact`, followed by the
write of `x`, reaches a state with `nextFact` (`transport`), and `extra` carries over the target
step of every edge `NaturalLetEdge` from a located entry of the `let` (`extraTransport`). The source
step keeps the state; the target step calls the source-stage `lean_unsigned_to_nat`, which preserves
every existing block, and assigns the result to the destination local, so the counts carry over
(`CountsReady.preserveTarget`, `CountsReady.assign`).
-/
theorem countedNaturalLetRecursiveWith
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
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
            root →
          ∀ edge : NaturalLetEdge program runtime primitives literalHeader projectionIds
              directContext lowered.function lowered.stringTable functionContinuation
              executionContinuation loweringState targetLocals targetTemps allocation
              targetMemory sourceJoins sourceState declaration next literal clightTail root,
            extra allocation sourceState targetMemory →
              extra edge.execution.targetExecution.laterAllocation
                (sourceState.write declaration.fvarId (.tagged literal))
                edge.execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail (root := root)
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      (root := root)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have childHolds := transport holds valueStep
  have literalStep := valueStep
  rw [valueShape] at literalStep
  have small :
      literal < Runtime.smallNatBound RuntimeLimits.lean64 := by
    rw [Runtime.smallNatBound_lean64]
    have fit32 : literal < 2 ^ 32 := by
      simpa [UInt32.size] using range
    omega
  obtain ⟨evaluatedState_eq, value_eq⟩ :=
    naturalImmediateSourceResult literalRefinement small literalStep
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.naturalLetEdge literalHeader projectionIds
      (executionContinuation := executionContinuation)
      located range valueShape valueStep literalRefinement objectType
      notTail
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId (.tagged literal)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (by rw [valueShape]; exact objectType) literalRefinement
      valueStep
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved
        edge.execution.targetExecution.finalMemory :=
    (rootFrame.trans
        (edge.execution.targetExecution.callPreservation.preservesReservedBlocks
          fun block member => rootFrame.validBlock (reservedValid block member))).assignLocation
      (localsUnreserved edge.execution.targetExecution.destinationLookup)
      edge.execution.targetExecution.assignment.assignResult
  have childCounts :
      CountsReady headroom edge.execution.targetExecution.laterAllocation
        (sourceState.write declaration.fvarId (.tagged literal))
        edge.execution.targetExecution.finalMemory :=
    (counts.preserveTarget located.entry.invariant.state.runtime
        edge.execution.targetExecution.allocationExtension
        edge.execution.targetExecution.callPreservation).assign
      (by rw [CertiLean.Runtime.State.write_heap])
      edge.execution.targetExecution.finalRelation.runtime
      edge.execution.targetExecution.destinationLookup
      edge.execution.targetExecution.assignment.assignResult
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved edge.child childCounts
      childHolds (extraTransport located edge extraHolds) childTyped
      (rootExtension.trans edge.execution.targetExecution.allocationExtension) childFrame
      nextExecution
  obtain ⟨_, steps⟩ :=
    edge.execution.targetStepsAt
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail
        edge.execution.lowering.prefixEmission
        child.simulation.emission)
      edge.execution.lowering.statementLowering steps
      (by simp [literalCallClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
`LocatedRecursiveWith.naturalLet` (`StraightLine.lean`) for the counted simulations, at every result
relation `resultRelation`, Clight tail `clightTail` and lexical root `root`: a `let` of a natural
literal below `UInt32.size` with an object-represented destination extends a counted simulation of
its continuation `next` at `headroom` and the fact `nextFact` to one of the `let` at `headroom` and
the fact `fact`, when every evaluation of the `let` from a state with `fact`, followed by the write
of `x`, reaches a state with `nextFact` (`transport`): `countedNaturalLetRecursiveWith` at the
further entry premise `True`.
-/
theorem countedNaturalLetRecursive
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
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  exact
    countedNaturalLetRecursiveWith environment literalHeader literalRefinement valueShape range
      objectType (extra := fun _ _ _ => True) transport (fun _ _ _ => trivial)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located))
      reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial

end CountedLetEdges

/--
`unreach type` has a counted simulation at a returned source result, at every result relation,
headroom and fact: a run of `unreach type` ends `.unreachable` (`Exec.unreachable_iff`), never
with a returned value, so the step has no source run to simulate.
-/
theorem countedUnreachableRecursive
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    (type : Expr) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins (.returned result bodyState) resultRelation headroom fact (.unreach type) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sourceExecution
  nomatch (Exec.unreachable_iff _ _ _ _ _).mp sourceExecution

end LocatedEntryRelation

/--
One `sset objectId[wordIndex, offset] : type := valueId` in front of `next`, along the setter
routes `setters` of the runtime header, at every result relation `resultRelation`, with one further
entry premise `extra` that survives the store (`KeepsReplaceStore`, `keepsStore`) and target-only
activity that preserves every existing block in an extended world (`KeepsPreserveTarget`,
`keepsPreserve`): a simulation of `next` under `CountsReady headroom`, `nextFact` and `extra`
extends to one of the `sset` under `CountsReady headroom`, `fact` and `extra` when every source
scalar set from a state with `fact` reaches one with `nextFact` (`transport`). An external setter
runs by the scalar-setter layer that `runtime` includes
(`LocatedEntryRelation.countedFramedScalarSetRecursiveWith`); a header that defines the integer
setters as Clight1 functions runs an integer setter by its body
(`.countedFramedScalarSetInternalRecursiveWith`) and declares the float setters as external
functions.
-/
theorem ScalarSetters.countedScalarSetRecursiveWith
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {root : Option LexicalRoot}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        (.sset objectId wordIndex offset valueId type next) [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  cases setters with
  | external scalar _ =>
      exact
        LocatedEntryRelation.countedFramedScalarSetRecursiveWith includes environment
          littleEndian (fun _ => scalar _) offsetFit aligned transport keepsStore nextRecursive
  | internal emittedProgram composites_eq certificate float =>
      by_cases integer :
          ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
            (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
              ConstructorSetter.identifiers fieldType).isSome
      · exact
          LocatedEntryRelation.countedFramedScalarSetInternalRecursiveWith environment
            emittedProgram composites_eq certificate littleEndian integer offsetFit aligned
            transport keepsStore keepsPreserve nextRecursive
      · obtain ⟨floatType, floatType_eq, notInteger⟩ :
            ∃ fieldType : ScalarFieldType,
              fieldType.supported.expr = type ∧
                ¬ (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
                  ConstructorSetter.identifiers fieldType).isSome := by
          apply Classical.byContradiction
          intro noFloat
          exact integer fun {fieldType} type_eq =>
            Classical.byContradiction fun notSome =>
              noFloat ⟨fieldType, type_eq, notSome⟩
        exact
          LocatedEntryRelation.countedFramedScalarSetRecursiveWith includes environment
            littleEndian
            (fun {fieldType} type_eq => by
              obtain rfl :=
                ScalarFieldType.supported_expr_injective
                  (type_eq.trans floatType_eq.symm)
              exact float fieldType (Option.not_isSome_iff_eq_none.mp notInteger))
            offsetFit aligned transport keepsStore nextRecursive

/--
One `uset objectId[index] := valueId` in front of `next`, along the setter routes `setters` of the
runtime header, at every result relation `resultRelation`, with one further entry premise `extra`
kept as in `ScalarSetters.countedScalarSetRecursiveWith`: an external `lean_ctor_set_usize` runs by
the scalar-setter layer that `runtime` includes
(`LocatedEntryRelation.countedFramedUSizeSetRecursiveWith`), a Clight1 one by its body
(`.countedFramedUSizeSetInternalRecursiveWith`).
-/
theorem ScalarSetters.countedUSizeSetRecursiveWith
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {root : Option LexicalRoot}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        (.uset objectId index valueId next) [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  cases setters with
  | external _ usize =>
      exact
        LocatedEntryRelation.countedFramedUSizeSetRecursiveWith includes environment usize
          indexFit transport keepsStore nextRecursive
  | internal emittedProgram composites_eq certificate _ =>
      exact
        LocatedEntryRelation.countedFramedUSizeSetInternalRecursiveWith environment
          emittedProgram composites_eq certificate indexFit transport keepsStore keepsPreserve
          nextRecursive

/--
`ScalarSetChain.writableRecursive` (`Data/ScalarSetInternal.lean`) for the counted simulations, at
every result relation `resultRelation`, every fact `fact` that every source scalar set and `size_t`
set keeps (`scalarFact`, `usizeFact`) and one further entry premise `extra` that survives the store
(`KeepsReplaceStore`, `keepsStore`) and target-only activity that preserves every existing block in
an extended world (`KeepsPreserveTarget`, `keepsPreserve`): a simulation of `tail` under
`CountsReady headroom`, `fact` and `extra` extends to every chain `code` of scalar setters on
`target` followed by `tail` (`ScalarSetChain`), under the same execution continuation and frame,
one setter at a time along the setter routes `setters` of the runtime header
(`ScalarSetters.countedScalarSetRecursiveWith`, `.countedUSizeSetRecursiveWith`). Each setter
stores past the count word, so the counts carry over; no premise on `target` is needed, since the
scalar area of every object is writable at every related memory.
-/
theorem ScalarSetChain.countedRecursiveWith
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {target : FVarId}
    {tail code : Code .impure}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {root : Option LexicalRoot}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            fact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later → fact later)
    (chain : ScalarSetChain target tail code)
    (tailRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        tail [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        code [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  induction chain with
  | nil => exact tailRecursive
  | scalarSet offsetFit aligned _ restRecursive =>
      exact
        setters.countedScalarSetRecursiveWith includes environment littleEndian offsetFit
          aligned (fact := fact) (nextFact := fact) (fun holds set => scalarFact holds set)
          keepsStore keepsPreserve restRecursive
  | usizeSet indexFit _ restRecursive =>
      exact
        setters.countedUSizeSetRecursiveWith includes environment indexFit
          (fact := fact) (nextFact := fact) (fun holds set => usizeFact holds set) keepsStore
          keepsPreserve restRecursive

/--
`ScalarSetChain.writableRecursive` (`Data/ScalarSetInternal.lean`) for the counted simulations, at
every result relation `resultRelation` and the fact `True`: a counted simulation of `tail` at
`headroom` extends to every chain `code` of scalar setters on `target` followed by `tail`
(`ScalarSetChain`), under the same execution continuation and frame, along the setter routes
`setters` of the runtime header: an external setter by the scalar-setter layer that `runtime`
includes (`LocatedEntryRelation.countedFramedScalarSetRecursive`,
`.countedFramedUSizeSetRecursive`), a Clight1 setter by its body
(`.countedFramedScalarSetInternalRecursive`, `.countedFramedUSizeSetInternalRecursive`). Each
setter stores past the count word, so the counts carry over; no premise on `target` is needed,
since the scalar area of every object is writable at every related memory. It is
`ScalarSetChain.countedRecursiveWith` at the fact `True` and the further entry premise `True`.
-/
theorem ScalarSetChain.countedRecursive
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {target : FVarId}
    {tail code : Code .impure}
    {headroom : Nat}
    {root : Option LexicalRoot}
    (chain : ScalarSetChain target tail code)
    (tailRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom (fun _ => True) tail root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (fun _ => True) code root :=
  LocatedEntryRelation.countedOfTrueStep
    (ScalarSetChain.countedRecursiveWith includes environment setters littleEndian
      (fact := fun _ => True) (extra := fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) chain)
    tailRecursive

/--
A `let x := ctor info arguments; code` of a constructor with a field extends a simulation of
`ScalarSetChain.strip x code` under `CountsReady headroom`, `nextFact` and `extra` to one of the
`let` under `CountsReady headroom`, `fact` and `extra`, at every result relation and root, when the
constructor step takes `fact` to `nextFact` (`transport`) and carries `extra` over
(`extraTransport`), and the scalar and `size_t` sets keep `nextFact` (`scalarFact`, `usizeFact`)
and `extra` (`keepsStore`, `keepsPreserve`): `countedReferenceConstructorLetRecursiveWith` followed
by `ScalarSetChain.countedRecursiveWith`.
-/
theorem LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveWith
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {code : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31)
    {root : Option LexicalRoot}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (extraTransport :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
        sourceState.allocateConstructor info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value)
              laterMemory)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        nextFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        nextFact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (tailRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        (ScalarSetChain.strip declaration.fvarId code) [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration code) [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith
    constructorIncludes environment.checkedProgramInput environment.directContext_eq
    environment.functionNames objectSetHeader valueShape reference room
    (fun holds _ evaluation => transport holds evaluation) extraTransport
    (ScalarSetChain.countedRecursiveWith setterIncludes environment setters littleEndian
      keepsStore keepsPreserve scalarFact usizeFact
      (ScalarSetChain.strip_chain declaration.fvarId code) tailRecursive)

/--
`LocatedEntryRelation.referenceConstructorLetStripFramedRecursive` (`Heap/ScalarSet.lean`) for the
counted simulations, at every result relation `resultRelation` and the fact `True`: a
`let x := ctor info arguments; code` of a constructor with at least one field has a counted
simulation at `headroom` when the code after the front chain of scalar setters on `x`,
`ScalarSetChain.strip x code`, has one, for any runtime that includes the constructor and
scalar-setter layers and when the new object's count `1` has room for `headroom` (`room`): the
constructor step is `LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith`, and the
setters run along the routes `setters` of the runtime header (on
`ScalarSetChain.strip_chain x code`). It is `countedReferenceConstructorLetStripRecursiveWith` at
the facts and the further entry premise `True`, by `LocatedEntryRelation.countedOfTrueStep`.
-/
theorem LocatedEntryRelation.countedReferenceConstructorLetStripRecursive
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {code : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31)
    {root : Option LexicalRoot}
    (tailRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom (fun _ => True)
        (ScalarSetChain.strip declaration.fvarId code) root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (fun _ => True) (.let declaration code)
      root :=
  LocatedEntryRelation.countedOfTrueStep
    (LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveWith constructorIncludes
      setterIncludes environment objectSetHeader setters littleEndian valueShape reference room
      (fact := fun _ => True) (nextFact := fun _ => True) (extra := fun _ _ _ => True)
      (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial))
    tailRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
