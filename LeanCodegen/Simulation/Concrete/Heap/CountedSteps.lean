/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Heap.CountedCalls
import LeanCodegen.Simulation.Concrete.Heap.CountedSet
import LeanCodegen.Simulation.Concrete.Heap.CountedPap
import LeanCodegen.Simulation.Concrete.Heap.Unbox

/-!
# Counted steps of the certified body constructors

The counted forms (`CountedLocatedRecursiveWith`, `Heap/Run.lean`) of the steps of
`CalleeBodyReady.framedLocatedRecursive` (`Body/Callee.lean`) that had only a framed form, at every
result relation:

* `countedBoxedScalarLetRecursive`: a `let` of a value that lowers to `lean_box(index)` for an index
  below `2 ^ 31` (`Clight1.BoxedScalarValue index`), with an object-represented destination; the
  step is the edge `boxedScalarLetEdge`, a call that preserves every existing block followed by an
  assignment to the destination local, so the counts carry over (`CountsReady.preserveTarget`,
  `CountsReady.assign`);
* `countedErasedLetRecursive`: the erased case, at the index `0`;
* `countedNaturalLetRecursive`: a `let` of a natural literal below `UInt32.size` with an
  object-represented destination, by the edge `naturalLetEdge`, with the same count argument;
* `countedUnreachableRecursive`: `unreach type` at a returned source result, which no run of
  `unreach type` reaches (`Exec.unreachable_iff`).
* `countedScalarIfRecursive`: an optimized two-arm scalar `cases` lowered to a Clight `if`
  (`scalarIfSimulation`), from counted simulations of both arms;
* `ScalarSetChain.countedRecursive` and `countedReferenceConstructorLetStripRecursive`: a chain of
  scalar field stores after a reference constructor `let`, by the counted setter steps, and the
  constructor `let` followed by its chain.

With these steps:

* `CountedCallsRefine program runtime projectionIds P functions headroom calls`: every typed call
  of the relation `calls` keeps the caller's locals and is a `CountedClightCallRun` of the function
  `functions name` from `headroom` to `headroom`;
* `CountedCallsRefine.of_eq_none`: a call relation none of whose calls names a function of the
  function map satisfies it, and `CountedCallsRefine.of_none` for the map that maps no name;
* `CalleeBodyReady.countedReturnRecursive`: the counted form of
  `CalleeBodyReady.framedLocatedRecursive`. Every body with `CalleeBodyReady` has a counted
  simulation from `headroom` to every `finalHeadroom ≤ headroom` with `1 + headroom < 2 ^ 31` at
  the fact `True`, at the returned source results, when the call relation is `CountedCallsRefine`
  at `headroom`. The proof is an induction on the derivation with one counted step for each
  constructor (an extern call `let` is `countedCallLetRecursive_of_lowering` with the lowering
  `ExternCallLet.lowering_setup`); no floor is assumed on the counts of the caller's heap.

The knot of `Heap/CountedCalls.lean` closes the call premise for a module whose signatures are
certified bodies:

* `ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
  signatures`: every signature has cost `0` and a generated callee of `P` with a
  `CalleeBodyReadyAt … counted` body that `functions` maps its name to; `functions` maps no other
  declaration of `P` with a body; the typed primitive calls are `CountedCallsRefine` at every
  headroom with `HeadroomFits`;
* `ReadySignaturesAt.exists_of_callees`: a module with distinct names whose every declaration has
  a generated callee with a certified body has ready signatures;
* `ReadySignaturesAt.countedCallsRefine_of_countedCallsOn`: under such signatures, a call relation
  of closed calls that is `CountedCallsOn … headrooms` is `CountedCallsRefine` at every admitted
  headroom with room;
* `ReadySignaturesAt.countedBodiesOn`: the module has `CountedBodiesOn` at every headroom set, at
  headroom `0` alone when `counted = true`, by `CalleeBodyReadyAt.countedReturnRecursive` for each
  signature;
* `ReadySignaturesAt.countedCallsRefine`: the typed closed calls of `P` are `CountedCallsRefine` at
  every headroom with `HeadroomFits`, headroom `0` included and alone when `counted = true`, by
  the knot `CountedBodiesOn.countedCalls` at that headroom. No floor is assumed on the counts of
  the caller's heap.

All results are operational refinement statements (claim level (1)).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Correspondence
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.GeneratedMain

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
`LocatedRecursiveWith.boxedScalarLet` (`StraightLine.lean`) for the counted simulations, at every
result relation `resultRelation`: a `let` of a value that lowers to `lean_box(index)` for an index
below `2 ^ 31` (`Clight1.BoxedScalarValue index`), with an object-represented destination, extends a
counted simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of the
`let` at `headroom` and the fact `fact`, when every evaluation of the `let` from a state with
`fact`, followed by the write of `x`, reaches a state with `nextFact` (`transport`). The source step
keeps the heap; the target step calls the source-stage `lean_box(index)`, which preserves every
existing block, and assigns the result to the destination local, whose block holds no heap object,
so the counts carry over (`CountsReady.preserveTarget`, `CountsReady.assign`).
-/
theorem countedBoxedScalarLetRecursive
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
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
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
      (by rw [LeanCodegen.Runtime.State.write_heap])
      edge.execution.targetExecution.finalRelation.runtime
      edge.execution.targetExecution.destinationLookup
      edge.execution.targetExecution.assignment.assignResult
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved edge.child childCounts
      childHolds childTyped
      (rootExtension.trans edge.execution.targetExecution.allocationExtension) childFrame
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
`countedBoxedScalarLetRecursive` at the index `0` (`Clight1.BoxedScalarValue.of_erased`): an
erased `let` with an object-represented destination extends a counted simulation of its
continuation at `headroom` and `nextFact` to the `let` at `headroom` and `fact`, at every result
relation, when every evaluation of the `let` from a state with `fact`, followed by the write of
`x`, reaches a state with `nextFact` (`transport`).
-/
theorem countedErasedLetRecursive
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
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) :=
  countedBoxedScalarLetRecursive environment boxHeader literalRefinement (.of_erased valueShape)
    (by decide) objectType transport nextRecursive

/--
`LocatedRecursiveWith.naturalLet` (`StraightLine.lean`) for the counted simulations, at every result
relation `resultRelation`: a `let` of a natural literal below `UInt32.size` with an
object-represented destination extends a counted simulation of its continuation `next` at
`headroom` and the fact `nextFact` to one of the `let` at `headroom` and the fact `fact`, when
every evaluation of the `let` from a state with `fact`, followed by the write of `x`, reaches a
state with `nextFact` (`transport`). The source step keeps the state; the target step calls the
source-stage `lean_unsigned_to_nat`, which preserves every existing block, and assigns the result
to the destination local, so the counts carry over (`CountsReady.preserveTarget`,
`CountsReady.assign`).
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
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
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
      (by rw [LeanCodegen.Runtime.State.write_heap])
      edge.execution.targetExecution.finalRelation.runtime
      edge.execution.targetExecution.destinationLookup
      edge.execution.targetExecution.assignment.assignResult
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved edge.child childCounts
      childHolds childTyped
      (rootExtension.trans edge.execution.targetExecution.allocationExtension) childFrame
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
      (by simp [literalCallClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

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

/--
`LocatedRecursiveWith.scalarIf` (`Cases/If.lean`) for the counted simulations, at every result
relation `resultRelation`: a `cases` block on a discriminant of LCNF type `UInt8` whose alternatives
the emitter lowers to a C `if` (`caseAlternativesUseSwitch alternatives = false`) has a counted
simulation at `headroom` and `fact` when every arm emits no nested join point and has one at the
same headroom, fact and continuations (`scalarIfSimulation`). The dispatch enters the selected arm
at the same world, memory and source state, so `CountsReady headroom` and `fact` carry over.
-/
theorem countedScalarIfRecursive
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
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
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
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory sourceJoins sourceResult resultRelation headroom fact alt.getCode) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame execution
  obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
  exact scalarIfSimulation shape compatibility discriminantType armsJoins located sourceTyped
    execution fun alt mem _ armLocated armExecution =>
      armsRecursive alt mem reservedValid rootAvoids rootBelow localsUnreserved armLocated
        counts holds sourceTyped rootExtension rootFrame armExecution

end LocatedEntryRelation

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
since the scalar area of every object is writable at every related memory.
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
    (chain : ScalarSetChain target tail code)
    (tailRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom (fun _ => True) tail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (fun _ => True) code := by
  induction chain with
  | nil => exact tailRecursive
  | @scalarSet wordIndex offset valueId type next offsetFit aligned _ restRecursive =>
      cases setters with
      | external scalar _ =>
          exact
            LocatedEntryRelation.countedFramedScalarSetRecursive includes environment
              littleEndian (fun _ => scalar _) offsetFit aligned (fun _ _ => trivial)
              restRecursive
      | internal emittedProgram composites_eq certificate float =>
          by_cases integer :
              ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
                (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
                  ConstructorSetter.identifiers fieldType).isSome
          · exact
              LocatedEntryRelation.countedFramedScalarSetInternalRecursive environment
                emittedProgram composites_eq certificate littleEndian integer offsetFit aligned
                (fun _ _ => trivial) restRecursive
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
              LocatedEntryRelation.countedFramedScalarSetRecursive includes environment
                littleEndian
                (fun {fieldType} type_eq => by
                  obtain rfl :=
                    ScalarFieldType.supported_expr_injective
                      (type_eq.trans floatType_eq.symm)
                  exact float fieldType (Option.not_isSome_iff_eq_none.mp notInteger))
                offsetFit aligned (fun _ _ => trivial) restRecursive
  | usizeSet indexFit _ restRecursive =>
      cases setters with
      | external _ usize =>
          exact
            LocatedEntryRelation.countedFramedUSizeSetRecursive includes environment
              usize indexFit (fun _ _ => trivial) restRecursive
      | internal emittedProgram composites_eq certificate _ =>
          exact
            LocatedEntryRelation.countedFramedUSizeSetInternalRecursive environment
              emittedProgram composites_eq certificate indexFit (fun _ _ => trivial)
              restRecursive

/--
`LocatedEntryRelation.referenceConstructorLetStripFramedRecursive` (`Heap/ScalarSet.lean`) for the
counted simulations, at every result relation `resultRelation` and the fact `True`: a
`let x := ctor info arguments; code` of a constructor with at least one field has a counted
simulation at `headroom` when the code after the front chain of scalar setters on `x`,
`ScalarSetChain.strip x code`, has one, for any runtime that includes the constructor and
scalar-setter layers and when the new object's count `1` has room for `headroom` (`room`): the
constructor step is `LocatedEntryRelation.countedReferenceConstructorLetRecursive`, and the
setters run along the routes `setters` of the runtime header (`ScalarSetChain.countedRecursive` on
`ScalarSetChain.strip_chain x code`).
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
    (tailRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom (fun _ => True)
        (ScalarSetChain.strip declaration.fvarId code)) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (fun _ => True) (.let declaration code) :=
  LocatedEntryRelation.countedReferenceConstructorLetRecursive
    constructorIncludes environment.checkedProgramInput environment.directContext_eq
    environment.functionNames objectSetHeader valueShape reference room (fun _ _ => trivial)
    (ScalarSetChain.countedRecursive setterIncludes environment setters littleEndian
      (ScalarSetChain.strip_chain declaration.fvarId code) tailRecursive)

/--
`CountedCallsRefine program runtime projectionIds P functions headroom calls`: `CallsRefine` with
counts. Every typed call for the module `P` of the call relation `calls` (`typedCalls P calls`) of
a name that `functions` maps to the Clight function `function` keeps every local read of the
caller and is a `CountedClightCallRun` of `function` from `headroom` to `headroom` whose result
has the type of a declaration of `P` of that name (`ModuleResultTyped`). Names that `functions`
does not map impose nothing.
-/
def CountedCallsRefine
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (headroom : Nat)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  ∀ name arguments state finalState result,
    typedCalls P calls name arguments state finalState result →
      ∀ function, functions name = some function →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRun program runtime projectionIds function (ModuleResultTyped P name)
            headroom headroom arguments state finalState result

/-- A call relation none of whose calls names a function of `functions` is `CountedCallsRefine`
over `functions` at every headroom. -/
theorem CountedCallsRefine.of_eq_none {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (unmapped : ∀ name arguments state finalState result,
      calls name arguments state finalState result → functions name = none) :
    CountedCallsRefine program runtime projectionIds P functions headroom calls := by
  intro name arguments state finalState result call function mapped
  rw [unmapped name arguments state finalState result call.2] at mapped
  cases mapped

/-- Every call relation is `CountedCallsRefine` over the function map that maps no name
(`CountedCallsRefine.of_eq_none`). -/
theorem CountedCallsRefine.of_none {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop} :
    CountedCallsRefine program runtime projectionIds P (fun _ => none) headroom calls :=
  CountedCallsRefine.of_eq_none fun _ _ _ _ _ _ => rfl

namespace CalleeBodyReadyAt

/--
**The counted simulation of a certified body to its return.**

`framedLocatedRecursive` (`Body/Callee.lean`) with counts: let `callee` be a generated function of
the module `P` in the checked program `program` assembled from `certified` (`checkedProgramInput`),
emitted in the context of the function section `resolved` (`baseContext_eq`). For every call
relation `R` contained in the closed calls of `P` over `primitives` whose typed calls are counted
runs from `headroom` to `headroom` (`CountedCallsRefine P functions headroom R`), where a new
object's count `1` has room for `headroom` (`room`), every body `code` certified by
`CalleeBodyReadyAt … counted` whose returns have the representation of `returnType`, at headroom `0`
when `counted = true` (`atZero`), has a counted simulation in `callee.lowered` from `headroom` to
every final headroom `finalHeadroom ≤ headroom` at the fact `True`, whose result relation keeps the
counts (`CountedReturnRecursive`), over the primitives with calls `R`, for every returned source
result, at every function and execution continuation, entry locals, root world, `reserved` blocks,
root memory and join environment. The steps are the counted forms of the steps of
`framedLocatedRecursive`; `unreach` has no run to a returned result (`countedUnreachableRecursive`);
a nonpersistent increment, which only `counted = true` admits, is the counted step at headroom `0`
(`countedIncRecursive_zero`), where a count without room saturates to `RefCount.stuck`; a partial
application, which only `counted = true` admits, is the counted step that writes the fresh
closure's count `1` (`countedPapLetRecursive`).
-/
theorem countedReturnRecursive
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    (refined : CountedCallsRefine program runtime projectionIds P functions headroom R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    {code : Code .impure}
    (ready :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    CountedReturnRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      headroom finalHeadroom (fun _ => True) code := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId returnsReady.returned le
  | unreachable type _ =>
      exact LocatedEntryRelation.countedUnreachableRecursive type
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedErasedLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement valueShape objectType (fun _ _ => trivial)
          (nextRecursive returnsReady.letDecl_next)
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
          (fun _ _ => trivial) (nextRecursive returnsReady.letDecl_next)
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
          literalRefinement valueShape range objectType (fun _ _ => trivial)
          (nextRecursive returnsReady.letDecl_next)
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral (fun _ _ => trivial)
          (nextRecursive returnsReady.letDecl_next)
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape _ nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxLetRecursive (certified := certified)
          (primitives := { primitives with call := R }) includes scalarBoxHeader
          checkedProgramInput callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape room
          (fun _ _ => trivial) (nextRecursive returnsReady.letDecl_next)
  | constructor includes setterHeader valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.countedReferenceConstructorLetRecursive
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference room (fun _ _ => trivial) (nextRecursive returnsReady.letDecl_next)
  | @constructorSetters declaration next _ _ includes setterIncludes setterHeader setters
      littleEndian valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.countedReferenceConstructorLetStripRecursive
          (certified := certified) (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes setterIncludes
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ setterHeader setters
          littleEndian valueShape reference room
          (nextRecursive
            ((ScalarSetChain.strip_chain declaration.fvarId next).codeReady_tail
              returnsReady.letDecl_next))
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursive
          (primitives := { primitives with call := R }) certificate composites_eq
          callee.functionNames compatibility valueShape objectType (fun _ _ _ => trivial)
          (nextRecursive returnsReady.letDecl_next)
  | unboxUInt32 projectionIds_eq certificate boxingRefinement valueShape declarationType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxUInt32LetRecursive
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ valueShape declarationType
          (fun _ => trivial) (nextRecursive returnsReady.letDecl_next)
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursive call notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                run.mono (CallResultType.of_checkModule resultType _) (Nat.le_refl _)
                  (Nat.le_refl _)⟩)
          (fun _ _ _ => trivial) (nextRecursive returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursive_of_lowering call.toCallLetTarget notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                run.mono
                  (fun _ =>
                    CallResultType.of_checkExtern resultType externCalls
                      (closed _ _ _ _ _ called))
                  (Nat.le_refl _) (Nat.le_refl _)⟩)
          (fun _ _ _ => trivial) (nextRecursive returnsReady.letDecl_next)
  | persistentInc _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentIncRecursive
          (nextRecursive returnsReady.increment_next)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          (nextRecursive returnsReady.decrement_next)
  | scalarIf discriminantType route armsReady armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfRecursive compatibility
          discriminantType route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member =>
            armsRecursive alternative member (returnsReady.alternative member))
  | scalarSwitch route discriminantLookup uint8 armsReady armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarSwitchRecursive route
          discriminantLookup uint8
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member armContinuation armReturn => by
            have arm :=
              armsRecursive alternative member (executionContinuation := armContinuation)
                (returnsReady.alternative member)
            unfold CountedReturnRecursive at arm
            rw [armReturn] at arm
            exact arm)
  | inc counted_eq includes header small _ nextRecursive =>
      obtain rfl := atZero counted_eq
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact
        LocatedEntryRelation.countedIncRecursive_zero (certified := certified) includes
          checkedProgramInput header directTarget callee.functionNames small
          (fun _ _ _ => trivial) (nextRecursive returnsReady.increment_next)
  | pap _ includes header allocationAbsent setterAbsent papCallee partialApply valueShape
      objectResult erasedBox _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPapLetRecursive
          (primitives := { primitives with call := R })
          ⟨checkedProgramInput, includes, header, compatibility, allocationAbsent, setterAbsent⟩
          papCallee partialApply valueShape objectResult
          (fun member =>
            let ⟨boxHeader⟩ := erasedBox member
            ⟨boxHeader,
              callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
                boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
                boxHeader.boxIdentifier_eq⟩)
          room
          (fun _ _ => trivial) (nextRecursive returnsReady.letDecl_next)
  | groundRead member => cases member
  | onceRead member => cases member

end CalleeBodyReadyAt

namespace CalleeBodyReady

/--
**The counted simulation of a certified body to its return.**

`CalleeBodyReadyAt.countedReturnRecursive` at `counted = false`: `framedLocatedRecursive`
(`Body/Callee.lean`) with counts: let `callee` be a generated function of
the module `P` in the checked program `program` assembled from `certified`
(`checkedProgramInput`), emitted in the context of the function section `resolved`
(`baseContext_eq`). For every call relation `R` contained in the closed calls of `P` over
`primitives` whose typed calls are counted runs from `headroom` to `headroom`
(`CountedCallsRefine P functions headroom R`), where a new object's count `1` has room for
`headroom` (`room`), every body `code` certified by `CalleeBodyReady` whose returns have the
representation of `returnType` has a counted simulation in `callee.lowered` from `headroom` to
every final headroom `finalHeadroom ≤ headroom` at the fact `True`, whose result relation keeps
the counts (`CountedReturnRecursive`), over the primitives with calls `R`, for every returned
source result, at every function and execution continuation, entry locals, root world, `reserved`
blocks, root memory and join environment. The steps are the counted forms of the steps of
`framedLocatedRecursive`; `unreach` has no run to a returned result
(`countedUnreachableRecursive`).
-/
theorem countedReturnRecursive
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    (refined : CountedCallsRefine program runtime projectionIds P functions headroom R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {code : Code .impure}
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    CountedReturnRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      headroom finalHeadroom (fun _ => True) code :=
  CalleeBodyReadyAt.countedReturnRecursive checkedProgramInput baseContext_eq closed refined room le
    (fun counted_eq => absurd counted_eq Bool.false_ne_true) ready returnsReady

end CalleeBodyReady

/--
`ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
signatures`: the signatures `signatures` of the module `P` are generated callees with certified
bodies at cost `0`, and the other calls that `functions` maps are counted runs:

* the program is the one assembled from `certified` (`checkedProgramInput`);
* every signature has cost `0` (`cost_eq`); its callee's declaration is a declaration of `P` with
  its name (`member`, `name_eq`) and every declaration of `P` with that name
  (`declaration_eq`); `functions` maps its name to the callee's lowered function
  (`functionLookup`); the callee is emitted in the context of the function section of `certified`
  (`baseContext_eq`) and its body is certified (`ready`, `CalleeBodyReadyAt … counted`);
* no primitive call answers the name of a signature (`primitive`), and `functions` maps no
  declaration of `P` with a body and no signature (`unmapped`);
* the typed calls of `primitives.call` are `CountedCallsRefine` at every headroom with
  `HeadroomFits` (`primitiveRuns`).

A definition of the interface, no claim level.
-/
structure ReadySignaturesAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (counted : Bool) (signatures : Name → Option (CallSignature program runtime)) : Prop where
  /-- The program is the one assembled from `certified`. -/
  checkedProgramInput : program.input = certified.program
  /-- Every signature has cost `0`. -/
  cost_eq : ∀ {name signature}, signatures name = some signature → signature.cost = 0
  /-- The callee's declaration of a signature is a declaration of `P`. -/
  member :
    ∀ {name signature}, signatures name = some signature → signature.callee.declaration ∈ P
  /-- The callee's declaration of a signature has the signature's name. -/
  name_eq :
    ∀ {name signature}, signatures name = some signature →
      signature.callee.declaration.name = name
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- `functions` maps the name of a signature to its callee's lowered function. -/
  functionLookup :
    ∀ {name signature}, signatures name = some signature →
      functions name = some signature.callee.lowered.function
  /-- The callee of a signature is emitted in the context of the function section. -/
  baseContext_eq :
    ∀ {name signature}, signatures name = some signature →
      signature.callee.baseContext = resolved.context runtimeBoundary
  /-- The body of the callee of a signature is certified. -/
  ready :
    ∀ {name signature}, signatures name = some signature →
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions
        signature.callee counted [] signature.callee.code
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- `functions` maps no declaration of `P` with a body and no signature. -/
  unmapped :
    ∀ d ∈ P, ∀ body, d.value = .code body → signatures d.name = none → functions d.name = none
  /-- The typed primitive calls are counted runs at every headroom with room. -/
  primitiveRuns :
    ∀ headroom, HeadroomFits headroom →
      CountedCallsRefine program runtime projectionIds P functions headroom primitives.call

namespace ReadySignaturesAt

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} {signatures : Name → Option (CallSignature program runtime)}

/--
**A module whose declarations have certified callees has ready signatures.**

Let the program be assembled from `certified` (`checkedProgramInput`), and let every declaration
`d` of the module `P`, whose names are distinct (`nodup`), have a generated callee of `d` emitted
in the context of the function section, whose lowered function `functions` maps the name of `d`
to and whose body is `CalleeBodyReadyAt … counted` (`callees`). Let no primitive call answer the
name of a declaration of `P` (`primitive`), and let the typed primitive calls be
`CountedCallsRefine` at every headroom with `HeadroomFits` (`primitiveRuns`). Then the signatures
that map the name of each declaration of `P` to a callee of it at cost `0`, and no other name, are
ready (`ReadySignaturesAt … counted`). No claim level: the interface holds.
-/
theorem exists_of_callees
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] callee.code)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      ∀ headroom, HeadroomFits headroom →
        CountedCallsRefine program runtime projectionIds P functions headroom primitives.call) :
    ∃ signatures,
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures := by
  classical
  have choice := fun d (mem : d ∈ P) => Classical.choose_spec (callees d mem)
  obtain ⟨signatures, signatures_eq⟩ :
      ∃ signatures : Name → Option (CallSignature program runtime), ∀ name,
        signatures name =
          if named : ∃ d, d ∈ P ∧ d.name = name then
            some ⟨Classical.choose (callees _ (Classical.choose_spec named).1), 0⟩
          else none :=
    ⟨_, fun _ => rfl⟩
  have signature_eq : ∀ {name signature}, signatures name = some signature →
      ∃ (d : Decl .impure) (mem : d ∈ P), d.name = name ∧
        signature = ⟨Classical.choose (callees d mem), 0⟩ := by
    intro name signature some_eq
    rw [signatures_eq] at some_eq
    split at some_eq
    · next named =>
        exact ⟨Classical.choose named, (Classical.choose_spec named).1,
          (Classical.choose_spec named).2, (Option.some.inj some_eq).symm⟩
    · cases some_eq
  refine ⟨signatures,
    { checkedProgramInput := checkedProgramInput
      cost_eq := ?_
      member := ?_
      name_eq := ?_
      declaration_eq := ?_
      functionLookup := ?_
      baseContext_eq := ?_
      ready := ?_
      primitive := ?_
      unmapped := ?_
      primitiveRuns := primitiveRuns }⟩
  · intro name signature some_eq
    obtain ⟨d, mem, -, rfl⟩ := signature_eq some_eq
    rfl
  · intro name signature some_eq
    obtain ⟨d, mem, -, rfl⟩ := signature_eq some_eq
    dsimp only
    rw [(choice d mem).1]
    exact mem
  · intro name signature some_eq
    obtain ⟨d, mem, rfl, rfl⟩ := signature_eq some_eq
    dsimp only
    rw [(choice d mem).1]
  · intro name signature some_eq other otherMem named
    obtain ⟨d, mem, rfl, rfl⟩ := signature_eq some_eq
    dsimp only
    rw [(choice d mem).1]
    exact Source.eq_of_mem_of_name_eq nodup otherMem mem named
  · intro name signature some_eq
    obtain ⟨d, mem, rfl, rfl⟩ := signature_eq some_eq
    exact (choice d mem).2.2.1
  · intro name signature some_eq
    obtain ⟨d, mem, -, rfl⟩ := signature_eq some_eq
    exact (choice d mem).2.1
  · intro name signature some_eq
    obtain ⟨d, mem, -, rfl⟩ := signature_eq some_eq
    exact (choice d mem).2.2.2
  · intro name arguments state finalState result call
    rw [signatures_eq, dite_eq_right]
    rintro ⟨d, mem, named⟩
    exact primitive name arguments state finalState result call d mem named
  · intro d mem _ _ none_eq
    rw [signatures_eq, dite_eq_left ⟨d, mem, rfl⟩] at none_eq
    cases none_eq

/--
**Counted calls at the signatures give `CountedCallsRefine` (claim level 1).**

For ready signatures (`ReadySignaturesAt`) and a call relation `R` of closed calls of `P` over
`primitives.call` that is `CountedCallsOn … headrooms signatures`, the typed calls of `R` are
`CountedCallsRefine` at every headroom of `headrooms` with `HeadroomFits headroom`: a call of the
name of a signature is a counted run of its callee from `headroom + 0` to `headroom`; another call
that `functions` maps is a primitive call (`Source.closedCall_cases`, `unmapped`), a counted run by
`primitiveRuns`.
-/
theorem countedCallsRefine_of_countedCallsOn
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headrooms : Nat → Prop}
    (calls :
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
        signatures)
    {headroom : Nat} (admitted : headrooms headroom) (fits : HeadroomFits headroom) :
    CountedCallsRefine program runtime projectionIds P functions headroom R := by
  intro name arguments state finalState result typedCall function lookup
  obtain ⟨typed, call⟩ := typedCall
  cases signature_eq : signatures name with
  | some signature =>
      have cost := readies.cost_eq signature_eq
      obtain ⟨reads, runs⟩ :=
        calls signature_eq (typed _ (readies.member signature_eq) (readies.name_eq signature_eq))
          call
      rw [readies.functionLookup signature_eq] at lookup
      cases lookup
      have run := runs headroom admitted (by rw [cost, Nat.add_zero]; exact fits)
      rw [cost, Nat.add_zero] at run
      exact
        ⟨reads,
          run.mono
            (fun typedResult _ =>
              ⟨_, readies.member signature_eq, readies.name_eq signature_eq, typedResult⟩)
            (Nat.le_refl _) (Nat.le_refl _)⟩
  | none =>
      rcases Source.closedCall_cases (closed _ _ _ _ _ call) with
        primitive | ⟨d, member, rfl, body, value, _⟩
      · exact readies.primitiveRuns headroom fits _ _ _ _ _ ⟨typed, primitive⟩ function lookup
      · rw [readies.unmapped d member body value signature_eq] at lookup
        cases lookup

/--
**A module with ready signatures has counted bodies (claim level 1).**

For ready signatures (`ReadySignaturesAt … counted`), the module `P` over `primitives` has counted
bodies at every headroom set `headrooms` for `signatures` (`CountedBodiesOn`), whose headrooms
are `0` when `counted = true` (`atZero`): under a call relation `R` of closed calls that is
`CountedCallsOn … headrooms`, its typed calls are `CountedCallsRefine` at every admitted headroom
with room (`countedCallsRefine_of_countedCallsOn`), so the certified body of each signature has a
counted simulation from that headroom to itself (`CalleeBodyReadyAt.countedReturnRecursive`), a
`CountedBodyOn` (`CountedBodyOn.of_countedReturnRecursive`).
-/
theorem countedBodiesOn
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (headrooms : Nat → Prop)
    (atZero : counted = true → ∀ headroom, headrooms headroom → headroom = 0) :
    CountedBodiesOn program runtime projectionIds primitives P headrooms signatures where
  declaration_eq := readies.declaration_eq
  primitive := readies.primitive
  body R closed calls _ signature signature_eq :=
    CountedBodyOn.of_countedReturnRecursive fun _ _ headroom admitted fits _ _ _ _ _ => by
      rw [readies.cost_eq signature_eq, Nat.add_zero] at fits ⊢
      exact
        CalleeBodyReadyAt.countedReturnRecursive readies.checkedProgramInput
          (readies.baseContext_eq signature_eq) closed
          (readies.countedCallsRefine_of_countedCallsOn closed calls admitted fits) fits
          (Nat.le_refl _) (fun counted_eq => atZero counted_eq headroom admitted)
          (readies.ready signature_eq) signature.callee.returnTypesReady

/--
**The closed calls of a module with ready signatures refine with counts (claim level 1).**

For ready signatures (`ReadySignaturesAt … counted`), the typed closed calls of `P` over
`primitives.call` (`Source.closedCall`) are `CountedCallsRefine` at every headroom with
`HeadroomFits headroom`, headroom `0` included, and at headroom `0` when `counted = true`
(`atZero`): the knot `CountedBodiesOn.countedCalls` (by `Source.closedCall_induction`)
on `countedBodiesOn` at the single headroom `headroom`, then
`countedCallsRefine_of_countedCallsOn`. No floor is assumed on the counts of the caller's heap: at
headroom `0` the entry asks `CountsReady 0`, where a full count saturates to `RefCount.stuck`.
-/
theorem countedCallsRefine
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefine program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  readies.countedCallsRefine_of_countedCallsOn (fun _ _ _ _ _ call => call)
    (readies.countedBodiesOn (· = headroom) fun counted_eq _ admitted =>
      admitted.trans (atZero counted_eq)).countedCalls rfl fits

end ReadySignaturesAt

end LeanCodegen.CompCert.V318.Concrete.Runtime
