/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ResetHeldSteps

/-!
# The code before the reuse switch of a reset block, at a further entry premise

The code of `ResetHeldReady` (calls, boxes, releases, `inc`s, field projections, scalar literals,
scalar sets, constructors, `Nat` literals and tagged boxes before the reuse switch of a reset
block) as one step, built from the steps of `CertiLean.Simulation.Concrete.Heap.ResetHeldSteps`.

* `LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith`: the code extends a counted
  simulation of the reuse switch at `ResetReuseEntryHeldCells` of the owned locals after it, a
  fact `keep` and a further entry premise `extra` to one of the code at the owned locals before
  it where the locals known counted are counted, when `extra` survives every step.
* `LocatedEntryRelation.countedResetHeldCellsKeptRecursive`: its case of the entry premise `True`.
* `LocatedEntryRelation.countedResetHeldCellsRecursive`: its case of the fact `True`.
* `LocatedEntryRelation.countedResetHeldCountedRecursive`: the case of no open enclosing cell.

It holds for every program, runtime, context, frame, list of locals, list of indices, size, token,
flag, set of signatures and state.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- A located simulation under the entry premises `CountsReady headroom`, `fact` and `extra`
is one under `CountsReady headroom` and every stronger fact `stronger` and entry premise
`strongerExtra` (`implies`, `extraImplies`; `extraImplies` is found by `assumption` when the two
entry premises are the same). -/
private theorem entryFact_imp {headroom : Nat} {fact stronger : CertiLean.Runtime.State → Prop}
    {extra strongerExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {code : Code .impure} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (implies : ∀ state, stronger state → fact state)
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        code clightTail root
        (entryPremises := [CountsReady headroom, fun _ state _ => fact state, extra]))
    (extraImplies : ∀ allocation state memory, strongerExtra allocation state memory →
      extra allocation state memory := by intros; assumption) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      code clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ state _ => stronger state, strongerExtra]) := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds holdsExtra
  exact recursive valid avoids below unreserved located counts (implies _ holds)
    (extraImplies _ _ _ holdsExtra)

/-- **Calls, boxes, releases, `inc`s, field projections, scalar literals, scalar sets and
constructors before the reuse switch of a reset block, at open enclosing reuse cells, keeping a
fact and an entry premise.** `LocatedEntryRelation.countedResetHeldCellsKeptRecursive` with a
further entry premise `extra` beside `CountsReady` and the fact, on the simulation of the reuse
switch `inner` and on the one of `code`, when `extra` holds on every entry once some name has a
signature (`extraCalls`) and survives the steps: an `inc` (`KeepsIncrementZero`), a release
(`KeepsDecrement`, `KeepsRelease`, `KeepsPreserveTarget`), a `let` assigned into a local block
(`KeepsLetAssign`: a boxed scalar, scalar literal, field projection or `Nat` literal `let`), a
scalar or machine-word set (`KeepsScalarStoreExtend`), the allocation of a constructor object
(`extraConstructor`, given that the step keeps the scalar heap relation when the constructor has no
machine-word field and under 8 scalar bytes) and a tagged box (`extraBox`, given that the box keeps
the source state, the further transport of
`LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursiveWith` at every header, `let` and
boxed local). The steps are the With forms of the steps of the kept form. -/
theorem LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith
    {functionDeclaration : Decl .impure}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {masked : List FVarId} {indices : List Nat} {inner : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {cells : List CertiLean.Runtime.Address}
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (projection_eq : projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    {headroom cost : Nat} {known held held' : List FVarId} {code : Code .impure}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function signatures
        token flag (masked ++ guarded) inner known held code held' cost)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (calls : ∀ name, signatures name ≠ none → cells = [] ∧ ∀ state, keep state)
    (laws : ∀ name, signatures name ≠ none → ∃ base : Runtime.Primitives,
      CoveredCallRuns program runtime projectionIds base signatures ∧
        ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
          ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
          primitives.call name values state finalState result →
            CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraCalls : ∀ name, signatures name ≠ none → ∀ allocation state memory,
      extra allocation state memory)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (extraLetAssign : KeepsLetAssign extra) (extraStore : KeepsScalarStoreExtend extra)
    (extraConstructor :
      ∀ {info : CtorInfo} {localId : FVarId} {allocation laterAllocation : BlockAllocation}
        {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value},
        sourceState.allocateConstructor info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          (info.usize = 0 → info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState localId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState localId value) laterMemory)
    (extraBox :
      ∀ {scalarBoxHeader :
          ∀ type : Correspondence.ScalarBoxingType,
            Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
              LP64ClightContext.context runtimeHeader type}
        {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
        {type : Correspondence.ScalarBoxingType} {loweringState : ToClight.State}
        {entryContinuation continuation :
          ClightSemantics.Continuation
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {locals :
          ClightSemantics.LocalEnvironment
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {targetTemps :
          ClightSemantics.TempEnvironment
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState evaluatedState : CertiLean.Runtime.State}
        {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
        {fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
            (ScalarBoxing.boxClightResult LP64ClightContext.context type)}
        {sourceInput value : CertiLean.Runtime.Value}
        {read :
          AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend runtime)
            directContext loweringState locals targetTemps allocation targetMemory valueId
            sourceInput},
        LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend runtime) projectionIds
            directContext lowered.function lowered.stringTable entryContinuation loweringState
            locals targetTemps allocation targetMemory sourceJoins sourceState
            (.let declaration next) clightTail root →
          ∀ execution :
            ScalarBoxingExecution runtime program primitives type (scalarBoxHeader type)
              projectionIds lowered.function continuation locals targetTemps allocation sourceState
              evaluatedState targetMemory destination fresh valueId sourceInput value read,
            evaluatedState = sourceState →
            extra allocation sourceState targetMemory →
              extra execution.targetExecution.runtimeOutcome.laterAllocation
                (evaluatedState.write declaration.fvarId value)
                execution.targetExecution.finalMemory)
    (innerRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        inner clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame
            held' masked indices size token flag cells state ∧ keep state, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      (entryPremises :=
        [CountsReady (headroom + cost), fun _ state _ => (ResetReuseEntryHeldCells directContext
          frame held masked indices size token flag cells state ∧ keep state) ∧
          ∀ id ∈ known, state.CountedAt id, extra]) := by
  induction steps with
  | done => exact entryFact_imp (fun _ holds => holds.1) innerRecursive
  | @call _ held consumed kept held' declaration code signature ids cost callLet signature_eq
      arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed
      notTail tokenFresh flagFresh maskedFresh _ restRecursive =>
      have signed : signatures callLet.name ≠ none := by
        rw [signature_eq]; exact Option.some_ne_none _
      obtain ⟨rfl, always⟩ := calls callLet.name signed
      have extraAlways := extraCalls callLet.name signed
      obtain ⟨base, runs, images⟩ := laws callLet.name signed
      rw [show headroom + (signature.cost + cost) = headroom + cost + signature.cost by omega]
      have plain := LocatedEntryRelation.countedHeldCallLetRecursive runs images around callLet
        signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
        resultBoxed notTail tokenFresh flagFresh
        (fun other member => maskedFresh other (List.mem_append_left _ member))
        (headroom := headroom + cost) (by omega)
        (LocatedRecursiveWith.withTrue_iff.mp
          (entryFact_imp
            (fun state holds => ⟨⟨holds, always state⟩, fun _ member =>
              absurd member List.not_mem_nil⟩)
            (restRecursive (by omega) innerRecursive) (extraImplies := fun _ _ _ _ =>
              extraAlways _ _ _)))
      exact entryFact_imp (fun _ holds => holds.1.1) (LocatedRecursiveWith.withTrue_iff.mpr plain)
        (extraImplies := fun _ _ _ _ => trivial)
  | boxedScalar valueShape fit objectType fresh tokenFresh flagFresh maskedFresh _
      restRecursive =>
      exact entryFact_imp (fun _ holds => holds.1) <|
        LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
        environment boxHeader literalRefinement valueShape fit objectType
        (fun holds evaluation => by
          obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
          exact ⟨holds.1.writeOwned fresh
              (fun other member => maskedFresh other (List.mem_append_left _ member)) tokenFresh
              flagFresh (by nofun) (fun same _ => by cases same),
            keepWrite holds.2 fun other member =>
              maskedFresh other (List.mem_append_right _ member)⟩)
        (fun located edge kept =>
          extraLetAssign located.entry.invariant.state.runtime
            edge.child.entry.invariant.state.runtime (CertiLean.Runtime.State.write_heap _ _ _)
            edge.execution.targetExecution.allocationExtension
            edge.execution.targetExecution.callPreservation
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult kept)
        (entryFact_imp (fun _ holds => ⟨holds, fun _ member => absurd member List.not_mem_nil⟩)
          (restRecursive bounded innerRecursive))
  | dec reorder _ restRecursive =>
      exact entryFact_imp (fun _ holds => holds.1) <|
        LocatedEntryRelation.countedHeldDecCellsKeptRecursiveWith includes decrementRefinement
        checkedProgramInput decrementHeader functionNames reorder named keepHeap extraDecrement
        extraRelease extraPreserve
        (entryFact_imp (fun _ holds => ⟨holds, fun _ member => absurd member List.not_mem_nil⟩)
          (restRecursive bounded innerRecursive))
  | @inc _ held held' objectId count check code cost member small _ restRecursive =>
      rw [show headroom + (count + cost) = headroom + cost + count by omega]
      exact entryFact_imp (fun _ holds => holds.1) <|
        LocatedEntryRelation.countedHeldIncCellsKeptRecursiveWith (certified := certified)
        includes checkedProgramInput incrementHeader directTarget functionNames small named
        keepHeap (fun holds => ⟨⟨holds.1, Or.inl member⟩, holds.2⟩) extraIncrement
        (entryFact_imp (fun _ holds => ⟨holds, fun _ member => absurd member List.not_mem_nil⟩)
          (restRecursive (by omega) innerRecursive))
  | @projectionInc _ held held' declaration index holder count check code cost valueShape
      objectType member fresh tokenFresh flagFresh maskedFresh small _ restRecursive =>
      subst projection_eq
      rw [show headroom + (count + cost) = headroom + cost + count by omega]
      exact entryFact_imp (fun _ holds => holds.1) <|
        LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursiveWith includes
        checkedProgramInput incrementHeader directTarget certificate composites_eq functionNames
        compatibility valueShape objectType member fresh
        (fun other member => maskedFresh other (List.mem_append_left _ member)) tokenFresh
        flagFresh small named
        (fun other member => maskedFresh other (List.mem_append_right _ member)) keepWrite
        keepHeap extraLetAssign extraIncrement
        (entryFact_imp (fun _ holds => ⟨holds, fun _ member => absurd member List.not_mem_nil⟩)
          (restRecursive (by omega) innerRecursive))
  | scalarLiteral valueShape isScalar fresh tokenFresh flagFresh maskedFresh _ restRecursive =>
      exact LocatedEntryRelation.countedScalarLiteralLetRecursiveWith (certified := certified)
        ⟨environment.directContext_eq⟩ literalRefinement valueShape isScalar
        (fun holds evaluation => by
          obtain ⟨rfl, unheaped⟩ :=
            scalarLiteralLet_unheaped literalRefinement valueShape isScalar evaluation
          exact ⟨⟨holds.1.1.writeFresh fresh
              (fun other member => maskedFresh other (List.mem_append_left _ member)) tokenFresh
              flagFresh,
            keepWrite holds.1.2 fun other member =>
              maskedFresh other (List.mem_append_right _ member)⟩,
            fun id member => (holds.2 id member).write
              (CertiLean.Runtime.State.CountedAt.write_unheaped unheaped)⟩)
        (fun located edge kept =>
          extraLetAssign located.entry.invariant.state.runtime
            edge.child.entry.invariant.state.runtime (CertiLean.Runtime.State.write_heap _ _ _)
            (BlockAllocation.Extends.refl _) (Memory.State.PreservesExistingBlocks.refl _)
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment kept)
        (restRecursive bounded innerRecursive)
  | scalarSet _ counted offsetFit aligned _ restRecursive =>
      exact setters.countedScalarSetRecursiveStore (certified := certified) setterIncludes
        environment littleEndian offsetFit aligned
        (fun holds step => ⟨⟨holds.1.1.scalarSet step, keepScalar holds.1.2 step⟩,
          fun id member => (holds.2 id member).keep step.keepsCounted⟩)
        (fun holds => holds.2 _ counted) extraStore
        (restRecursive bounded innerRecursive)
  | usizeSet _ counted indexFit _ restRecursive =>
      exact setters.countedUSizeSetRecursiveStore (certified := certified) setterIncludes
        environment indexFit
        (fun holds step => ⟨⟨holds.1.1.usizeSet step, keepUSize holds.1.2 step⟩,
          fun id member => (holds.2 id member).keep step.keepsCounted⟩)
        (fun holds => holds.2 _ counted) extraStore
        (restRecursive bounded innerRecursive)
  | @constructor _ held _ kept _ declaration _ _ _ _ valueShape arguments_eq reference objectTypes
      reorder fresh tokenFresh flagFresh maskedFresh _ restRecursive =>
      exact entryFact_imp (fun _ holds => holds.1) <|
        countedReferenceConstructorLetRecursiveScalar constructorIncludes checkedProgramInput
          environment.directContext_eq functionNames objectSetHeader valueShape reference bounded
          (fact := fun state => ResetReuseEntryHeldCells directContext frame held masked indices
            size token flag cells state ∧ keep state)
          (nextFact := fun state => ResetReuseEntryHeldCells directContext frame
            (declaration.fvarId :: kept) masked indices size token flag cells state ∧ keep state)
          (fun holds typed evaluation => by
            have away := holds.1.constructorAway valueShape reference evaluation
            exact ⟨ResetReuseEntryHeldCells.constructorLet valueShape arguments_eq reference
                objectTypes reorder (fun _ member => member) id fresh
                (fun other member => maskedFresh other (List.mem_append_left _ member))
                tokenFresh flagFresh named holds.1 typed evaluation,
              keepWrite (keepHeap holds.2 away.1 away.2.1) fun other member =>
                maskedFresh other (List.mem_append_right _ member)⟩)
          extraConstructor
          (entryFact_imp (fun _ holds => ⟨holds, fun _ member => absurd member List.not_mem_nil⟩)
            (restRecursive bounded innerRecursive))
  | natural valueShape range objectType literalHeader fresh tokenFresh flagFresh maskedFresh _
      restRecursive =>
      exact entryFact_imp (fun _ holds => holds.1) <|
        LocatedEntryRelation.countedHeldNaturalCellsKeptRecursiveWith environment literalHeader
        literalRefinement valueShape range objectType fresh
        (fun other member => maskedFresh other (List.mem_append_left _ member)) tokenFresh
        flagFresh (fun other member => maskedFresh other (List.mem_append_right _ member))
        keepWrite
        (fun located edge kept =>
          extraLetAssign located.entry.invariant.state.runtime
            edge.child.entry.invariant.state.runtime (CertiLean.Runtime.State.write_heap _ _ _)
            edge.execution.targetExecution.allocationExtension
            edge.execution.targetExecution.callPreservation
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult kept)
        (entryFact_imp (fun _ holds => ⟨holds, fun _ member => absurd member List.not_mem_nil⟩)
          (restRecursive bounded innerRecursive))
  | taggedBox facts valueShape tagged fresh tokenFresh flagFresh maskedFresh _ restRecursive =>
      exact entryFact_imp (fun _ holds => holds.1) <|
        LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursiveWith (certified := certified)
        facts.includes facts.header checkedProgramInput functionNames facts.boxing littleEndian
        valueShape tagged fresh
        (fun other member => maskedFresh other (List.mem_append_left _ member)) tokenFresh
        flagFresh (fun other member => maskedFresh other (List.mem_append_right _ member))
        keepWrite bounded extraBox
        (entryFact_imp (fun _ holds => ⟨holds, fun _ member => absurd member List.not_mem_nil⟩)
          (restRecursive bounded innerRecursive))

/-- **Calls, boxes, releases, `inc`s, field projections, scalar literals, scalar sets and
constructors before the reuse switch of a reset block, at open enclosing reuse cells, keeping a
fact.** The code `code` of
`ResetHeldReady … signatures token flag (masked ++ guarded) inner known held code held' cost`
extends a counted simulation of the reuse switch `inner` from `headroom` at
`ResetReuseEntryHeldCells` of the owned locals `held'` and the open cells `cells` and a fact `keep`
to one of `code` from `headroom + cost` at `ResetReuseEntryHeldCells` of `held` and `cells` and
`keep` where every local of `known` is counted (`State.CountedAt`), under the premises
of `LocatedEntryRelation.countedResetHeldCellsRecursive`, for every fact `keep` and list of locals
`guarded`, when a write of a local whose name no local of `guarded` has keeps `keep` (`keepWrite`;
the steps bind no name of `masked ++ guarded`), so does a step that keeps the reads of all locals
and the objects at the open cells (`keepHeap`), and so do the scalar and machine-word stores
(`keepScalar`, `keepUSize`) (a constructor `let` keeps `keep` by `keepHeap` and `keepWrite`, by
`ResetReuseEntryHeldCells.constructorAway`), and when some name has a signature `cells` is empty,
every state has `keep` (`calls`) and the calls of `primitives` run calls of some base primitives
whose calls of the names of `signatures` are `CoveredCallRuns`, with the image laws at level 3
(`laws`). At no signature, `calls` and `laws` hold and no step is a call. The cases are those of
`LocatedEntryRelation.countedResetHeldCellsRecursive`, at the kept forms
`LocatedEntryRelation.countedHeldDecCellsKeptRecursive`,
`LocatedEntryRelation.countedHeldIncCellsKeptRecursive`,
`LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursive`,
`LocatedEntryRelation.countedHeldNaturalCellsKeptRecursive` and
`LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursive` (a tagged box under the facts that
its step carries). -/
theorem LocatedEntryRelation.countedResetHeldCellsKeptRecursive
    {functionDeclaration : Decl .impure}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {masked : List FVarId} {indices : List Nat} {inner : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {cells : List CertiLean.Runtime.Address}
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (projection_eq : projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    {headroom cost : Nat} {known held held' : List FVarId} {code : Code .impure}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function signatures
        token flag (masked ++ guarded) inner known held code held' cost)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (calls : ∀ name, signatures name ≠ none → cells = [] ∧ ∀ state, keep state)
    (laws : ∀ name, signatures name ≠ none → ∃ base : Runtime.Primitives,
      CoveredCallRuns program runtime projectionIds base signatures ∧
        ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
          ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
          primitives.call name values state finalState result →
            CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntryHeldCells directContext frame held' masked indices size token
          flag cells state ∧ keep state)
        inner root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + cost)
      (fun state => (ResetReuseEntryHeldCells directContext frame held masked indices size token
        flag cells state ∧ keep state) ∧ ∀ id ∈ known, state.CountedAt id) code
      root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith around environment boxHeader
      literalRefinement includes decrementRefinement checkedProgramInput decrementHeader
      functionNames projection_eq incrementHeader directTarget certificate composites_eq
      compatibility setterIncludes setters littleEndian constructorIncludes objectSetHeader
      keepWrite keepHeap keepScalar keepUSize steps bounded named calls laws
      (extra := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
      (by unfold KeepsIncrementZero; intros; trivial) (by unfold KeepsDecrement; intros; trivial)
      (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
      (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsScalarStoreExtend; intros; trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (LocatedRecursiveWith.withTrue_iff.mpr innerRecursive))

/-- **Calls, boxes, releases, `inc`s, field projections, scalar literals, scalar sets and
constructors before the reuse switch of a reset block, at open enclosing reuse cells.** The
code `code` of `ResetHeldReady … signatures token
flag masked inner held code held' cost` extends a counted simulation of the reuse switch `inner`
from `headroom` at `ResetReuseEntryHeldCells` of the owned locals `held'` and the open cells `cells`
to one of `code` from `headroom + cost` at `ResetReuseEntryHeldCells` of `held` and `cells`, with
the same frame, masked locals, indices, size, token and flag, at the same result relation, execution
continuation, lexical root `root` and Clight tail `clightTail`, for every program, runtime, set of
signatures, pair of primitives `primitives` and `base`, frame, list of locals, list of indices, list
of cells and headroom, when

* the calls by `base` of the names of `signatures` are covered (`runs`), every call of
  `primitives.call` is a call of `base` at three levels of its images (`images`), and the calls
  of `primitives.call` keep the fast-arm fact beside the reuse cell (`around`), as in
  `LocatedEntryRelation.countedResetCallsRecursive`;
* the boxed scalar `let`s lower under a program environment, a box header and the literal
  refinement of `primitives` at the 64-bit limits (`environment`, `boxHeader`,
  `literalRefinement`), as in `LocatedEntryRelation.countedHeldBoxedScalarRecursive`;
* the releases lower under the premises of `LocatedEntryRelation.countedHeldDecRecursive`
  (`includes`, `decrementRefinement`, `checkedProgramInput`, `decrementHeader`,
  `functionNames`);
* the `inc`s lower under the increment header at the 64-bit target (`incrementHeader`,
  `directTarget`) and the field projections under the emitted program's certificate and layout
  (`certificate`, `composites_eq`, `compatibility`) at the inline projection identifiers
  (`projection_eq`), as in `LocatedEntryRelation.countedHeldProjectionIncRecursive`;
* the scalar and machine-word sets run by the setter routes `setters` of the runtime header and
  the scalar-setter layer that `runtime` includes (`setterIncludes`) on a little-endian
  `primitives` (`littleEndian`), as in `ScalarSetters.countedScalarSetRecursiveWith` and
  `ScalarSetters.countedUSizeSetRecursiveWith`;
* the constructor `let`s run under the constructor layer that `runtime` includes
  (`constructorIncludes`) and the object setters of the runtime header (`objectSetHeader`), as in
  `countedReferenceConstructorLetRecursiveWith`;
* `1 + (headroom + cost) < 2 ^ 31` (`bounded`): it also gives the count `1` of each new object
  room for the increments after it;
* the heap value of every cell of `cells` is in the frame (`named`), and `cells` is empty when
  some name has a signature (`calls`): a call keeps the fast-arm fact beside the reuse cell only.

By induction on `steps`: a call `let` is `LocatedEntryRelation.countedHeldCallLetRecursive` (at
no open cell, by `calls`), a boxed scalar `let` is
`LocatedEntryRelation.countedHeldBoxedScalarCellsRecursive`, a release is
`LocatedEntryRelation.countedHeldDecCellsRecursive`, an `inc` of an owned local is
`LocatedEntryRelation.countedHeldIncCellsRecursive`, a field projection with its `inc` is
`LocatedEntryRelation.countedHeldProjectionIncCellsRecursive` and an unboxed scalar literal `let`
is `LocatedEntryRelation.countedScalarLiteralLetRecursive` with
`ResetReuseEntryHeldCells.writeFresh`; a scalar set is
`ScalarSetters.countedScalarSetRecursiveWith` with `ResetReuseEntryHeldCells.scalarSet` and a
machine-word set `ScalarSetters.countedUSizeSetRecursiveWith` with
`ResetReuseEntryHeldCells.usizeSet`; a `Nat` literal `let` is
`LocatedEntryRelation.countedHeldNaturalCellsRecursive`, a tagged box
`LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursive` at the fact `True`, under the facts
that its step carries, and a constructor `let` is
`countedReferenceConstructorLetRecursiveScalar` with `ResetReuseEntryHeldCells.constructorLet` at
the same masked locals. It is `LocatedEntryRelation.countedResetHeldCellsKeptRecursive` at the fact
`True` and no guarded local. -/
theorem LocatedEntryRelation.countedResetHeldCellsRecursive
    {base : Runtime.Primitives} {functionDeclaration : Decl .impure}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {masked : List FVarId} {indices : List Nat} {inner : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {cells : List CertiLean.Runtime.Address}
    (runs : CoveredCallRuns program runtime projectionIds base signatures)
    (images :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        primitives.call name values state finalState result →
          CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (projection_eq : projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {headroom cost : Nat} {known held held' : List FVarId} {code : Code .impure}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function signatures
        token flag masked inner known held code held' cost)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (calls : ∀ name, signatures name ≠ none → cells = [])
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeldCells directContext frame held' masked indices size token flag cells)
        inner root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + cost)
      (fun state => ResetReuseEntryHeldCells directContext frame held masked indices size token flag
        cells state ∧ ∀ id ∈ known, state.CountedAt id) code root clightTail := by
  have kept := LocatedEntryRelation.countedResetHeldCellsKeptRecursive (keep := fun _ => True)
    (guarded := []) around environment boxHeader literalRefinement includes
    decrementRefinement checkedProgramInput decrementHeader functionNames projection_eq
    incrementHeader directTarget certificate composites_eq compatibility setterIncludes setters
    littleEndian constructorIncludes objectSetHeader (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ => trivial) (by simpa only [List.append_nil] using steps) bounded named
    (fun name signed => ⟨calls name signed, fun _ => trivial⟩)
    (fun _ _ => ⟨base, runs, images⟩)
    (by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact innerRecursive valid avoids below unreserved located counts holds.1)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact kept valid avoids below unreserved located counts ⟨⟨holds.1, trivial⟩, holds.2⟩

/-- **Calls, boxes, releases, `inc`s, field projections, scalar literals, scalar sets and
constructors before the reuse switch of a reset block, from counted locals.** The code `code` of
`ResetHeldReady … signatures token flag masked inner known held code held' cost` extends a counted
simulation of the reuse switch `inner` from `headroom` at `ResetReuseEntryHeld` of the owned
locals `held'` to one of `code` from `headroom + cost` at `ResetReuseEntryHeld` of `held` where
every local of `known` is counted (`State.CountedAt`), with the same frame, masked locals, indices,
size, token and flag, at the same result relation, execution continuation, lexical root `root` and
Clight tail `clightTail`, for every program, runtime, set of signatures, pair of primitives
`primitives` and `base`, frame, list of locals, list of indices and headroom, under the premises of
`LocatedEntryRelation.countedResetHeldCellsRecursive`, whose case of no open cell it is
(`ResetReuseEntryHeld` is `ResetReuseEntryHeldCells` at `[]`). -/
theorem LocatedEntryRelation.countedResetHeldCountedRecursive
    {base : Runtime.Primitives} {functionDeclaration : Decl .impure}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {masked : List FVarId} {indices : List Nat} {inner : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (runs : CoveredCallRuns program runtime projectionIds base signatures)
    (images :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        primitives.call name values state finalState result →
          CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (projection_eq : projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {headroom cost : Nat} {known held held' : List FVarId} {code : Code .impure}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function signatures
        token flag masked inner known held code held' cost)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame held' masked indices size token flag) inner root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + cost)
      (fun state => ResetReuseEntryHeld directContext frame held masked indices size token flag
        state ∧ ∀ id ∈ known, state.CountedAt id) code root clightTail :=
  LocatedEntryRelation.countedResetHeldCellsRecursive (cells := []) runs images around environment
    boxHeader literalRefinement includes decrementRefinement checkedProgramInput decrementHeader
    functionNames projection_eq incrementHeader directTarget certificate composites_eq
    compatibility setterIncludes setters littleEndian constructorIncludes objectSetHeader steps
    bounded (fun _ member => absurd member List.not_mem_nil) (fun _ _ => rfl) innerRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
