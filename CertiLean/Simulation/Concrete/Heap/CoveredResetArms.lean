/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Cases.IfJoins
import CertiLean.Simulation.Concrete.Heap.CoveredObjTag
import CertiLean.Simulation.Concrete.Heap.CoveredResetCalls
import CertiLean.Simulation.Concrete.Heap.CoveredReuse
import CertiLean.Simulation.Concrete.Heap.ResetArms
import CertiLean.Simulation.Concrete.Heap.ResetHeldJoin
import CertiLean.Simulation.Concrete.Heap.ResetNestedJoin
import CertiLean.Simulation.Concrete.Heap.ResetHolderHeldJoin
import CertiLean.Simulation.Concrete.Heap.ResetNestedReady

/-!
# The reset block with two join points

`JumpStructuralEnvironment.countedCoveredResetArmsRecursive`: the counted simulation of a reset
block whose body declares two join points without parameters, `keep` with the constructor `let`s,
steps and reuse block of a held reset block and `delete` with a fresh body, then branches on bytes
to jumps to them (the `resetArms` block of `CoveredJoinsReadyWith`), at every source join
environment, from simulations of its reuse tail and of the body of `delete` in the join
environments that the block declares. The proof of `CoveredJoinsReady.countedReturnRecursive`
applies it at its induction hypotheses.

* `JumpStructuralEnvironment.countedCoveredResetArmsRecursiveWith`: the same simulation under one
  further entry premise `extra` that each step of the block keeps; the block above is its case
  `extra = True`.
* `ResetCallLaws`: the laws of the calls that the call `let`s of a reset block need.
* `ScalarSetChain.coveredCountedRecursive`: a chain of scalar and `size_t` stores into the reused
  cell before a simulated tail.

They hold for every program, runtime, frame, headroom, fact and lexical root.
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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- `ResetCallLaws program runtime projectionIds primitives signatures`: the laws of the calls of
`primitives` that the call `let`s of a reset block need: calls `basePrimitives` whose calls of the
names of `signatures` are `CoveredCallRuns`, the image laws at level 3 of the calls of `primitives`
over those of `basePrimitives` (`CallImages`), and the frame law of the calls of `primitives`
(`CallContractAround`). -/
def ResetCallLaws (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop :=
  ∃ basePrimitives : Runtime.Primitives,
    CoveredCallRuns program runtime projectionIds basePrimitives signatures ∧
      (∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        primitives.call name values state finalState result →
          CertiLean.Runtime.CallImages basePrimitives.call 3 name values state finalState
            result) ∧
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call

/-- `ScalarSetChain.coveredCountedRecursive` with one further entry premise `extra` that survives
the setter steps (`KeepsScalarStoreExtend`, `keeps`): the reuse body `code` of a reset block, a
chain of scalar and `size_t` stores into `z` before `tail`, has a simulation under
`CountsReady headroom`, the covered fact of `z :: rest` with `State.CountedAt z`, and `extra`, when
`tail` has one under `CountsReady headroom`, the covered fact and `extra` (`tailRecursive`), by
`ScalarSetChain.countedRecursiveStore`. So `extra` may be the scalar heap relation
(`KeepsScalarStoreExtend.scalarHeap`), for every program, runtime, frame and locals. -/
theorem ScalarSetChain.coveredCountedRecursiveWith
    {functionDeclaration : Decl .impure} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {z : FVarId} {rest : List FVarId}
    {tail code : Code .impure} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (keeps : KeepsScalarStoreExtend extra)
    (stores : ScalarSetChain z tail code)
    (storesJoins : tail = code ∨ Direct.emitJoinPoints directContext code = .ok [])
    (tailRecursive :
      ∀ {clightTail : List Clight.Statement},
        (Direct.emitJoinPoints directContext tail = .ok [] → clightTail = []) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            resultRelation tail clightTail root
            (entryPremises :=
              [CountsReady headroom,
                fun _ sourceState _ => CoveredFact frame (z :: rest) sourceState, extra]))
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ sourceState _ => CoveredFact frame (z :: rest) sourceState ∧
            sourceState.CountedAt z,
          extra]) := by
  rcases storesJoins with same | joins
  · subst same
    intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHolds
    exact tailRecursive tailed valid avoids below unreserved located counts holds.1 extraHolds
  · obtain rfl := tailed joins
    exact
      ScalarSetChain.countedRecursiveStore includes environment setters littleEndian
        (fact := fun source => CoveredFact frame (z :: rest) source ∧ source.CountedAt z) keeps
        (fun holds set =>
          ⟨holds.1.scalarSet set, holds.2.keep (CertiLean.Runtime.ScalarSet.keepsCounted set)⟩)
        (fun holds set =>
          ⟨holds.1.usizeSet set, holds.2.keep (CertiLean.Runtime.USizeSet.keepsCounted set)⟩)
        (fun holds => holds.2) stores
        (fun valid avoids below unreserved _ _ _ _ _ located counts holds extraHolds =>
          tailRecursive (fun _ => rfl) valid avoids below unreserved located counts holds.1
            extraHolds)

/-- The reuse body `code` of a reset block, a chain of scalar and `size_t` stores into `z`
(`stores`, `ScalarSetChain`) before `tail`, has a simulation at the covered fact of `z :: rest` and
`State.CountedAt z` before every Clight tail that is empty when `code` emits no join point, when
`tail` has one at the covered fact before every such Clight tail of `tail` (`tailRecursive`) and
the chain is empty or `code` emits no join point (`storesJoins`): the stores keep the covered fact
(`CoveredFact.scalarSet`, `CoveredFact.usizeSet`) and the counted cell
(`Runtime.ScalarSet.keepsCounted`, `Runtime.USizeSet.keepsCounted`), so each store acts on a
counted object, for every program, runtime, frame and locals: it is
`ScalarSetChain.coveredCountedRecursiveWith` at the premise `True`. -/
theorem ScalarSetChain.coveredCountedRecursive
    {functionDeclaration : Decl .impure} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {z : FVarId} {rest : List FVarId}
    {tail code : Code .impure} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (stores : ScalarSetChain z tail code)
    (storesJoins : tail = code ∨ Direct.emitJoinPoints directContext code = .ok [])
    (tailRecursive :
      ∀ {clightTail : List Clight.Statement},
        (Direct.emitJoinPoints directContext tail = .ok [] → clightTail = []) →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory sourceJoins sourceResult resultRelation headroom
            (CoveredFact frame (z :: rest)) tail root clightTail)
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ sourceState _ => CoveredFact frame (z :: rest) sourceState ∧
            sourceState.CountedAt z]) :=
  LocatedRecursiveWith.withTrue_iff.mp
    (ScalarSetChain.coveredCountedRecursiveWith includes environment setters littleEndian
      (extra := fun _ _ _ => True) (fun _ _ _ => trivial)
      stores storesJoins
      (fun tailed => LocatedRecursiveWith.withTrue_iff.mpr (tailRecursive tailed)) tailed)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- `JumpStructuralEnvironment.countedCoveredResetArmsRecursive` under one further entry premise
`extra`: the reset block with two join points has a simulation from `CountsReady (headroom + cost +
sw.masked.length)`, `fact` and `extra`, at every join environment and before every Clight tail, when
its reuse tail and the body of `delete` have one under their facts and `extra` (`bodyRecursive`,
`deleteRecursive`, at the counted result relation of `executionContinuation`), and `extra` survives
each step of the block: a `let` run as a call, a jump, an increment by `1`, a reference decrement
with its release, an erasure and a free of the arms, a scalar store in an extended world, the
calls of the names of `signatures` (`extraCalls`), a constructor `let` (`extraConstructor`), a
tagged box `let` (`extraBox`, given that the box keeps the source state) and the tag and object
sets of the reuse block (`extraSetTag`, `extraObjectSet`). The steps are the With forms of the
steps of `countedCoveredResetArmsRecursive`: `countedCoveredResetEntryCellsErasedExtra`,
`LocatedRecursiveWith.joinPoint`,
`LocatedEntryRelation.countedResetArmsRecursiveWith`, `countedJumpRecursiveWith`,
`LocatedEntryRelation.countedResetLetsCountedRecursiveWith`,
`LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith` at no open cell,
`LocatedEntryRelation.countedHeldReuseJoinCountedRecursiveWith` and
`ScalarSetChain.coveredCountedRecursiveWith`. The other premises are those of
`countedCoveredResetArmsRecursive`. -/
theorem JumpStructuralEnvironment.countedCoveredResetArmsRecursiveWith
    {ids : DataRuntimeHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (laws : ResetCallLaws program runtime ids.release.projection primitives signatures)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {headroom cost : Nat} {fact : CertiLean.Runtime.State → Prop} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
    {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
    {reuseJoin keepJoin deleteJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {code arms : Code .impure}
    {masked' owned' held : List FVarId} {indices' : List Nat} {reuseTail : Code .impure}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value : decl.value = .jp keepJoin (.jp deleteJoin arms))
    (keepValue :
      keepJoin.value = lets.foldr (fun declaration code => .let declaration code) code)
    (keepParams : keepJoin.params.toList = [])
    (deleteParams : deleteJoin.params.toList = [])
    (joinsDistinct : keepJoin.fvarId ≠ deleteJoin.fvarId)
    (armsReady :
      ResetArmsReady directContext token.fvarId keepJoin.fvarId deleteJoin.fvarId arms)
    (deleteHeader :
      Nonempty
        (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (chain :
      ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
        indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function signatures
        token.fvarId flag.fvarId masked'
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        (lets.map (·.fvarId)) (masked' ++ owned') code held cost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (reuseSwitch :
      Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (entry :
      ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
        (∀ cell, state.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices state) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
    (storesJoins :
      reuseTail = reuseJoin.value ∨ Direct.emitJoinPoints directContext reuseJoin.value = .ok [])
    (bounded : 1 + (headroom + cost + sw.masked.length) < 2 ^ 31)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (extraErase : KeepsErase extra) (extraFree : KeepsFree extra)
    (extraStore : KeepsScalarStoreExtend extra)
    (extraCalls : ∀ name, signatures name ≠ none → ∀ allocation state memory,
      extra allocation state memory)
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
          (∃ reserved, AllocationStateRelation ids.release.projection reserved allocation
            sourceState targetMemory) →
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
      ∀ {joins : JoinEnv} {tail : List Clight.Statement}
        {scalarBoxHeader :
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
        LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend runtime)
            ids.release.projection directContext lowered.function lowered.stringTable
            entryContinuation loweringState locals targetTemps allocation targetMemory joins
            sourceState (.let declaration next) tail root →
          ∀ execution :
            ScalarBoxingExecution runtime program primitives type (scalarBoxHeader type)
              ids.release.projection lowered.function continuation locals targetTemps allocation
              sourceState evaluatedState targetMemory destination fresh valueId sourceInput value
              read,
            evaluatedState = sourceState →
            extra allocation sourceState targetMemory →
              extra execution.targetExecution.runtimeOutcome.laterAllocation
                (evaluatedState.write declaration.fvarId value)
                execution.targetExecution.finalMemory)
    (extraSetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation ids.release.projection program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation ids.release.projection program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ids.release.projection.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (bodyRecursive :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {bodyTail : List Clight.Statement},
            (Direct.emitJoinPoints directContext reuseTail = .ok [] → bodyTail = []) →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
                primitives ids.release.projection directContext lowered functionContinuation
                bodyContinuation targetLocals rootAllocation
                ((((sourceJoins.insert decl).insert keepJoin).insert deleteJoin).insert reuseJoin)
                sourceResult
                (FramedResultRelation reserved rootMemory returnType
                  (CountedResultRelation program runtime primitives ids.release.projection
                    executionContinuation.callContinuation targetLocals rootAllocation
                    finalHeadroom))
                reuseTail bodyTail root
                (entryPremises :=
                  [CountsReady headroom,
                    fun _ state _ => CoveredFact frame (z.fvarId :: restOwned) state, extra]))
    (deleteRecursive :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {bodyTail : List Clight.Statement},
            (Direct.emitJoinPoints directContext deleteJoin.value = .ok [] → bodyTail = []) →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
                primitives ids.release.projection directContext lowered functionContinuation
                bodyContinuation targetLocals rootAllocation
                (((sourceJoins.insert decl).insert keepJoin).insert deleteJoin) sourceResult
                (FramedResultRelation reserved rootMemory returnType
                  (CountedResultRelation program runtime primitives ids.release.projection
                    executionContinuation.callContinuation targetLocals rootAllocation
                    finalHeadroom))
                deleteJoin.value bodyTail root
                (entryPremises :=
                  [CountsReady (headroom + cost),
                    fun _ state _ => CoveredFact frame (sw.masked ++ owned) state, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives ids.release.projection
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      (.jp decl next) clightTail root
      (entryPremises :=
        [CountsReady (headroom + cost + sw.masked.length), fun _ state _ => fact state,
          extra]) := by
  obtain ⟨basePrimitives, baseRuns, images, around⟩ := laws
  obtain ⟨deleteHeader⟩ := deleteHeader
  have room : 1 + (headroom + cost) < 2 ^ 31 := by omega
  -- The jumps of the arms select `keepJoin` and `deleteJoin` in the environment of the arms.
  have keepFound :
      (((sourceJoins.insert decl).insert keepJoin).insert deleteJoin) keepJoin.fvarId =
        some keepJoin := by
    simp [JoinEnv.insert, joinsDistinct]
  have deleteFound :
      (((sourceJoins.insert decl).insert keepJoin).insert deleteJoin) deleteJoin.fvarId =
        some deleteJoin := by
    simp [JoinEnv.insert]
  have block :=
    JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedExtra
      (certified := certified) (executionContinuation := executionContinuation)
      (targetLocals := targetLocals) (rootAllocation := rootAllocation) (reserved := reserved)
      (rootMemory := rootMemory) (sourceJoins := sourceJoins) (sourceResult := sourceResult)
      (clightTail := clightTail) (headroom := headroom + cost) (cells := []) (frame := frame)
      (indices := indices) (resultRelation :=
        FramedResultRelation reserved rootMemory returnType
          (CountedResultRelation program runtime primitives
            ids.release.projection executionContinuation.callContinuation targetLocals
            rootAllocation finalHeadroom))
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
      functionNames compatibility argumentsEnvironment header structural switch params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct (fun _ member => absurd member List.not_mem_nil)
      (keep := fun _ => True) (guarded := []) (fun _ member => absurd member List.not_mem_nil)
      (fun _ _ => trivial) (fun _ _ _ => trivial) extraLetAssign extraJump extraIncrement
      extraDecrement extraRelease extraPreserve
      (by
        rw [value]
        intro bodyContinuation bodyCall _ _ _ _ bodyLowering
        refine LocatedRecursiveWith.joinPoint (LocatedRecursiveWith.joinPoint ?_)
        refine LocatedEntryRelation.countedResetArmsRecursiveWith includes decrementRefinement
          checkedProgramInput deleteHeader functionNames compatibility
          (held := sw.masked ++ owned) (keep := fun _ => True) (fun _ _ _ => trivial)
          extraErase extraFree armsReady ?_ ?_ bodyCall
        · -- A jump to `keepJoin` runs the constructor `let`s, `steps` and the reuse block.
          intro armContinuation armTail armCall
          exact structural.countedJumpRecursiveWith argumentsEnvironment header
            (fun lookup state boundState values holds _ binding => by
              rw [Option.some.inj (lookup.symm.trans keepFound), keepParams] at binding
              cases values with
              | nil => cases binding; exact holds
              | cons => cases binding)
            extraJump
            (fun lookup => by
              rw [Option.some.inj (lookup.symm.trans keepFound), keepValue]
              intro keepContinuation keepCall _ _ _ _ keepLowering
              intro valid avoids below unreserved _ _ _ _ _ located counts holds holdsExtra
              refine LocatedEntryRelation.countedResetLetsCountedRecursiveWith (size := sw.size)
                constructorIncludes checkedProgramInput argumentsEnvironment.directContext_eq
                functionNames objectSetHeader room extraLetAssign chain literals
                (fun {_ _ _} _ _ {_ _ _ _ _ _ _ _} alloc ext heap rel scalar holds =>
                  extraConstructor alloc ext heap rel scalar holds)
                ?_ valid avoids below unreserved located counts
                holds.1 holdsExtra
              intro valid avoids below unreserved _ _ _ _ _ located counts holds holdsExtra
              refine LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith (cells := [])
                (keep := fun _ => True) (guarded := []) (indices := indices') (size := sw.size)
                around argumentsEnvironment header literalRefinement includes
                decrementRefinement checkedProgramInput decrementHeader functionNames
                projection_eq incrementHeader directTarget certificate composites_eq
                compatibility setterIncludes setters littleEndian constructorIncludes
                objectSetHeader (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)
                (fun _ _ => trivial) (by simpa only [List.append_nil] using steps) room
                (fun _ member => absurd member List.not_mem_nil)
                (fun _ _ => ⟨rfl, fun _ => trivial⟩) (fun _ _ => ⟨basePrimitives, baseRuns, images⟩)
                extraCalls extraIncrement extraDecrement extraRelease extraPreserve extraLetAssign
                extraStore extraConstructor
                (fun located execution same holds => extraBox located execution same holds) ?_ valid
                avoids below unreserved located counts
                ⟨⟨holds.1, trivial⟩, holds.2⟩ holdsExtra
              intro valid avoids below unreserved _ _ _ _ _ located counts holds holdsExtra
              refine LocatedEntryRelation.countedHeldReuseJoinCountedRecursiveWith
                constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader
                setters littleEndian compatibility header structural reuseSwitch reuseTarget
                reuseParams flagType reference
                (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right headroom cost) 1)
                  room)
                fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
                fastReorder zFresh extraPreserve
                (fun holds rel set call keeps assign => extraSetTag holds rel set call keeps assign)
                (fun holds rel set value call keeps assign =>
                  extraObjectSet holds rel set value call keeps assign)
                (fun alloc ext heap rel scalar holds =>
                  extraConstructor alloc ext heap rel scalar holds)
                extraStore extraJump ?_ valid avoids below unreserved located counts holds.1
                holdsExtra
              intro reuseContinuation same _ _ _ _ reuseLowering
              exact ScalarSetChain.coveredCountedRecursiveWith setterIncludes
                argumentsEnvironment setters littleEndian extraStore stores storesJoins
                (fun tailTailed =>
                  bodyRecursive (bodyContinuation := reuseContinuation)
                    (same.trans (keepCall.trans armCall)) tailTailed)
                reuseLowering.lowering.clightJoins_eq_nil)
        · -- A jump to `deleteJoin` runs its body at the owned locals `masked ++ owned`.
          intro armContinuation armTail armCall
          exact structural.countedJumpRecursiveWith argumentsEnvironment header
            (fun lookup state boundState values holds _ binding => by
              rw [Option.some.inj (lookup.symm.trans deleteFound), deleteParams] at binding
              cases values with
              | nil => cases binding; exact holds
              | cons => cases binding)
            extraJump
            (fun lookup => by
              rw [Option.some.inj (lookup.symm.trans deleteFound)]
              intro deleteContinuation deleteCall _ _ _ _ deleteLowering
              have body :=
                deleteRecursive (bodyContinuation := deleteContinuation)
                  (deleteCall.trans armCall) deleteLowering.lowering.clightJoins_eq_nil
              intro valid avoids below unreserved _ _ _ _ _ located counts holds holdsExtra
              exact body valid avoids below unreserved located counts holds.1 holdsExtra))
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
    holdsExtra
  exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨⟨ResetCellsFact.nil_iff.mpr (entry _ held).1, (entry _ held).2⟩, trivial⟩ holdsExtra

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **The reset block with two join points, at every join environment, for all programs.** A
reset block `jp resetjp t f := (jp keep := (lets; steps; jp reusejp z := body; cases f ...);
jp delete := fresh; arms); next` with the premises of `CoveredJoinsReadyWith.resetArms` (and the
laws `ResetCallLaws` of its calls) has the counted simulation from
`headroom + cost + sw.masked.length` to `finalHeadroom` at `fact` (`CountedReturnRecursive`), at
every source join environment `sourceJoins`, before every Clight tail, when its reuse tail
`reuseTail` has one from `headroom` at the covered fact of `z :: restOwned` in the environment
`sourceJoins` with the block, `keep`, `delete` and `reusejp` inserted (`bodyRecursive`), and the
body of `delete` has one from `headroom + cost` at the covered fact of `masked ++ owned` in the
environment with the block, `keep` and `delete` inserted (`deleteRecursive`), each under every
continuation with the call continuation of `executionContinuation`, before every Clight tail that
is empty when that code emits no join point. The block is
`countedCoveredResetEntryCellsErasedRecursive` with no open cell, its two join declarations are
`CountedLocatedRecursiveWith.joinPoint`, its arms are
`LocatedEntryRelation.countedResetArmsRecursive`, and its jumps are `countedJumpRecursive` into
the constructor `let`s, steps and reuse block (`countedResetHeldCountedRecursive`,
`countedHeldReuseJoinCountedRecursive`, `ScalarSetChain.coveredCountedRecursive` before
`bodyRecursive`) and into the body of `delete` (`deleteRecursive`). -/
theorem JumpStructuralEnvironment.countedCoveredResetArmsRecursive
    {ids : DataRuntimeHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (laws : ResetCallLaws program runtime ids.release.projection primitives signatures)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {headroom cost : Nat} {fact : CertiLean.Runtime.State → Prop} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
    {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
    {reuseJoin keepJoin deleteJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {code arms : Code .impure}
    {masked' owned' held : List FVarId} {indices' : List Nat} {reuseTail : Code .impure}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value : decl.value = .jp keepJoin (.jp deleteJoin arms))
    (keepValue :
      keepJoin.value = lets.foldr (fun declaration code => .let declaration code) code)
    (keepParams : keepJoin.params.toList = [])
    (deleteParams : deleteJoin.params.toList = [])
    (joinsDistinct : keepJoin.fvarId ≠ deleteJoin.fvarId)
    (armsReady :
      ResetArmsReady directContext token.fvarId keepJoin.fvarId deleteJoin.fvarId arms)
    (deleteHeader :
      Nonempty
        (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (chain :
      ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
        indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function signatures
        token.fvarId flag.fvarId masked'
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        (lets.map (·.fvarId)) (masked' ++ owned') code held cost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (reuseSwitch :
      Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (entry :
      ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
        (∀ cell, state.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices state) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
    (storesJoins :
      reuseTail = reuseJoin.value ∨ Direct.emitJoinPoints directContext reuseJoin.value = .ok [])
    (bounded : 1 + (headroom + cost + sw.masked.length) < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (bodyRecursive :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {bodyTail : List Clight.Statement},
            (Direct.emitJoinPoints directContext reuseTail = .ok [] → bodyTail = []) →
              CountedReturnRecursive program runtime primitives ids.release.projection
                directContext lowered functionContinuation bodyContinuation targetLocals
                rootAllocation reserved rootMemory returnType
                ((((sourceJoins.insert decl).insert keepJoin).insert deleteJoin).insert reuseJoin)
                sourceResult headroom finalHeadroom (CoveredFact frame (z.fvarId :: restOwned))
                reuseTail root bodyTail)
    (deleteRecursive :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {bodyTail : List Clight.Statement},
            (Direct.emitJoinPoints directContext deleteJoin.value = .ok [] → bodyTail = []) →
              CountedReturnRecursive program runtime primitives ids.release.projection
                directContext lowered functionContinuation bodyContinuation targetLocals
                rootAllocation reserved rootMemory returnType
                (((sourceJoins.insert decl).insert keepJoin).insert deleteJoin) sourceResult
                (headroom + cost) finalHeadroom (CoveredFact frame (sw.masked ++ owned))
                deleteJoin.value root bodyTail) :
    CountedReturnRecursive program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + cost + sw.masked.length) finalHeadroom fact
      (.jp decl next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (JumpStructuralEnvironment.countedCoveredResetArmsRecursiveWith
        projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
        directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
        compatibility argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader
        tagHeader setters littleEndian laws structural switch value keepValue keepParams
        deleteParams joinsDistinct armsReady deleteHeader chain literals steps literalRefinement
        params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh entry stores storesJoins bounded (extra := fun _ _ _ => True)
        (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
        (by unfold KeepsIncrementZero; intros; trivial) (by unfold KeepsDecrement; intros; trivial)
        (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
        (by unfold KeepsErase; intros; trivial) (by unfold KeepsFree; intros; trivial)
        (by unfold KeepsScalarStoreExtend; intros; trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (by intros; trivial)
        (by intros; trivial)
        (fun {_} same {_} tailed => by
          have body := bodyRecursive same tailed
          unfold CountedReturnRecursive at body
          rw [same] at body
          exact LocatedRecursiveWith.withTrue_iff.mpr body)
        (fun {_} same {_} tailed => by
          have body := deleteRecursive same tailed
          unfold CountedReturnRecursive at body
          rw [same] at body
          exact LocatedRecursiveWith.withTrue_iff.mpr body))

end CertiLean.CompCert.V318.Concrete.Runtime
