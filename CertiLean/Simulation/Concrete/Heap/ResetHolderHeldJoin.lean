/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ResetHolderJoin

/-!
# A nested reset block whose body runs held steps before its reuse switch

Lean's expansion of a nested field update `{ o with inner := { o.inner with n := o.inner.m } }`
resets the field local `h := proj[i] o` in the body of the reset join point of `o`. The body of
the inner reset join point may run, before its reuse switch, the steps of `ResetHeldReady`:
releases, `inc`s, field projections with their `inc`, unboxed scalar literals, boxed scalars,
scalar and machine-word sets and `Nat` literals of an object type (as `inc m` for `n := o.inner.m`,
or `let _x := 5` for a `Nat` field).

* `JumpStructuralEnvironment.countedCoveredResetNestedHeldReuseRecursive`: the counted simulation
  of such an inner reset block at the entry fact of the body of the enclosing reset block, when its
  steps make no call. On each arm of the enclosing block the steps run by
  `LocatedEntryRelation.countedResetHeldCellsKeptRecursive`, keeping the fact of that arm
  (`ResetOuterFast` with the enclosing reuse cell open, or `ResetOuterSlow`), and the reuse switch
  by `LocatedEntryRelation.countedHeldReuseJoinKeptRecursive`.
* `JumpStructuralEnvironment.countedCoveredResetNestedHeldReuseKeptExtra`: the same with a kept
  fact and a further entry premise `extra` that the steps, the reuse switch and its jumps keep, by
  the forms of these two theorems with a carried premise; the kept theorem is its case at `True`.

It holds for every program, runtime, context, frame, list of locals, list of indices and state.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace JumpStructuralEnvironment

section HeldReuseKept

open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.CompCert.V318.Concrete.Laws

/-! The two theorems below share the premises of the nested reset block with held reuse cells and a
kept fact. -/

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
    {ids : DataRuntimeHeaderClight.Identifiers}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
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
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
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
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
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
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {held : List FVarId} {cost : Nat}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function
        (fun _ => none) token.fvarId flag.fvarId
        (sw.masked ++ ((guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned))
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        [] (sw.masked ++ owned) decl.value held cost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31) (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (guardedReuseFresh : ∀ other ∈ guarded,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)

include projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named
    outerFresh guardedFresh keepWrite keepHeap keepScalar keepUSize constructorIncludes
    setterIncludes objectSetHeader tagHeader setters littleEndian steps literalRefinement
    reuseSwitch reuseTarget reuseParams flagType reference room bounded fits consumedArgs
    consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh
    guardedReuseFresh ownedAllocFresh restKept

/--
**A reset block after held steps in the body of an enclosing reset block, with a kept fact and a
carried premise.** `countedCoveredResetNestedHeldReuseKeptRecursive` with a further entry premise
`extra` beside `CountsReady` and the entry fact: the block has a simulation at its entry fact,
`keep` and `extra` when the body of `reusejp` has one at the enclosing entry fact, `keep` and
`extra`, for every `extra` that survives a `let` assigned into a local block (`KeepsLetAssign`), a
jump (`KeepsJump`), an `inc` (`KeepsIncrementZero`), a release (`KeepsDecrement`, `KeepsRelease`,
`KeepsPreserveTarget`), a scalar or machine-word set (`KeepsScalarStoreExtend`), the allocation of a
constructor object (`extraConstructor`), a tagged box (`extraBox`) and the tag and field sets of the
reuse switch (`extraSetTag`, `extraObjectSet`). The nested block is
`countedCoveredResetNestedKeptExtra`, whose arms run the steps by
`LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith` and the reuse switch by
`LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith`.
-/
theorem countedCoveredResetNestedHeldReuseKeptExtra
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (extraStore : KeepsScalarStoreExtend extra)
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
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin) sourceResult resultRelation
              reuseJoin.value
              bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext
                    frame (z.fvarId :: restOwned) outerMasked outerIndices outerSize outerToken
                    outerFlag cells sourceState ∧ keep sourceState,
                  extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.jp decl next)
      clightTail root
      (entryPremises :=
        [CountsReady (headroom + cost + sw.masked.length),
          fun _ source _ => (ResetReuseEntryHeldCells directContext frame (sw.origin :: owned)
            outerMasked outerIndices outerSize outerToken outerFlag cells source ∧
            ResetPositions sw.origin sw.released sw.masked indices source ∧
            ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source,
          extra]) :=
  have around : CertiLean.Runtime.CallContractAround
      (signatureFlagsCosts (certified := certified) (program := program) (runtime := runtime)
        fun _ => none)
      (signatureObjects (certified := certified) (program := program) (runtime := runtime)
        fun _ => none) primitives.call :=
    fun _ _ _ _ _ _ _ _ _ _ found => by simp [signatureFlagsCosts] at found
  countedCoveredResetNestedKeptExtra (headroom := headroom + cost) projection_eq certificate
    composites_eq includes decrementRefinement checkedProgramInput directTarget exclusive
    objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
    argumentsEnvironment header structural switch params typed declarationType discriminantType
    releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named outerFresh
    guardedFresh keepWrite (fun kept erasure heaps => keepHeap kept erasure.read heaps)
    extraLetAssign extraJump extraIncrement extraDecrement extraRelease extraPreserve
    (fun cell => by
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located counts holds
        extraHeld
      refine LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith
        (extra := extra) (frame := .heap cell :: frame) (sourceJoins := sourceJoins.insert decl)
        (executionContinuation := bodyContinuation)
        (clightTail := bodyLowering.lowering.clightJoins)
        (cells := cell :: cells) (masked := sw.masked) (indices := indices) (size := sw.size)
        (keep := fun state =>
          ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell state ∧
            keep state)
        (guarded := (guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned)
        around argumentsEnvironment header literalRefinement includes decrementRefinement
        checkedProgramInput decrementHeader functionNames projection_eq incrementHeader
        directTarget certificate composites_eq compatibility setterIncludes setters littleEndian
        constructorIncludes objectSetHeader
        (fun kept fresh =>
          ⟨kept.1.write fun other member =>
              fresh other (List.mem_append_left _ (List.mem_append_right _ member)),
            keepWrite kept.2 fun other member =>
              fresh other (List.mem_append_left _ (List.mem_append_left _ member))⟩)
        (fun kept reads heaps =>
          ⟨kept.1.of_reads (fun id _ => reads id) (heaps _ List.mem_cons_self),
            keepHeap kept.2 reads fun other member => heaps other (List.mem_cons_of_mem _ member)⟩)
        (fun kept step => ⟨kept.1.scalarSet step, keepScalar kept.2 step⟩)
        (fun kept step => ⟨kept.1.usizeSet step, keepUSize kept.2 step⟩) steps bounded
        (fun other member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (named other member))
        (fun _ signed => absurd rfl signed) (fun _ signed => absurd rfl signed)
        (fun _ signed => absurd rfl signed) extraIncrement extraDecrement extraRelease
        extraPreserve extraLetAssign extraStore false (fun _ => extraConstructor) extraBox
        (LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith
          (extra := extra) (frame := .heap cell :: frame)
          (cells := cell :: cells) (held := held) (masked := sw.masked)
          (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
          (keep := fun state =>
            ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell state ∧
              keep state)
          (guarded := guarded ++ outerToken :: outerFlag :: outerMasked)
          (bodyKeep := fun state =>
            ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell state ∧
              keep state)
          constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
          littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
          reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
          storedPositions fastReorder zFresh
          (fun other member => by
            rcases List.mem_cons.mp member with rfl | member
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (named other member))
          (fun other member => (List.mem_append.mp member).elim
            (fun member => (guardedReuseFresh other member).1)
            (fun member => (reuseFresh other member).1))
          (fun kept fresh =>
            ⟨kept.1.write fun other member => fresh other (List.mem_append_right _ member),
              keepWrite kept.2 fun other member => fresh other (List.mem_append_left _ member)⟩)
          (fun kept reads heaps =>
            ⟨kept.1.of_reads (fun id _ => reads id) (heaps _ List.mem_cons_self),
              keepHeap kept.2 reads fun other member =>
                heaps other (List.mem_cons_of_mem _ member)⟩)
          (fun kept step => ⟨kept.1.scalarSet step, keepScalar kept.2 step⟩)
          (fun kept step => ⟨kept.1.usizeSet step, keepUSize kept.2 step⟩)
          (fun kept _ =>
            ⟨kept.1.write fun other member => (reuseFresh other member).2,
              keepWrite kept.2 fun other member => (guardedReuseFresh other member).2⟩)
          extraPreserve @extraSetTag @extraObjectSet extraConstructor extraStore extraJump
          (fun {reuseContinuation} same {reuseSurface reuseInitial reuseFinal reuseBodies}
              reuseLowering => by
            intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
            exact reuseBodyRecursive (same.trans callContinuation_eq) reuseLowering valid avoids
              below unreserved located counts ⟨holds.2.1.entry holds.1, holds.2.2⟩ extraHeld))
        nofun valid avoids below unreserved located counts
        ⟨holds, fun _ member => absurd member List.not_mem_nil⟩ extraHeld)
    (by
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located counts holds
        extraHeld
      refine LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith
        (extra := extra) (frame := frame) (sourceJoins := sourceJoins.insert decl)
        (executionContinuation := bodyContinuation)
        (clightTail := bodyLowering.lowering.clightJoins)
        (cells := cells) (masked := sw.masked) (indices := indices) (size := sw.size)
        (keep := fun state => ResetOuterSlow directContext owned outerFlag state ∧ keep state)
        (guarded := (guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned)
        around argumentsEnvironment header literalRefinement includes decrementRefinement
        checkedProgramInput decrementHeader functionNames projection_eq incrementHeader
        directTarget certificate composites_eq compatibility setterIncludes setters littleEndian
        constructorIncludes objectSetHeader
        (fun kept fresh =>
          ⟨kept.1.write fun other inside => by
            rcases List.mem_cons.mp inside with rfl | inside
            · exact fresh _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact fresh other (List.mem_append_right _ inside),
            keepWrite kept.2 fun other member =>
              fresh other (List.mem_append_left _ (List.mem_append_left _ member))⟩)
        (fun kept reads heaps => ⟨kept.1.of_reads reads, keepHeap kept.2 reads heaps⟩)
        (fun kept step =>
          ⟨kept.1.of_reads (CertiLean.Runtime.ScalarSet.preserves_read step),
            keepScalar kept.2 step⟩)
        (fun kept step =>
          ⟨kept.1.of_reads (CertiLean.Runtime.USizeSet.preserves_read step),
            keepUSize kept.2 step⟩)
        steps bounded named (fun _ signed => absurd rfl signed) (fun _ signed => absurd rfl signed)
        (fun _ signed => absurd rfl signed) extraIncrement extraDecrement extraRelease
        extraPreserve extraLetAssign extraStore false (fun _ => extraConstructor) extraBox
        (LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith
          (extra := extra) (frame := frame)
          (cells := cells) (held := held) (masked := sw.masked)
          (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
          (keep := fun state => ResetOuterSlow directContext owned outerFlag state ∧ keep state)
          (guarded := guarded ++ outerFlag :: owned)
          (bodyKeep := fun state =>
            ResetOuterSlow directContext (z.fvarId :: owned) outerFlag state ∧ keep state)
          constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
          littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
          reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
          storedPositions fastReorder zFresh named
          (fun other member => by
            rcases List.mem_append.mp member with member | member
            · exact (guardedReuseFresh other member).1
            rcases List.mem_cons.mp member with rfl | member
            · exact (reuseFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
            · exact ownedAllocFresh other member)
          (fun kept fresh =>
            ⟨kept.1.write fun other member => fresh other (List.mem_append_right _ member),
              keepWrite kept.2 fun other member => fresh other (List.mem_append_left _ member)⟩)
          (fun kept reads heaps => ⟨kept.1.of_reads reads, keepHeap kept.2 reads heaps⟩)
          (fun kept step =>
            ⟨kept.1.of_reads (CertiLean.Runtime.ScalarSet.preserves_read step),
              keepScalar kept.2 step⟩)
          (fun kept step =>
            ⟨kept.1.of_reads (CertiLean.Runtime.USizeSet.preserves_read step),
              keepUSize kept.2 step⟩)
          (fun kept _ =>
            ⟨kept.1.bind (reuseFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)).2,
              keepWrite kept.2 fun other member => (guardedReuseFresh other member).2⟩)
          extraPreserve @extraSetTag @extraObjectSet extraConstructor extraStore extraJump
          (fun {reuseContinuation} same {reuseSurface reuseInitial reuseFinal reuseBodies}
              reuseLowering => by
            intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
            exact reuseBodyRecursive (same.trans callContinuation_eq) reuseLowering valid avoids
              below unreserved located counts ⟨holds.2.1.entry holds.1 fun id member => by
                rcases List.mem_cons.mp member with rfl | member
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (restKept id member), holds.2.2⟩ extraHeld))
        nofun valid avoids below unreserved located counts
        ⟨holds, fun _ member => absurd member List.not_mem_nil⟩ extraHeld)

/--
**A reset block after held steps in the body of an enclosing reset block, with a kept fact.** The
theorem `countedCoveredResetNestedHeldReuseRecursive` together with a fact `keep` of further
enclosing blocks: for every fact `keep` that each write of a local named by no local of `guarded`
keeps (`keepWrite`), each step that keeps the reads of all locals and the objects at the open cells
`cells` keeps (`keepHeap`), and the scalar and machine-word stores keep (`keepScalar`,
`keepUSize`), when no local of `guarded` has the name of `c`, `t`, `f`, a projected local, the new
local of the slow reuse arm or `z` (`guardedFresh`, `guardedReuseFresh`) and the steps bind no name
of a local of `guarded`, the block has a simulation at its entry fact and `keep` when the body of
`reusejp` has one at the enclosing entry fact and `keep`. The nested block is
`countedCoveredResetNestedKeptRecursive`, whose arms run the steps and the reuse switch keeping
the fact of the arm and `keep` together.
It is `countedCoveredResetNestedHeldReuseKeptExtra` at `extra := True`.
-/
theorem countedCoveredResetNestedHeldReuseKeptRecursive
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin) sourceResult resultRelation
              reuseJoin.value
              bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext
                    frame (z.fvarId :: restOwned) outerMasked outerIndices outerSize outerToken
                    outerFlag cells sourceState ∧ keep sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + cost + sw.masked.length)
      (fun source => (ResetReuseEntryHeldCells directContext frame (sw.origin :: owned)
          outerMasked outerIndices outerSize outerToken outerFlag cells source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source)
      (.jp decl next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedCoveredResetNestedHeldReuseKeptExtra (extra := fun _ _ _ => True)
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
      functionNames compatibility argumentsEnvironment header structural switch params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct named outerFresh guardedFresh keepWrite keepHeap keepScalar keepUSize
      constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian steps
      literalRefinement reuseSwitch reuseTarget reuseParams flagType reference room bounded fits
      consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
      zFresh reuseFresh guardedReuseFresh ownedAllocFresh restKept
      (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
      (by unfold KeepsIncrementZero; intros; trivial) (by unfold KeepsDecrement; intros; trivial)
      (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
      (by unfold KeepsScalarStoreExtend; intros; trivial) (by intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      fun {_} same {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (reuseBodyRecursive same bodyLowering))

end HeldReuseKept

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A reset block whose reuse switch runs in the body of an enclosing reset block, after held
steps.** Under lexical entries anchored at `root` and before the Clight tail `clightTail`, the
reset block `jp resetjp t f := (steps; jp reusejp z := body; cases f ...); next` of
`countedCoveredResetNestedRecursive`, whose body `decl.value` runs the steps `steps` of
`ResetHeldReady` with no call (at no signature) from the owned locals `masked ++ owned` to the
owned locals `held` at the cost `cost`, binding no name of a local of `masked`, of
`outerToken :: outerFlag :: outerMasked` or of `owned`, before the reuse switch of
`LocatedEntryRelation.countedHeldReuseJoinKeptRecursive` on its flag `f` and token `t` at the owned
locals `held` (`slowReorder`, `fastReorder`), has a counted simulation from
`headroom + cost + masked.length` at the entry fact `ResetReuseEntryHeldCells directContext frame
(x :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells` of the body of an
enclosing `resetjp`, with `ResetPositions` and `ObjectLocalsBoxed` of the block, for every frame,
list of owned locals, list `cells` of open reuse cells, each named by a frame value, enclosing
field locals, indices and size, and steps, under the premises of
`countedCoveredResetNestedLiteralsReuseRecursive` for its reuse switch, when `1 + (headroom + cost)`
is below `2 ^ 31` (`bounded`). On the fast arm of the enclosing block the steps keep
`ResetOuterFast` with the enclosing reuse cell open (`ResetOuterFast.write`,
`ResetOuterFast.of_reads`, `ResetOuterFast.scalarSet`, `ResetOuterFast.usizeSet`); on the slow arm
they keep `ResetOuterSlow` (`ResetOuterSlow.write`, `ResetOuterSlow.of_reads`), by
`LocatedEntryRelation.countedResetHeldCellsKeptRecursive`; the reuse switch and its body are as in
`countedCoveredResetNestedLiteralsReuseRecursive`. It is
`countedCoveredResetNestedHeldReuseKeptRecursive` at the fact `True`.
-/
theorem countedCoveredResetNestedHeldReuseRecursive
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
    {ids : DataRuntimeHeaderClight.Identifiers}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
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
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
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
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {held : List FVarId} {cost : Nat}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function
        (fun _ => none) token.fvarId flag.fvarId
        (sw.masked ++ ((outerToken :: outerFlag :: outerMasked) ++ owned))
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        [] (sw.masked ++ owned) decl.value held cost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31) (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin) sourceResult resultRelation
              reuseJoin.value
              bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext
                    frame (z.fvarId :: restOwned) outerMasked outerIndices outerSize outerToken
                    outerFlag cells sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + cost + sw.masked.length)
      (fun source => ResetReuseEntryHeldCells directContext frame (sw.origin :: owned) outerMasked
          outerIndices outerSize outerToken outerFlag cells source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail :=
  CountedLocatedRecursiveWith.of_exists (index := Unit)
    (facts := fun _ source => (ResetReuseEntryHeldCells directContext frame (sw.origin :: owned)
        outerMasked outerIndices outerSize outerToken outerFlag cells source ∧
      ResetPositions sw.origin sw.released sw.masked indices source ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ True)
    (fun _ holds => ⟨(), holds, trivial⟩) fun _ =>
  countedCoveredResetNestedHeldReuseKeptRecursive (keep := fun _ => True) (guarded := [])
    projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named
    outerFresh (fun _ member => absurd member List.not_mem_nil) (fun _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) constructorIncludes
    setterIncludes objectSetHeader tagHeader setters littleEndian steps literalRefinement
    reuseSwitch reuseTarget reuseParams flagType reference room bounded fits consumedArgs
    consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh
    (fun _ member => absurd member List.not_mem_nil) ownedAllocFresh restKept (by
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located
      exact withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp
          (reuseBodyRecursive callContinuation_eq bodyLowering valid avoids below unreserved
            located)
          fun premise member => by
            rcases List.mem_cons.mp member with rfl | member
            · exact held _ List.mem_cons_self
            · rcases List.mem_singleton.mp member with rfl
              exact (held _ (List.mem_cons_of_mem _ List.mem_cons_self)).1)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block whose body resets a field local, after held steps in the inner block.**
`countedCoveredResetHolderLiteralsJoinWith` with the `let`s of the inner reset block before its
reuse switch replaced by any steps `innerSteps` of `ResetHeldReady` with no call (at no
signature) from the owned locals `masked' ++ owned'` to the owned locals `innerHeld` at the cost
`innerCost`, binding no name of a local of `masked'`, of `t :: f :: masked` or of `owned'`, with the
reuse switch of the inner block at the owned locals `innerHeld` (`innerSlowReorder`,
`innerFastReorder`): the join declaration has a counted simulation under `CountsReady` from
`headroom + innerCost + masked'.length + masked.length`, the fact of
`countedCoveredResetHolderJoinRecursive` and `extra`, when `1 + (headroom + innerCost)` is below
`2 ^ 31` (`bounded`) and the premises of `countedCoveredResetHolderLiteralsJoinWith` hold, with the
field reads `readsRecursive` at `headroom + innerCost + masked'.length`, for every frame, lists of
owned locals, lists of field indices, count, `extra` and steps.

It is `countedCoveredResetEntryCellsErasedExtra` at no open cell, keeping `HolderFields h count`,
whose body is `readsRecursive` of the inner block (`countedCoveredResetNestedHeldReuseRecursive`,
entered by `ResetReuseEntryHeldCells.nestedEntry`), whose reuse body is `innerReuseRecursive`.
-/
theorem countedCoveredResetHolderHeldJoinWith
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
    {ids : DataRuntimeHeaderClight.Identifiers}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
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
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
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
    {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
    {innerSw : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
    {innerOwned : List FVarId} {innerIndices : List Nat}
    {innerReuseJoin : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
    {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
    {innerReuseFuel : Nat} {innerZ : Param .impure}
    {innerConsumed innerRestOwned : List FVarId} {innerPairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {count : Nat}
    (value : decl.value = lets.foldr (fun declaration code => .let declaration code)
      (.jp innerDecl innerNext))
    (holderReorder : (sw.masked ++ owned).Perm (innerSw.origin :: innerOwned))
    (innerSwitch : Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some innerSw)
    (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
    (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
    (innerDeclarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
    (innerDiscriminantType : directContext.localType innerSw.check = some ImpureType.uint8)
    (innerReleasedFresh : ∀ pair ∈ innerSw.released, innerSw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned, other.name ≠ pair.1.name)
    (innerCheckReleased : ∀ pair ∈ innerSw.released, pair.1.name ≠ innerSw.check.name)
    (innerCheckFresh : ∀ other ∈ innerSw.masked ++ innerOwned, other.name ≠ innerSw.check.name)
    (innerTokenFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerToken.fvarId.name)
    (innerFlagFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerFlag.fvarId.name)
    (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
    (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerSw.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
        other.name ≠ innerFlag.fvarId.name ∧ ∀ pair ∈ innerSw.released, other.name ≠ pair.1.name)
    {innerHeld : List FVarId} {innerCost : Nat}
    (innerSteps :
      ResetHeldReady certified program runtime primitives directContext lowered.function
        (fun _ => none) innerToken.fvarId innerFlag.fvarId
        (innerSw.masked ++ ((token.fvarId :: flag.fvarId :: sw.masked) ++ innerOwned))
        (.jp innerReuseJoin
          (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)))
        [] (innerSw.masked ++ innerOwned) innerDecl.value innerHeld innerCost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (bounded : 1 + (headroom + innerCost) < 2 ^ 31)
    (innerReuseSwitch :
      Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
        some innerRsw)
    (innerReuseTarget : innerRsw.target = innerReuseJoin.fvarId)
    (innerReuseParams : innerReuseJoin.params.toList = [innerZ])
    (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
    (innerReference :
      ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
    (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
    (innerConsumedArgs : innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
    (innerConsumedTypes :
      ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (innerSlowReorder : innerHeld.Perm (innerConsumed ++ innerRestOwned))
    (innerAllocFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ innerSw.masked.zip innerIndices)
    (innerStoredPositions :
      (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm (List.range innerSw.size))
    (innerFastReorder :
      (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRestOwned)).Perm
        innerHeld)
    (innerZFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerZ.fvarId.name)
    (reuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ innerRestOwned, id ∈ innerOwned)
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (readsRecursive :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {clightBody : List Clight.Statement},
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives ids.release.projection directContext lowered functionContinuation
            bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
            resultRelation (.jp innerDecl innerNext) clightBody root
            (entryPremises :=
              [CountsReady (headroom + innerCost + innerSw.masked.length),
                fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                  (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId []
                  sourceState ∧
                  ResetPositions innerSw.origin innerSw.released innerSw.masked innerIndices
                    sourceState,
                extra]) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives ids.release.projection directContext lowered functionContinuation
            bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
            resultRelation (lets.foldr (fun declaration code => .let declaration code)
              (.jp innerDecl innerNext)) clightBody root
            (entryPremises :=
              [CountsReady (headroom + innerCost + innerSw.masked.length),
                fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                  (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId []
                  sourceState ∧ HolderFields innerSw.origin count sourceState,
                extra]))
    (innerReuseRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context innerReuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              (((sourceJoins.insert decl).insert innerDecl).insert innerReuseJoin)
              sourceResult resultRelation innerReuseJoin.value bodyLowering.lowering.clightJoins
              root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                    (innerZ.fvarId :: innerRestOwned) sw.masked indices sw.size token.fvarId
                    flag.fvarId [] sourceState])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.jp decl next)
      clightTail root
      (entryPremises :=
        [CountsReady (headroom + innerCost + innerSw.masked.length + sw.masked.length),
          fun _ source _ => (CoveredFact frame (sw.origin :: owned) source ∧
            ResetPositions sw.origin sw.released sw.masked indices source ∧
            ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧
            HolderFields innerSw.origin count source,
          extra]) := by
  have holderMember : innerSw.origin ∈ sw.masked ++ owned :=
    holderReorder.symm.subset List.mem_cons_self
  have holderWide : innerSw.origin ∈ sw.masked ++ sw.origin :: owned := by
    rcases List.mem_append.mp holderMember with member | member
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ member)
  have general := JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedExtra (cells := [])
    (clightTail := clightTail) (headroom := headroom + innerCost + innerSw.masked.length)
    projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
    (fun _ member => absurd member List.not_mem_nil)
    (keep := HolderFields innerSw.origin count) (guarded := [innerSw.origin])
    (fun other member => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨checkFresh _ holderMember, tokenFresh _ holderWide, flagFresh _ holderWide,
        fun pair released => (releasedFresh pair released).2 _ holderWide⟩)
    (fun holds fresh => holds.write (fresh _ List.mem_cons_self))
    (fun holds erasure _ => holds.of_countErasure erasure)
    extraLetAssign extraJump extraIncrement extraDecrement extraRelease extraPreserve
    (by
      rw [value]
      intro bodyContinuation callContinuation_eq _ _ _ _ bodyLowering
      have nested := countedCoveredResetNestedHeldReuseRecursive
        (executionContinuation := bodyContinuation) (sourceJoins := sourceJoins.insert decl)
        (clightTail := bodyLowering.lowering.clightJoins) (cells := []) (frame := frame)
        (outerIndices := indices) (outerSize := sw.size) (headroom := headroom)
        projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
        directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
        functionNames compatibility argumentsEnvironment header structural innerSwitch
        innerParams innerTyped innerDeclarationType innerDiscriminantType innerReleasedFresh
        innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct
        (fun _ member => absurd member List.not_mem_nil) outerFresh constructorIncludes
        setterIncludes objectSetHeader tagHeader setters littleEndian innerSteps literalRefinement
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference (by omega)
        bounded
        innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh
        innerKeptPairs innerStoredPositions innerFastReorder innerZFresh reuseFresh
        ownedAllocFresh restKept
        (fun reuseCall_eq => innerReuseRecursive (reuseCall_eq.trans callContinuation_eq))
      have reads := readsRecursive (bodyContinuation := bodyContinuation)
        (clightBody := bodyLowering.lowering.clightJoins) (by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds _ typedState
          exact nested valid avoids below unreserved located counts
            (holds.1.nestedEntry (fun _ member => absurd member List.not_mem_nil)
              typedState.objectLocalsBoxed holds.2 holderReorder)
            typedState)
      intro valid avoids below unreserved _ _ _ _ _ located counts holds held
      exact reads valid avoids below unreserved located counts ⟨holds.1, holds.2.1⟩ held)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds held
  exact general valid avoids below unreserved located counts
    ⟨⟨ResetCellsFact.nil_iff.mpr holds.1.1, fun _ _ => holds.1.2.1, holds.1.2.2⟩, holds.2⟩ held

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
