/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredLeaf

/-!
# Soundness of the covered runs with big-number leaves

`CoveredRunReady.countedReturnRecursiveAbove` (`Heap/CoveredRun.lean`) simulates every covered
body at `CoveredFact`, whose heap condition `State.CascadeHeap` admits single-threaded constructors
only. This module simulates the same bodies at `LeafCovered`, whose heap condition
`State.LeafCascade` also admits single-threaded big numbers, with a further entry premise `extra`
of the world, the source state and the memory, for every program, function, frame, list of owned
locals and continuation:

* `CoveredCallRunsKindAbove kind extra above …`: the calls of the counted callees `signatures`
  from a heap of kind `State.KindHeap kind` are counted runs from the caller worlds of `above`
  that keep `extra`, and the call relation has the contract
  `CallContractWith (State.KindHeap kind)`.
* `CoveredRunReady.leafRecursiveAbove`: every `CoveredRunReady` body has a counted simulation from
  `headroom` to `finalHeadroom` under the entry premises `CountsReady headroom`, `LeafCovered` for
  the values of the owned locals and the frame, and `extra`, when the calls are
  `CoveredCallRunsKindAbove Payload.Leaf extra above`, every entry with `extra` ties its heap to a
  headed ghost (`ties`), and the steps of the body keep `extra`: the laws of `TieKeeps`, an
  increment (`KeepsIncrementZero`), a decrement, a release, an erasure and a free
  (`KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`), a scalar store
  (`KeepsReplaceStore`) and target-only activity (`KeepsPreserveTarget`). The proof is an
  induction on the body, one leaf step of `Heap/CoveredLeaf.lean` per construct.

* `CountedClightCallReturnAbove above good`: the top-level form (continuation `stop`) of
  `CountedClightCallRunAbove above good`; it is one by `CountedClightCallReturnAbove.callRun`.
* `CountedClightCallReturnAbove.of_countedRecursiveAt`: a callee body with a counted simulation
  to the result relation `ResultRelationAt (WithCounts finalHeadroom good)`, which keeps a premise
  `good` read through the heap at the return, at every root world above a caller world with
  `above` is a top-level counted call from the caller worlds of `above` that keeps `good`
  (`CountedClightCallReturnAbove above good`); `CountedClightCallRunAbove.of_countedRecursiveAt`
  is its run from every caller frame.

The tie `MpzTied ghost.headed entry` of every framed ghost and every entry world meets each premise
on `extra` (`MpzGhost.Framed.keeps` and the keeping laws of `MpzTied`).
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

/-- `CoveredCallRunsKindAbove kind extra above program runtime projectionIds primitives
signatures`: each call of a name of `signatures` from a heap of kind `State.KindHeap kind` keeps
the caller's reads and is a counted run of the generated function from the caller worlds of
`above` that keeps `extra` (`CountedClightCallRunAbove above extra`), and the call relation has
the contract `CallContractWith (State.KindHeap kind)`. -/
structure CoveredCallRunsKindAbove (kind : CertiLean.Runtime.Payload → Prop)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call is a counted run of the generated function from the caller worlds of `above` that
  keeps `extra`. -/
  run :
    ∀ {name : Name} {signature : CountedSignature certified program runtime}
      {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
      {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value},
      signatures name = some signature →
      ParametersTyped signature.callee.declaration.params.toList values →
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.KindHeap kind →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      primitives.call name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallRunAbove above extra program runtime projectionIds
            signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result
  /-- A call keeps the caller's reads, the owned values of the result and the frame, the heap
  kind, and the room of the counts less the cost. -/
  contract :
    CertiLean.Runtime.CallContractWith (CertiLean.Runtime.State.KindHeap kind)
      (signatureFlagsCosts signatures) (signatureObjects signatures) primitives.call

/-- With no counted callee, the calls are `CoveredCallRunsKindAbove` at every kind, invariant and
premise: no name has a signature. -/
theorem CoveredCallRunsKindAbove.none {kind : CertiLean.Runtime.Payload → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop} :
    CoveredCallRunsKindAbove (certified := certified) kind extra above program runtime
      projectionIds primitives fun _ => none :=
  ⟨fun signature_eq => (nomatch signature_eq),
    fun _ _ _ _ _ _ _ _ _ signature_eq => by simp [signatureFlagsCosts] at signature_eq⟩

/-- **Soundness of `CoveredRunReady` with big-number leaves, at every return.**
Every `CoveredRunReady` body `code` on the owned locals `owned` at `headroom`, for every program
of `certified`, has a simulation to the result relation `returnRelation` of the continuation,
framed by the reserved blocks of the root memory and `returnType`, under the entry premises
`CountsReady headroom`, `LeafCovered` for the values of `owned` and the frame, and `extra`, when
every `return` of an owned local has that simulation (`returns`), the calls of the names of
`signatures` are `CoveredCallRunsKindAbove Payload.Leaf extra above` (`runs`), `above` holds at
every world and memory reached from the root with the locals added to the reserved blocks
(`aboveAt`), the count 1 has room for `headroom` (`bounded`), every entry with `extra` ties its
heap to the headed ghost `ghost.headed` (`ties`), and the steps keep `extra` (`keeps`,
`keepsIncrement`, `keepsDecrement`, `keepsRelease`, `keepsErase`, `keepsFree`, `keepsStore`,
`keepsPreserve`). The node rules are the leaf steps `coveredLeafDecCallRecursiveWith`,
`coveredLeafDecKnownCallRecursiveWith`, `coveredLeafIncRecursiveWith`,
`coveredLeafProjectionLetRecursiveWith`, `coveredLeafConstructorLetRecursiveWith`,
`coveredLeafNaturalLetRecursiveWith`, `coveredLeafScalarLiteralLetRecursiveWith`,
`coveredLeafBoxedScalarLetRecursiveWith`, `coveredLeafUnboxLetRecursiveWith`, the call `let`
`coveredKindCallLetRecursiveWith` at `Payload.Leaf`, and the steps of every fact for the scalar
`if` and `switch` and the persistent `inc` and `dec`. -/
theorem CoveredRunReady.leafRecursiveAboveAt
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {returnRelation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf extra above program runtime
        projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (returns :
      ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {headroom : Nat} {owned : List FVarId} (fvarId : FVarId),
        ReturnTypeReadiness.ReturnReady directContext returnType fvarId →
        finalHeadroom ≤ headroom → fvarId ∈ owned →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation continuation
          targetLocals rootAllocation sourceJoins sourceResult
          (FramedResultRelation reserved rootMemory returnType
            (returnRelation continuation.callContinuation))
          (.return fvarId) [] root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ =>
              CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
                sourceState, extra]))
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (returnRelation executionContinuation.callContinuation))
      code [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) := by
  induction ready generalizing executionContinuation with
  | «return» fvarId ready le owned_mem => exact returns fvarId ready le owned_mem
  | projection projectionIds_eq certificate composites_eq valueShape objectType fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredLeafProjectionLetRecursiveWith certificate composites_eq
        functionNames compatibility valueShape objectType fresh
        (fun located outcome preservation holds =>
          keeps.write
            (keeps.preserve holds located.entry.invariant.state.runtime
              outcome.allocationExtension preservation)
            outcome.finalRelation outcome.destinationLookup outcome.assignment)
        (nextRecursive bounded)
  | inc includes header small _ nextRecursive =>
      exact LocatedEntryRelation.coveredLeafIncRecursiveWith (certified := certified) includes
        checkedProgramInput header directTarget functionNames small keepsIncrement
        (nextRecursive (by omega))
  | decCall includes decrementRefinement header reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredLeafDecCallRecursiveWith (certified := certified)
        includes decrementRefinement checkedProgramInput header functionNames reorder ties
        keepsDecrement keepsRelease keepsPreserve (nextRecursive bounded)
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.persistentIncRecursiveWith
        (nextRecursive bounded)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact LocatedEntryRelation.persistentDecRecursiveWith decrementRefinement
        (nextRecursive bounded)
  | @call headroom owned consumed kept declaration next signature ids callLet notTail
      signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh _ _
      nextRecursive =>
      have function_eq : callLet.function = signature.callee.lowered.function := by
        have lookup := callLet.functionLookup
        simp only [CountedSignature.functions, signature_eq, Option.map_some] at lookup
        exact (Option.some.inj lookup).symm
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      have arguments :
          ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
            CertiLean.Runtime.OwnedLocalsCovered frame owned sourceState ∧
                CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
                  sourceState.KindHeap CertiLean.Runtime.Payload.Leaf →
            EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
            CertiLean.Runtime.ownedArguments
                (signature.callee.declaration.params.toList.map (·.borrow)) values =
                consumed.filterMap sourceState.read ∧
              ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
                (sourceState.heap address).isSome := by
        intro sourceState values holds evaluation
        rw [arguments_eq] at evaluation
        exact coveredArguments_of_owned consumed_eq (fun id member => .inl (ownedIds id member))
          holds.1 evaluation
      exact LocatedEntryRelation.coveredKindCallLetRecursiveWith callLet notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables callLet.argumentTypes
          (by
            intro argument member erased
            rw [arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        aboveAt keepsPreserve
        (fun _ _ _ _ _ _ _ outcome holds =>
          keeps.write holds outcome.finalRelation outcome.destinationLookup outcome.assignment)
        (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
          obtain ⟨ownedValues, allocated⟩ := arguments holds evaluation
          have entry :
              CertiLean.Source.Ownership.Invariant.Entry
                ((consumed ++ kept).filterMap sourceState.read ++ frame) sourceState
                sourceState :=
            CertiLean.Runtime.OwnedLocalsCovered.perm (frame := frame) holds.1 reorder
          rw [List.filterMap_append, List.append_assoc, ← ownedValues] at entry
          obtain ⟨reads, run⟩ :=
            runs.run signature_eq
              (CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation) entry
              holds.2 allocated called
          rw [function_eq]
          exact ⟨reads, (run _ bounded).mono (resultTyped _) (Nat.le_refl _) (Nat.le_refl _)⟩)
        runs.contract flags_eq (Nat.le_add_left _ _) reorder arguments
        (fun {sourceState values} _ sourceTyped evaluation => by
          rw [signatureObjects_of_eq signature_eq]
          refine CallParameterTypes.objectArgumentsBoxed
            (sourceTyped.objectLocalsBoxed (owned := ids)) parameterTypes ?_ evaluation
          intro id member
          rw [arguments_eq] at member
          obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
          cases same
          exact otherMember)
        fresh bounded (nextRecursive (by omega))
  | scalarLiteral directContext_eq literalRefinement valueShape scalarLiteral fresh _ _
      nextRecursive =>
      exact LocatedEntryRelation.coveredLeafScalarLiteralLetRecursiveWith (certified := certified)
        ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral fresh
        (fun _ edge holds =>
          keeps.write holds edge.execution.targetExecution.finalRelation
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment)
        (nextRecursive bounded)
  | unbox projectionIds_eq certificate boxing valueShape declarationType fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredLeafUnboxLetRecursiveWith certificate functionNames boxing
        .uint32 valueShape declarationType fresh
        (fun located outcome preservation holds =>
          keeps.write
            (keeps.preserve holds located.entry.invariant.state.runtime
              outcome.allocationExtension preservation)
            outcome.finalRelation outcome.destinationLookup outcome.assignment)
        (nextRecursive bounded)
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      exact LocatedEntryRelation.countedScalarIfTailRecursiveWith compatibility discriminantType
        route joinPoints
        (fun alternative member => armsRecursive alternative member bounded)
        fun _ _ _ _ holds _ _ => holds
  | scalarSwitch route discriminantLookup uint8 joinPoints _ armsRecursive =>
      exact LocatedEntryRelation.countedScalarSwitchSelectedRecursiveWith route discriminantLookup
        uint8 joinPoints
        (fun alternative member armContinuation armReturn => by
          have arm :=
            armsRecursive alternative member bounded
              (executionContinuation := armContinuation)
          rw [armReturn] at arm
          exact arm)
        fun _ _ _ _ holds _ _ => holds
  | decKnownCall includes decrementRefinement header fit reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith (certified := certified)
        includes decrementRefinement checkedProgramInput header directTarget functionNames fit
        reorder ties keepsDecrement keepsRelease keepsErase keepsFree keepsPreserve
        (nextRecursive bounded)
  | boxedScalar directContext_eq boxHeader literalRefinement valueShape fit objectType fresh _
      nextRecursive =>
      exact LocatedEntryRelation.coveredLeafBoxedScalarLetRecursiveWith (certified := certified)
        ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader literalRefinement
        valueShape fit objectType fresh
        (fun located edge holds =>
          keeps.write
            (keeps.preserve holds located.entry.invariant.state.runtime
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation)
            edge.child.entry.invariant.state
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult)
        (nextRecursive bounded)
  | natural directContext_eq literalHeader literalRefinement valueShape range objectType fresh _
      nextRecursive =>
      exact LocatedEntryRelation.coveredLeafNaturalLetRecursiveWith (certified := certified)
        ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
        valueShape range objectType fresh
        (fun located edge holds =>
          keeps.write
            (keeps.preserve holds located.entry.invariant.state.runtime
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation)
            edge.child.entry.invariant.state
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult)
        (nextRecursive bounded)
  | reference includes directContext_eq setterHeader valueShape arguments_eq reference
      objectTypes reorder fresh setterIncludes setters littleEndian _ nextRecursive =>
      exact LocatedEntryRelation.coveredLeafConstructorLetRecursiveWith includes setterIncludes
        checkedProgramInput directContext_eq functionNames setterHeader setters littleEndian
        valueShape arguments_eq reference objectTypes reorder fresh bounded
        (fun allocated extension frames related holds => by
          obtain ⟨_, relation⟩ := related
          have evaluated := congrArg Prod.fst allocated
          simp only at evaluated
          subst evaluated
          exact keeps.allocateConstructor holds relation extension
            fun _ _ found => (frames _ _ found).2)
        keepsStore keepsPreserve (nextRecursive bounded)
  | unboxNarrow projectionIds_eq certificate boxing valueShape narrow fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredLeafUnboxLetRecursiveWith certificate functionNames boxing
        (.narrow narrow) valueShape rfl fresh
        (fun located outcome preservation holds =>
          keeps.write
            (keeps.preserve holds located.entry.invariant.state.runtime
              outcome.allocationExtension preservation)
            outcome.finalRelation outcome.destinationLookup outcome.assignment)
        (nextRecursive bounded)

/-- **Soundness of `CoveredRunReady` with big-number leaves.**
Every `CoveredRunReady` body `code` on the owned locals `owned` at `headroom`, for every program
of `certified`, has a counted simulation to the final headroom `finalHeadroom` under the entry
premises `CountsReady headroom`, `LeafCovered` for the values of `owned` and the frame, and
`extra`, under the premises of `CoveredRunReady.leafRecursiveAboveAt` but `returns`: it is
`CoveredRunReady.leafRecursiveAboveAt` at the counted result relation `CountedResultRelation`,
whose `return` step is `LocatedEntryRelation.countedReturnRecursive`. -/
theorem CoveredRunReady.leafRecursiveAbove
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf extra above program runtime
        projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) (root : Option LexicalRoot := none) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) :=
  CoveredRunReady.leafRecursiveAboveAt (root := root)
    (returnRelation := fun continuation =>
      CountedResultRelation program runtime primitives projectionIds continuation targetLocals
        rootAllocation finalHeadroom)
    checkedProgramInput directTarget functionNames compatibility runs aboveAt ties keeps
    keepsIncrement keepsDecrement keepsRelease keepsErase keepsFree keepsStore keepsPreserve
    (fun fvarId ready le _ =>
      (LocatedEntryRelation.countedReturnRecursive fvarId ready le).append_entryPremises [extra])
    ready bounded

/--
`CountedClightCallReturnAbove above good program runtime projectionIds function resultTyped
headroom finalHeadroom arguments state finalState result`: the top-level form of
`CountedClightCallRunAbove above good`. For every set `reserved` of caller blocks, world
`allocation` and memory `memory` with `above reserved allocation memory`, `AllocationStateRelation`
between `state` and `memory` in `allocation`, `CountsReady headroom` and `good` at the call, every
`reserved` block valid in `memory`, and argument values related to `arguments` and fixed by the
cast to the parameter types of `function`, the call of `function` with the continuation `stop`
steps to a state that returns a value to `stop`, in a memory `finalMemory` that keeps the contents
and permissions of the `reserved` blocks, related to `finalState` in a world extending
`allocation` with `CountsReady finalHeadroom` and `good` there, with the returned value related to
`result`, which satisfies `resultTyped`. Rebasing onto a caller frame gives
`CountedClightCallRunAbove above good` (`CountedClightCallReturnAbove.callRun`); dropping `good`
after the return gives `CountedClightCallReturnAt` at `above` and `good` at the call
(`CountedClightCallReturnAbove.returnAt`).
-/
def CountedClightCallReturnAbove
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (headroom finalHeadroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    above reserved allocation memory →
    AllocationStateRelation projectionIds reserved allocation state memory →
    CountsReady headroom allocation state memory →
    good allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues .stop memory)
        traces (.returning resultValue .stop finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      CountsReady finalHeadroom finalAllocation finalState finalMemory ∧
      good finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- **A top-level counted call that keeps a premise returns to every caller frame.** A
`CountedClightCallReturnAbove above good` is a `CountedClightCallRunAbove above good`, by
`ClightSemantics.Steps.callReturn`. -/
theorem CountedClightCallReturnAbove.callRun
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturnAbove above good program runtime projectionIds function resultTyped
        headroom finalHeadroom arguments state finalState result) :
    CountedClightCallRunAbove above good program runtime projectionIds function resultTyped
      headroom finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary aboveHolds relation counts goodHolds valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, finalCounts, finalGood, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues aboveHolds relation counts goodHolds valid
      related casted
  exact ⟨resultValue, finalMemory, finalAllocation, _,
    steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
    frame, finalRelation, finalCounts, finalGood, valueRelated, typed⟩

/-- A `CountedClightCallReturnAbove above good` is a `CountedClightCallReturnAt` from the caller
worlds where `above` holds and `good` holds at the source state of the call: `good` after the
return is dropped. -/
theorem CountedClightCallReturnAbove.returnAt
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturnAbove above good program runtime projectionIds function resultTyped
        headroom finalHeadroom arguments state finalState result) :
    CountedClightCallReturnAt
      (fun reserved allocation memory =>
        above reserved allocation memory ∧ good allocation state memory)
      program runtime projectionIds function resultTyped headroom finalHeadroom arguments state
      finalState result := by
  intro reserved allocation memory argumentValues relation counts valid holds related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, finalCounts, -, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues holds.1 relation counts holds.2 valid related
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
    finalRelation, finalCounts, valueRelated, typed⟩

/-- A `CountedClightCallReturnAbove` from the non-void entries of `arguments` at `parameters`
(`nonvoidEntries`) is one from all of `arguments` when `parameters` has the length of `arguments`
(`length`) and `function` has one parameter per non-void parameter (`filtered`): the related and
cast argument values are those of the non-void entries (`ArgumentsRelation.nonvoid`). -/
theorem CountedClightCallReturnAbove.allArguments
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {parameters : List (Param .impure)} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run :
      CountedClightCallReturnAbove above good program runtime projectionIds function resultTyped
        headroom finalHeadroom (nonvoidEntries parameters arguments) state finalState result) :
    CountedClightCallReturnAbove above good program runtime projectionIds function resultTyped
      headroom finalHeadroom arguments state finalState result :=
  fun reserved allocation memory argumentValues aboveHolds relation counts goodHolds valid related
      casted =>
    run reserved allocation memory argumentValues aboveHolds relation counts goodHolds valid
      (related.nonvoid length filtered casted) casted

/-- **The top-level counted call of a generated function whose body keeps a premise, from the
caller worlds of `above`.** Let the body of `callee` have a counted simulation from `headroom` to
`finalHeadroom` under the entry premises `CountsReady headroom`, `fact` and `good`, to the result
relation `ResultRelationAt (WithCounts finalHeadroom good)` (framed by the `reserved` blocks of the
caller memory and the declaration's result type), at the entry locals of every function entry and
every root world extending a caller world where `above` holds (`recursive`). Let `good` survive
target-only activity that keeps every existing block (`preserves`) and read the source state only
through its heap (`heaps`). When `bindParams` binds the parameters to `arguments` in the frame
`Source.Model.enter state`, giving a typed source state with `fact`, and the body runs from it to
`result` in `bodyState`, the call has a `CountedClightCallReturnAbove above good` to
`Source.Model.leave state bodyState` from the arguments that the lowered function takes
(`nonvoidEntries`): from every caller world with `above`, the counts and `good`, to the return
to `stop` with the counts at `finalHeadroom` and `good`. It is
`GeneratedCallee.returning_of_bodyRecursiveAt` at the entry premise `WithCounts headroom good`,
which the caller's counts and `good` give at the callee's entry (`CountsReady.of_bindParams`,
`preserves`, `heaps`). This holds for every declaration and every such `good` and `above`. -/
theorem CountedClightCallReturnAbove.of_countedRecursiveAt
    (callee : GeneratedCallee program runtime)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {headroom finalHeadroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        above reserved allocation memory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              callee.lowered.function entryLocals →
          ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
            LocatedRecursiveWith (some ⟨reserved, memory, default⟩) none program runtime
              primitives projectionIds callee.directContext callee.lowered .stop .stop entryLocals
              rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved memory callee.declaration.type
                (ResultRelationAt (WithCounts finalHeadroom good) program runtime primitives
                  projectionIds
                  (ClightSemantics.Continuation.stop :
                    ClightSemantics.Continuation (clightModel program runtime)).callContinuation
                  entryLocals rootAllocation))
              callee.code
              (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState,
                good]))
    (preserves : KeepsPreserveTarget good)
    (heaps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        good allocation source memory → later.heap = source.heap → good allocation later memory)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAbove above good program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues aboveHolds relation counts goodHolds valid
    related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, final, valueRelated, resultTyped⟩ :=
    callee.returning_of_bodyRecursiveAt
      (ready := WithCounts headroom good)
      (final := fun finalAllocation finalMemory =>
        WithCounts finalHeadroom good finalAllocation (Source.Model.leave state bodyState)
          finalMemory)
      (fun entryLocals entry rootAllocation rootExtension valid avoids below unreserved _ _ _ _
          _ located ready entryHolds sourceTyped rootExtends preserved run =>
        recursive reserved allocation memory aboveHolds entryLocals entry rootAllocation
          rootExtension valid avoids below unreserved located ready.1 entryHolds ready.2
          sourceTyped rootExtends preserved run)
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, -⟩ := resultRelated.1
            obtain ⟨finalAllocation, rootExtension, finalRelation, valueRelated, finalCounts,
                finalGood⟩ := resultRelated.2 _ _ _ _ _ rfl rfl
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, rootExtension, finalRelation,
                ⟨fun address object lookup => finalCounts address object lookup,
                  heaps finalGood rfl⟩,
                valueRelated⟩
        | _ => cases resultRelated.1)
      bound typed entryFact execution relation
      (fun _ _ entryExtension preservation =>
        ⟨counts.of_bindParams relation bound entryExtension preservation,
          heaps (preserves relation entryExtension preservation goodHolds)
            (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩)
      valid related casted
  exact
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      final.1, final.2, valueRelated, resultTyped⟩


/-- **The counted call of a generated function whose body keeps a premise, from the caller worlds
of `above`.** Under the premises of `CountedClightCallReturnAbove.of_countedRecursiveAt`, the call
has a `CountedClightCallRunAbove above good` to `Source.Model.leave state bodyState` from the
arguments that the lowered function takes (`nonvoidEntries`): the top-level call rebased onto the
caller's frame (`CountedClightCallReturnAbove.callRun`). This holds for every declaration and
every such `good` and `above`. -/
theorem CountedClightCallRunAbove.of_countedRecursiveAt
    (callee : GeneratedCallee program runtime)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {headroom finalHeadroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        above reserved allocation memory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              callee.lowered.function entryLocals →
          ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
            LocatedRecursiveWith (some ⟨reserved, memory, default⟩) none program runtime
              primitives projectionIds callee.directContext callee.lowered .stop .stop entryLocals
              rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved memory callee.declaration.type
                (ResultRelationAt (WithCounts finalHeadroom good) program runtime primitives
                  projectionIds
                  (ClightSemantics.Continuation.stop :
                    ClightSemantics.Continuation (clightModel program runtime)).callContinuation
                  entryLocals rootAllocation))
              callee.code
              (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState,
                good]))
    (preserves : KeepsPreserveTarget good)
    (heaps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        good allocation source memory → later.heap = source.heap → good allocation later memory)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAbove above good program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  (CountedClightCallReturnAbove.of_countedRecursiveAt callee recursive preserves heaps bound typed
    entryFact execution).callRun

end CertiLean.CompCert.V318.Concrete.Runtime
