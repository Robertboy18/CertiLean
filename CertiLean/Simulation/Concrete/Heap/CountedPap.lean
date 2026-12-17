/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.LetStep
import CertiLean.Simulation.Concrete.Heap.Counted

/-!
# Counted partial-application lets

For `let x := pap f ys` the emitter writes `x = lean_alloc_closure((void*)f, arity, n);
lean_closure_set(x, 0, y₀); …`. This module states that let once, as a step of the counted bodies
(`CountedLocatedRecursiveWith`):

* `PapLetMemoryRun.preservesReservedBlocks`: the memory run of the let keeps every reserved block
  valid before it, when the destination block is not reserved;
* `CountsReady.papLet`: after the memory run, `CountsReady` holds for the source state after the
  allocation of the closure. Every earlier object keeps its block (`PapLetMemoryRun.agreesAt`), and
  the fresh closure has the count `1`, a writable `m_rc` field (`PapLetMemoryRun.freshCount`) and
  room for `headroom`;
* `LocatedEntryRelation.countedPapLetRecursiveWith`: the let extends a counted simulation of its
  continuation with one further entry premise carried over every run of the let, from the run
  `exists_papLetRun`, which needs no closure heap relation at the entry;
  `LocatedEntryRelation.countedPapLetRecursive` is its case without that premise.

Every result is a level (1) operational refinement: a recursive basic-block simulation of the
source execution by the Clight execution.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
The memory run `run` of a partial-application let from `memory` keeps every `reserved` block
valid in `memory`, when the block of the destination local is not reserved: the frontier grows,
and every other valid block agrees (`PapLetMemoryRun.agreesAt`).
-/
theorem PapLetMemoryRun.preservesReservedBlocks
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {code : Name → Value} {function : Name} {arity : Nat} {targets : List Value}
    {memory finalMemory : Memory.State} {reserved : Block → Prop}
    (run : PapLetMemoryRun composites locals code function arity targets memory finalMemory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (localUnreserved : ¬ reserved run.localBlock) :
    memory.PreservesReservedBlocks reserved finalMemory where
  frontierMonotone := by
    rw [closureSetMemory_nextBlock run.set, Memory.nextBlock_assignLocation run.assigned]
    exact (closureAllocationMemory_preservesExistingBlocks run.allocated).frontierMonotone
  agrees block member :=
    run.agreesAt (valid block member) fun equal => localUnreserved (equal ▸ member)

/--
`CountsReady` after the memory run `run` of a partial-application let from a memory related to
`source` in `allocation`, for the source state after the allocation of the closure of `function`
over `fixedArgs`, in `allocation.extend`: every earlier object keeps its block, which is neither the
destination block nor the fresh one (`PapLetMemoryRun.agreesAt`), and the fresh closure at the
source frontier has the count `1` in a writable `m_rc` field (`PapLetMemoryRun.freshCount`), with
room for increments by `headroom` (`room`).
-/
theorem CountsReady.papLet
    {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {headroom : Nat}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {code : Name → Value} {function : Name} {arity : Nat} {targets : List Value}
    {fixedArgs : List CertiLean.Runtime.Value} {memory finalMemory : Memory.State}
    (counts : CountsReady headroom allocation source memory)
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (run : PapLetMemoryRun composites locals code function arity targets memory finalMemory)
    (room : 1 + headroom < 2 ^ 31) :
    CountsReady headroom allocation.extend (source.allocateClosure function arity fixedArgs).1
      finalMemory := by
  intro address object lookup
  by_cases fresh : address = source.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocateClosure_lookup] at lookup
    obtain rfl := Option.some.inj lookup
    have block_eq : allocation.extend.embedding source.next = memory.nextBlock := by
      rw [relation.runtime.sourceNext_eq, BlockAllocation.extend_new,
        relation.runtime.targetNext_eq]
    obtain ⟨read, writable⟩ := run.freshCount (relation.callerLocals.blockValid run.localLookup)
    rw [block_eq]
    have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
    refine ⟨⟨1, ?_, show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from
      ⟨by decide, by decide⟩⟩, room, fun _ => writable⟩
    unfold DecRef.CountAt
    rw [one_eq]
    exact read
  · rw [CertiLean.Runtime.State.allocateClosure,
      CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ fresh] at lookup
    exact
      counts.of_agreesAt relation.runtime allocation.extend_extends
        (fun earlier found earlierLookup =>
          run.agreesAt (relation.runtime.heapBlockValid earlierLookup) fun equal =>
            relation.runtime.heapBlock_not_reserved earlierLookup
              ⟨run.identifier, run.type, equal ▸ run.localLookup⟩)
        address object lookup

namespace LocatedEntryRelation

/--
`countedPapLetRecursive` with one further entry premise `extra`: a `let x := pap f ys` extends a
simulation of its continuation under the entry premises `CountsReady headroom`, `nextFact` and
`extra` to one of the let under `CountsReady headroom`, `fact` and `extra`, at every result relation
`resultRelation`, when `extra` carries over every run `PapLetRun` of the let from the entry's
states (`extraTransport`); the other premises are those of `countedPapLetRecursive`.
-/
theorem countedPapLetRecursiveWith
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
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
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value} {functionName : Name} {info : Direct.FunctionInfo}
    {declaration : LetDecl .impure} {next : Code .impure} {arguments : Array (Arg .impure)}
    {headroom : Nat}
    {fact nextFact : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (setting : PapLetSetting certified program runtime directContext lowered.function)
    (callee : PapLetCallee program runtime directContext code functionName info)
    (partialApply :
      ∀ {values : List CertiLean.Runtime.Value} {state state' : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        primitives.partialApply functionName values state state' result →
          CertiLean.Runtime.PartialApplication functionName info.signature.params.size values
            state state' result)
    (valueShape : declaration.value = .pap functionName arguments)
    (objectResult : Direct.isObjectType declaration.type = true)
    (boxSetting :
      Arg.erased ∈ arguments.toList → Nonempty (PapLetBoxSetting runtimeHeader lowered.function))
    (room : 1 + headroom < 2 ^ 31)
    (transport :
      ∀ {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        fact state →
          EvalLet (CertiLean.Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact
              ((CertiLean.Runtime.model primitives).write evaluatedState declaration.fvarId
                value))
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        ∀ run : PapLetRun program runtime projectionIds setting.header callee.source code
            ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
            declaration arguments values,
          extra allocation sourceState targetMemory →
            extra run.finalAllocation
              ((sourceState.allocateClosure functionName info.signature.params.size
                  values).1.write declaration.fvarId
                (sourceState.allocateClosure functionName info.signature.params.size
                  values).2)
              run.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    blockAllocation targetMemory sourceState located counts holds extraHolds sourceTyped
    rootExtension
    rootFrame sourceExecution
  have notTail : Direct.isTailCall directContext (.let declaration next) = false := by
    cases next <;> simp [Direct.isTailCall, valueShape]
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have nextHolds := transport holds valueStep
  have papStep :
      EvalLet (CertiLean.Runtime.model primitives) sourceState declaration.type
        (.pap functionName arguments) evaluatedState value := by
    simpa only [valueShape] using valueStep
  obtain ⟨values, evaluated, application⟩ :=
    (EvalLet.partialApply_iff _ _ _ _ _ _ _).mp papStep
  have allocation := (partialApply application).allocation
  have state_eq :
      evaluatedState =
        (sourceState.allocateClosure functionName info.signature.params.size values).1 := by
    rw [allocation]
  have value_eq :
      value = (sourceState.allocateClosure functionName info.signature.params.size values).2 := by
    rw [allocation]
  subst state_eq value_eq
  obtain ⟨run⟩ :=
    located.exists_papLetRun setting callee valueShape objectResult boxSetting evaluated
      sourceTyped
  have objectEmission :
      Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType declaration.type objectResult
  have allocatedTyped :
      SourceStateTyped directContext
        (sourceState.allocateClosure functionName info.signature.params.size values).1 :=
    sourceTyped.ofReads (fun _ => rfl)
  have childTyped :
      SourceStateTyped directContext
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
          declaration.fvarId
          (sourceState.allocateClosure functionName info.signature.params.size values).2) :=
    allocatedTyped.writeEmitted run.destination.localEmission run.destination.typeEmission
      (.heap sourceState.next declaration.type objectEmission)
  have setCounts :
      CountsReady headroom blockAllocation.extend
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
          declaration.fvarId
          (sourceState.allocateClosure functionName info.signature.params.size values).2)
        run.setMemory :=
    counts.papLet located.entry.invariant.state run.memoryRun room
  have laterCounts :
      CountsReady headroom run.finalAllocation
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
          declaration.fvarId
          (sourceState.allocateClosure functionName info.signature.params.size values).2)
        run.finalMemory :=
    setCounts.preserveTarget run.setStateRelation.runtime run.extension run.preservation
  have setFrame : rootMemory.PreservesReservedBlocks reserved run.setMemory :=
    rootFrame.trans
      (run.memoryRun.preservesReservedBlocks
        (fun block member => rootFrame.validBlock (reservedValid block member))
        (localsUnreserved run.memoryRun.localLookup))
  have laterFrame : rootMemory.PreservesReservedBlocks reserved run.finalMemory :=
    setFrame.trans
      (run.preservation.preservesReservedBlocks
        (fun block member => setFrame.validBlock (reservedValid block member)))
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved
      (located.afterPapLet run valueShape) laterCounts nextHolds
      (extraTransport run extraHolds) childTyped
      (rootExtension.trans (blockAllocation.extend_extends.trans run.extension)) laterFrame
      nextExecution
  obtain ⟨resources⟩ := run.nonempty_resources notTail valueStep child.simulation
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
A `let x := pap f ys` whose fixed arguments `ys` are variables or erased (an erased one with the
`lean_box` setting `boxSetting`) and whose result type is an object type (`objectResult`) extends a
counted simulation of
its continuation at every result relation `resultRelation`, at `headroom` and `nextFact`, to one of
the let at `headroom` and `fact` (`CountedLocatedRecursiveWith`), under the same execution
continuation and frame. `setting` gives the program, runtime and header of the let
(`PapLetSetting`), `callee` the emitted callee of `f` with the code map `code`, and `partialApply`
states that every partial application of `f` in the primitive set allocates the closure of `f` at
the arity of `callee`. The new closure's count `1` has room for increments by `headroom` (`room`),
and every evaluation of the let from a state satisfying `fact`, followed by the write of `x`,
reaches one satisfying `nextFact` (`transport`). The step (`exists_papLetRun`) runs
`x = lean_alloc_closure((void*)f, arity, n)` and the setter calls `lean_closure_set(x, i, yᵢ)`,
after `t = lean_box(0)` for an erased `yᵢ`; its closure stores keep every earlier heap block and
every reserved block, since they write only the destination block, which is a local and so not
reserved, and the fresh block (`CountsReady.papLet`, `PapLetMemoryRun.preservesReservedBlocks`),
and the box calls preserve every existing block (`PapLetRun.preservation`).
-/
theorem countedPapLetRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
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
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value} {functionName : Name} {info : Direct.FunctionInfo}
    {declaration : LetDecl .impure} {next : Code .impure} {arguments : Array (Arg .impure)}
    {headroom : Nat}
    {fact nextFact : CertiLean.Runtime.State → Prop}
    (setting : PapLetSetting certified program runtime directContext lowered.function)
    (callee : PapLetCallee program runtime directContext code functionName info)
    (partialApply :
      ∀ {values : List CertiLean.Runtime.Value} {state state' : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        primitives.partialApply functionName values state state' result →
          CertiLean.Runtime.PartialApplication functionName info.signature.params.size values
            state state' result)
    (valueShape : declaration.value = .pap functionName arguments)
    (objectResult : Direct.isObjectType declaration.type = true)
    (boxSetting :
      Arg.erased ∈ arguments.toList → Nonempty (PapLetBoxSetting runtimeHeader lowered.function))
    (room : 1 + headroom < 2 ^ 31)
    (transport :
      ∀ {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        fact state →
          EvalLet (CertiLean.Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact
              ((CertiLean.Runtime.model primitives).write evaluatedState declaration.fvarId
                value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    blockAllocation targetMemory sourceState located counts holds
  exact
    countedPapLetRecursiveWith setting callee partialApply valueShape objectResult boxSetting room
      (extra := fun _ _ _ => True) transport (fun _ _ => trivial)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located))
      reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
