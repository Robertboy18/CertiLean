/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.SelfTail.Shaped
import CertiLean.Simulation.Concrete.Jump.Premised
import CertiLean.Simulation.Concrete.Heap.Run
import CertiLean.Simulation.Concrete.Body.CountedShaped
import CertiLean.Simulation.Concrete.Jump.Frontier

/-!
# Counted self tail calls on shaped arguments

A body whose steps need an entry premise on the world, the source state and the memory (the room
in the counts of the heap objects, `CountsReady`, alone or with a predicate of the world)
restarts at `_start` on a self tail call with the premise of the caller's state:

* `SelfTailCallee.StartRunsAt f P signature frame premise`: the calls of `f.StartRuns frame` on
  shaped arguments, from a target memory with the entry premise `premise`, to a final memory with
  `premise`;
* `SelfTailCallee.restartAt_of_shapedCalls`: under the shaped calls of a call relation whose calls
  are in `StartRunsAt … premise`, every self tail call of the body restarts at `_start`
  (`SelfTailRestartWith`) at every list of entry premises that gives `premise` and every result
  relation that holds at a return with `premise`: the assignments of the changed parameters keep
  the heap, write only blocks of the function's locals, which hold no heap object, and keep the
  allocation frontier, so a premise that survives such a step (`KeepsJumpUp`) holds at the callee
  frame;
  `SelfTailCallee.restartAt_of_shapedCallsPre` needs the calls in `StartRunsAt` only at a
  precondition on the caller state and the argument values that every self tail call meets;
  `SelfTailCallee.restartAt_of_callsPre` is the same under every call relation whose calls at the
  precondition have shaped arguments;
* `SelfTailCallee.StartRunsAtOn f P signature frame rooted premise`: `StartRunsAt` from the root
  allocations of which `rooted` holds; `SelfTailCallee.restartAtOn_of_callsPre` and
  `SelfTailCallee.startRunsAtOn_of_locatedOn` state `restartAt_of_callsPre` and
  `startRunsAt_of_locatedOn` at the root allocations of `rooted`, which a self tail call keeps,
  and these are their instances at every root allocation;
* `SelfTailCallee.startRunsAt_of_locatedOn`: a terminating run of a body that is a located
  recursive simulation from entries with `premise`, to a result relation that relates a return
  only to a `returning` state with `premise`, is in `StartRunsAt`;
* `SelfTailCallee.startRunsAt_of_closedCall`: every closed call of the module of `f` is in
  `StartRunsAt`, by the knot of these runs over the closed calls;
  `SelfTailCallee.startRunsAt_of_closedCallPre` at a precondition and a body invariant that holds
  at the bound entry state of every call at the precondition;
  `SelfTailCallee.startRunsAt_of_members` over a list of members with distinct names, each with
  its own body invariant, at the closed calls of the module of their declarations, together with
  a property `Q` of each member's runs that its body gives under the calls of the knot;
  `SelfTailCallee.startRunsAt_of_restricted` is its instance at one member, over every primitive
  calls, from the runs of the body under every restriction of the calls that keeps its runs (the
  shaped calls, or none);
* `SelfTailCallee.countedShapedCallRefinesWith`: the claim `CountedShapedCallRefines` of a counted
  shaped body with self tail calls, at a call table whose closed calls are counted runs, at the
  entry premise `CountsReady 0`; `SelfTailCallee.countedShapedCallRefines` at the empty call
  table.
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
open CertiLean.Simulation.Concrete.Heap

/-- A returned source result is related by `CountedResultRelation` only to a Clight `returning`
state, whose continuation is the return continuation. -/
theorem CountedResultRelation.exists_returning
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {headroom : Nat}
    {sourceValue : CertiLean.Runtime.Value}
    {sourceState : CertiLean.Runtime.State}
    {targetState : ClightSemantics.State (clightModel program runtime)}
    (related :
      CountedResultRelation program runtime primitives projectionIds returnContinuation
        targetLocals rootAllocation headroom (.returned sourceValue sourceState) targetState) :
    ∃ targetValue finalMemory,
      targetState = .returning targetValue returnContinuation finalMemory ∧
        CountedResultRelation program runtime primitives projectionIds returnContinuation
          targetLocals rootAllocation headroom (.returned sourceValue sourceState)
          (.returning targetValue returnContinuation finalMemory) := by
  cases targetState with
  | returning targetValue continuation finalMemory =>
      obtain ⟨rfl, rest⟩ := related
      exact ⟨targetValue, finalMemory, rfl, rfl, rest⟩
  | _ => exact related.elim

/-- An entry premise with `KeepsJumpUp` holds at every later source state with the same heap, in
the same world and memory: `KeepsJumpUp` at the same world (`BlockAllocation.Extends.refl`), the
same frontier and the same memory (`Memory.State.AgreesAt.refl`). -/
theorem KeepsJumpUp.of_heap_eq
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (heap_eq : later.heap = source.heap) (holds : premise allocation source memory) :
    premise allocation later memory :=
  jumps relation heap_eq (BlockAllocation.Extends.refl _) (Nat.le_refl _)
    (fun _ _ _ => Memory.State.AgreesAt.refl _ _) holds

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
The runs of the lowered body of `f` from `_start` at the root frame `frame` on shaped arguments,
under the entry premise `premise`. A call is in `StartRunsAt` when, if its arguments have the
parameter shapes of the declarations of `P` with the called name under `signature`
(`ArgumentsShaped`) and the objects of its state lie below `next` (`HeapBelowNext`), it is in
`f.StartRuns frame` (`StartRuns`) with one more premise and one more conclusion: `premise` holds at
the callee frame `entryState` in `targetMemory`, and at `finalState` in the final memory at the
final world. At `CountsReady headroom` these are the counted runs, whose counts have room for
increments by `headroom` before and after the call.
-/
def StartRunsAt (f : SelfTailCallee program runtime) (P : List (Decl .impure))
    (signature : ShapeSignature) (frame : Option RootFrame)
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    Source.CallRel (CertiLean.Runtime.model primitives) :=
  fun name (arguments : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State)
      finalState result =>
    ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
    name = f.callee.declaration.name →
    ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (allocation rootAllocation : BlockAllocation) (targetMemory : Memory.State)
      (entryState : CertiLean.Runtime.State),
      bindParams (CertiLean.Runtime.model primitives)
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation entryState targetMemory →
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams
          (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        f.startState targetLocals targetTemps allocation targetMemory entryState →
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals →
      SourceStateTyped f.callee.directContext entryState →
      rootAllocation.Extends allocation →
      RootFrame.Premises frame targetLocals rootAllocation →
      RootFrame.Preserves frame targetMemory →
      premise allocation entryState targetMemory →
      ∃ traces targetValue finalMemory,
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.executing f.callee.lowered.function
              (Clight.Statement.sourceSeq (f.placement continuation).bodyStatements)
              continuation targetLocals targetTemps targetMemory)
            traces (.returning targetValue continuation.callContinuation finalMemory) ∧
          (∃ finalAllocation,
            rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                finalState finalMemory ∧
              premise finalAllocation finalState finalMemory ∧
              finalAllocation.ValueRelation result targetValue) ∧
          RootFrame.Preserves frame finalMemory ∧
          RootFrame.ReturnTyped frame result

/--
The runs of the lowered body of `f` from `_start` at the root frame `frame` on shaped arguments,
under the entry premise `premise`, from the root allocations of which `rooted` holds:
`StartRunsAt` with the one more hypothesis `rooted rootAllocation` on the root allocation of the
entry. A self tail call restarts the body at the root allocation of its caller, so a predicate of
the root allocation that the first entry meets holds at every restart.
-/
def StartRunsAtOn (f : SelfTailCallee program runtime) (P : List (Decl .impure))
    (signature : ShapeSignature) (frame : Option RootFrame)
    (rooted : BlockAllocation → Prop)
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    Source.CallRel (CertiLean.Runtime.model primitives) :=
  fun name (arguments : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State)
      finalState result =>
    ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
    name = f.callee.declaration.name →
    ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (allocation rootAllocation : BlockAllocation) (targetMemory : Memory.State)
      (entryState : CertiLean.Runtime.State),
      bindParams (CertiLean.Runtime.model primitives)
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation entryState targetMemory →
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams
          (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        f.startState targetLocals targetTemps allocation targetMemory entryState →
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals →
      SourceStateTyped f.callee.directContext entryState →
      rootAllocation.Extends allocation →
      rooted rootAllocation →
      RootFrame.Premises frame targetLocals rootAllocation →
      RootFrame.Preserves frame targetMemory →
      premise allocation entryState targetMemory →
      ∃ traces targetValue finalMemory,
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.executing f.callee.lowered.function
              (Clight.Statement.sourceSeq (f.placement continuation).bodyStatements)
              continuation targetLocals targetTemps targetMemory)
            traces (.returning targetValue continuation.callContinuation finalMemory) ∧
          (∃ finalAllocation,
            rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                finalState finalMemory ∧
              premise finalAllocation finalState finalMemory ∧
              finalAllocation.ValueRelation result targetValue) ∧
          RootFrame.Preserves frame finalMemory ∧
          RootFrame.ReturnTyped frame result

/--
**The restart of a self tail call of `f` at an entry premise, from the runs of the calls with a
precondition, at the root allocations of a predicate**: `restartAt_of_callsPre` where the calls of
`calls` at the precondition `pre` need to be in `f.StartRunsAtOn … rooted premise` (`runs`) only
at the root allocations of `rooted`, at a root allocation of `rooted` (`rootedAt`). The restart
keeps the root frame and the root allocation of the caller, so `runs` is used at `rootedAt`.
-/
theorem restartAtOn_of_callsPre (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise)
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (entered :
      ∀ allocation state memory,
        (∀ held ∈ premises, held allocation state memory) → premise allocation state memory)
    {reserved : Block → Prop} {rootMemory : Memory.State} {frameType returnType : Expr}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {rooted : BlockAllocation → Prop}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → pre name arguments state →
          f.StartRunsAtOn P signature (some ⟨reserved, rootMemory, returnType⟩) rooted premise
            primitives projectionIds name arguments state finalState result)
    (shaped :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → pre name arguments state →
          ArgumentsShaped P signature name state.heap arguments)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} (rootedAt : rooted rootAllocation)
    {relation :
      ExecResult
          (CertiLean.Runtime.model { primitives with call := calls }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (closes :
      ∀ {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {finalAllocation : BlockAllocation} {targetValue : Value} {finalMemory : Memory.State},
        rootAllocation.Extends finalAllocation →
        AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation state
          finalMemory →
        premise finalAllocation state finalMemory →
        finalAllocation.ValueRelation value targetValue →
        relation (.returned value state)
          (.returning targetValue continuation.callContinuation finalMemory))
    (argumentArray : Array (Arg .impure)) (resultId : FVarId)
    (jumpPre :
      ∀ allocation state memory values,
        (∀ held ∈ premises, held allocation state memory) →
          EvalArgs
              (CertiLean.Runtime.model { primitives with call := calls })
              state argumentArray.toList values →
            pre f.callee.directContext.currentFunction values state) :
    SelfTailRestartWith (some ⟨reserved, rootMemory, frameType⟩)
      { primitives with call := calls } projectionIds targetLocals
      rootAllocation (f.placement continuation) argumentArray resultId premises
      (FramedResultRelation reserved rootMemory returnType relation) := by
  refine RootFrame.withPremises.intro (frame := some ⟨reserved, rootMemory, frameType⟩) ?_
  intro framePremises allocation targetMemory sourceState scope values callState result
    assignedValues boundState arity voidErased rootExtension callerRelation
  refine withEntryPremises_iff.mpr fun held => ?_
  intro ready evaluated call assignedEvaluated bound assigned preserved
  have length :
      f.callee.declaration.params.toList.length = values.length := by
    rw [← f.currentParameters_eq, arity]
    exact (EvalArgs.length_eq evaluated).symm
  obtain ⟨entry, entryBound⟩ :=
    bindParams_exists_of_length_eq
      (rt := CertiLean.Runtime.model
        { primitives with call := calls })
      (sourceState := Source.Model.enter sourceState) length
  have reads :
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams
          (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        f.startState targetLocals assigned.finalTemps assigned.finalAllocation
        assigned.finalMemory entry :=
    { capture := fun {fvarId} {sourceValue} inScope found =>
        Classical.choice (by
          obtain ⟨parameter, kept, rfl⟩ :=
            List.mem_map.mp ((Scope.of_addParams_variables inScope).resolve_right id)
          obtain ⟨member, nonvoid⟩ := List.mem_filter.mp kept
          replace nonvoid : parameter.type.isVoid = false := by simpa using nonvoid
          rw [f.entry_read_eq arity evaluated assignedEvaluated bound entryBound member
            nonvoid] at found
          obtain ⟨origin⟩ := f.callee.origins.nonempty_of_mem kept
          exact
            ⟨(assigned.finalReads.capture
                (f.addParams_variables_of_mem arity ready member nonvoid) found).relocateToOrigin
              assigned.finalLocalEntry.loweringIdentifiers origin f.callee.loweringIdentifiers⟩) }
  obtain ⟨entryHeap, entryNext⟩ :=
    CertiLean.Runtime.State.heap_next_of_bindParams entryBound
  obtain ⟨boundHeap, boundNext⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  have state :=
    assigned.finalRelation.ofSameHeap (other := entry) (entryHeap.trans boundHeap.symm)
      (entryNext.trans boundNext.symm)
  have localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals :=
    ⟨f.callee.loweringIdentifiers, assigned.finalLocalEntry.localNamesInjective,
      assigned.finalLocalEntry.localBlocksInjective, assigned.finalLocalEntry.functionAllocation⟩
  have typed : SourceStateTyped f.callee.directContext entry :=
    f.entry_typed arity voidErased evaluated assignedEvaluated bound entryBound assigned.finalTyped
  have relation := callerRelation.runtime
  have heapKept :=
    assigned.reservedPreservation
      (reserved := fun block =>
        ∃ address object, sourceState.heap address = some object ∧
          allocation.embedding address = block)
      (earlier := targetMemory)
      (fun _ ⟨_, _, lookup, equal⟩ => equal ▸ relation.heapBlockValid lookup)
      (fun {identifier _ type} lookupLocal ⟨_, _, lookup, equal⟩ => by
        subst equal
        exact relation.heapBlock_not_reserved lookup ⟨identifier, type, lookupLocal⟩)
      (Memory.State.PreservesReservedBlocks.refl _ targetMemory)
  have entryHolds : premise assigned.finalAllocation entry assigned.finalMemory :=
    jumps relation entryHeap assigned.allocationExtension heapKept.frontierMonotone
      (fun address object lookup => heapKept.agrees _ ⟨address, object, lookup, rfl⟩)
      (entered _ _ _ held)
  obtain ⟨traces, targetValue, finalMemory, steps, ⟨finalAllocation, extension, related,
      finalHolds, valueRelated⟩, kept, resultTyped⟩ :=
    runs _ _ _ _ _ call (jumpPre _ _ _ _ held evaluated)
      (shaped _ _ _ _ _ call (jumpPre _ _ _ _ held evaluated))
      relation.sourceWellFormed.heapBelowNext f.currentFunction_eq
      continuation.callContinuation
      targetLocals assigned.finalTemps assigned.finalAllocation rootAllocation assigned.finalMemory
      entry
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
        calls _ _ _).symm.trans entryBound)
      state reads localEntry typed (rootExtension.trans assigned.allocationExtension) rootedAt
      framePremises preserved entryHolds
  rw [ClightSemantics.Continuation.callContinuation_callContinuation] at steps
  exact
    ⟨traces, .returning targetValue continuation.callContinuation finalMemory, steps,
      ⟨closes extension (related.ofSameHeap rfl rfl) (jumps.of_heap_eq related rfl finalHolds)
          valueRelated,
        fun _ _ _ returning => by
          cases returning
          exact kept,
        fun _ _ returned => by
          cases returned
          exact resultTyped⟩⟩

/--
**The restart of a self tail call of `f` at an entry premise, from the runs of the calls with a
precondition.** For every call relation `calls` whose calls at the precondition `pre` on their
caller state and argument values are in `f.StartRunsAt P signature … premise` at the frame of
`returnType` (`runs`) and have the parameter shapes of the declarations of `P` under `signature`
(`shaped`), every self tail call of the body under `calls` with the arguments `argumentArray`,
which satisfy `pre` at the entry premises `premises` of the jump (`jumpPre`), restarts at `_start`
(`SelfTailRestartWith`) at the entry premises `premises` and the result relation `relation` framed
at `returnType` (`FramedResultRelation`), at every root frame of `reserved` and `rootMemory` (of
every type `frameType`), every entry premise `premise` that survives the assignments of a self
tail call (`jumps`, `KeepsJumpUp`: the jump's memory keeps the caller's frontier) and follows
from `premises` (`entered`), and every `relation` that closes on every return with `premise`
(`closes`). The objects of the caller's state lie below
`next` by the caller's state relation. The precondition is read on the caller's state at the jump,
before the parameters are bound, so it may read the locals of the caller, which `premise` may not.
It is `restartAtOn_of_callsPre` at the predicate of every root allocation.
-/
theorem restartAt_of_callsPre (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise)
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (entered :
      ∀ allocation state memory,
        (∀ held ∈ premises, held allocation state memory) → premise allocation state memory)
    {reserved : Block → Prop} {rootMemory : Memory.State} {frameType returnType : Expr}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → pre name arguments state →
          f.StartRunsAt P signature (some ⟨reserved, rootMemory, returnType⟩) premise
            primitives projectionIds name arguments state finalState result)
    (shaped :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → pre name arguments state →
          ArgumentsShaped P signature name state.heap arguments)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {relation :
      ExecResult
          (CertiLean.Runtime.model { primitives with call := calls }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (closes :
      ∀ {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {finalAllocation : BlockAllocation} {targetValue : Value} {finalMemory : Memory.State},
        rootAllocation.Extends finalAllocation →
        AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation state
          finalMemory →
        premise finalAllocation state finalMemory →
        finalAllocation.ValueRelation value targetValue →
        relation (.returned value state)
          (.returning targetValue continuation.callContinuation finalMemory))
    (argumentArray : Array (Arg .impure)) (resultId : FVarId)
    (jumpPre :
      ∀ allocation state memory values,
        (∀ held ∈ premises, held allocation state memory) →
          EvalArgs
              (CertiLean.Runtime.model { primitives with call := calls })
              state argumentArray.toList values →
            pre f.callee.directContext.currentFunction values state) :
    SelfTailRestartWith (some ⟨reserved, rootMemory, frameType⟩)
      { primitives with call := calls } projectionIds targetLocals
      rootAllocation (f.placement continuation) argumentArray resultId premises
      (FramedResultRelation reserved rootMemory returnType relation) :=
  f.restartAtOn_of_callsPre jumps entered (rooted := fun _ => True)
    (fun name arguments state finalState result called holds shapedArguments below named
        continuation targetLocals targetTemps allocation rootAllocation targetMemory entryState
        bound relation reads localEntry typed extension _ =>
      runs name arguments state finalState result called holds shapedArguments below named
        continuation targetLocals targetTemps allocation rootAllocation targetMemory entryState
        bound relation reads localEntry typed extension)
    shaped trivial closes argumentArray resultId jumpPre

/--
**The restart of a self tail call of `f` under shaped calls at an entry premise, from the runs of
the calls with a precondition**: `restartAt_of_shapedCalls` where only the calls of `calls` that
satisfy the precondition `pre` on their caller state and argument values need to be in
`f.StartRunsAt` (`runs`), and every self tail call with the arguments `argumentArray` satisfies
`pre` at the entry premises `premises` of the jump (`jumpPre`). The precondition is read on the
caller's state at the jump, before the parameters are bound, so it may read the locals of the
caller, which `premise` (`KeepsJumpUp`) may not. It is `restartAt_of_callsPre` at the shaped calls
of `calls` (`shapedCalls P signature calls`), whose arguments are shaped.
-/
theorem restartAt_of_shapedCallsPre (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise)
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (entered :
      ∀ allocation state memory,
        (∀ held ∈ premises, held allocation state memory) → premise allocation state memory)
    {reserved : Block → Prop} {rootMemory : Memory.State} {frameType returnType : Expr}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → pre name arguments state →
          f.StartRunsAt P signature (some ⟨reserved, rootMemory, returnType⟩) premise
            primitives projectionIds name arguments state finalState result)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {relation :
      ExecResult
          (CertiLean.Runtime.model { primitives with call := shapedCalls P signature calls }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (closes :
      ∀ {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {finalAllocation : BlockAllocation} {targetValue : Value} {finalMemory : Memory.State},
        rootAllocation.Extends finalAllocation →
        AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation state
          finalMemory →
        premise finalAllocation state finalMemory →
        finalAllocation.ValueRelation value targetValue →
        relation (.returned value state)
          (.returning targetValue continuation.callContinuation finalMemory))
    (argumentArray : Array (Arg .impure)) (resultId : FVarId)
    (jumpPre :
      ∀ allocation state memory values,
        (∀ held ∈ premises, held allocation state memory) →
          EvalArgs
              (CertiLean.Runtime.model { primitives with call := shapedCalls P signature calls })
              state argumentArray.toList values →
            pre f.callee.directContext.currentFunction values state) :
    SelfTailRestartWith (some ⟨reserved, rootMemory, frameType⟩)
      { primitives with call := shapedCalls P signature calls } projectionIds targetLocals
      rootAllocation (f.placement continuation) argumentArray resultId premises
      (FramedResultRelation reserved rootMemory returnType relation) :=
  f.restartAt_of_callsPre jumps entered (calls := shapedCalls P signature calls)
    (fun _ _ _ _ _ call held => runs _ _ _ _ _ call.1 held) (fun _ _ _ _ _ call _ => call.2.1)
    closes argumentArray resultId jumpPre

/--
**The restart of a self tail call of `f` under shaped calls at an entry premise**, at every root
frame of `reserved` and `rootMemory` (of every type `frameType`, which its premises do not read),
return type `returnType`, entry premise `premise` that survives the assignments of a self tail
call (`jumps`, `KeepsJumpUp`) and follows from the entry premises `premises` (`entered`), and result
relation `relation` that closes on every return with `premise` (`closes`). For every call relation
`calls` whose calls are in `f.StartRunsAt P signature … premise` at the frame of `returnType`,
every self tail call of the body under the shaped calls of `calls` (`shapedCalls P signature
calls`) restarts at `_start` (`SelfTailRestartWith`) at the entry premises `premises` and the
result relation `relation` framed at `returnType` (`FramedResultRelation`). As in `restart`, the
source call binds the parameters to the argument values in the callee frame, which agrees with the
frame after the assignments. The binding keeps the heap (`Runtime.State.heap_next_of_bindParams`),
the world after the assignments extends the entry world, and the assignments keep every valid
block that is not a local block, in particular the block of every heap object
(`SelfTailAssigned.reservedPreservation` at the caller's state relation). So `premise` holds at
the callee frame, `StartRunsAt` runs the body with `premise` at the end, and `premise` carries to
the state that binds the result (`KeepsJumpUp.of_heap_eq`). The counted restart is the instance at
`CountsReady headroom` (`KeepsJump.up` of `CountsReady.keepsJump`) and `CountedResultRelation`.
It is `restartAt_of_shapedCallsPre` at the precondition `True`.
-/
theorem restartAt_of_shapedCalls (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise)
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (entered :
      ∀ allocation state memory,
        (∀ held ∈ premises, held allocation state memory) → premise allocation state memory)
    {reserved : Block → Prop} {rootMemory : Memory.State} {frameType returnType : Expr}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          f.StartRunsAt P signature (some ⟨reserved, rootMemory, returnType⟩) premise
            primitives projectionIds name arguments state finalState result)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {relation :
      ExecResult
          (CertiLean.Runtime.model { primitives with call := shapedCalls P signature calls }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (closes :
      ∀ {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {finalAllocation : BlockAllocation} {targetValue : Value} {finalMemory : Memory.State},
        rootAllocation.Extends finalAllocation →
        AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation state
          finalMemory →
        premise finalAllocation state finalMemory →
        finalAllocation.ValueRelation value targetValue →
        relation (.returned value state)
          (.returning targetValue continuation.callContinuation finalMemory))
    (argumentArray : Array (Arg .impure)) (resultId : FVarId) :
    SelfTailRestartWith (some ⟨reserved, rootMemory, frameType⟩)
      { primitives with call := shapedCalls P signature calls } projectionIds targetLocals
      rootAllocation (f.placement continuation) argumentArray resultId premises
      (FramedResultRelation reserved rootMemory returnType relation) :=
  f.restartAt_of_shapedCallsPre jumps entered (pre := fun _ _ _ => True)
    (fun name arguments state finalState result called _ =>
      runs name arguments state finalState result called)
    closes argumentArray resultId fun _ _ _ _ _ _ => trivial

/--
**One run of the body of `f` at an entry premise runs from `_start`, on the states of an
invariant, at the root allocations of a predicate**: `startRunsAt_of_locatedOn` where the body is
a located recursive simulation only from the root allocations of `rooted` (`body`), and the run is
in `f.StartRunsAtOn … rooted premise`.
-/
theorem startRunsAtOn_of_locatedOn (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise)
    {reserved : Block → Prop} {rootMemory : Memory.State} {frameType returnType : Expr}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (CertiLean.Runtime.model { primitives with call := calls }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    {rooted : BlockAllocation → Prop}
    (body :
      ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation},
        rooted rootAllocation →
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            f.callee.lowered.function targetLocals →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType⟩) invariant program runtime
            { primitives with call := calls } projectionIds f.callee.directContext
            f.callee.lowered continuation continuation targetLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation continuation.callContinuation targetLocals rootAllocation))
            f.callee.code [] none [premise])
    (bound :
      bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (holds :
      ArgumentsShaped P signature f.callee.declaration.name state.heap arguments →
        state.HeapBelowNext → InvariantHolds invariant entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) calls) .empty entryState
        f.callee.code (.returned result bodyState)) :
    f.StartRunsAtOn P signature (some ⟨reserved, rootMemory, returnType⟩) rooted premise
      primitives projectionIds f.callee.declaration.name arguments state
      (Source.Model.leave state bodyState) result := by
  intro shaped below _ continuation targetLocals targetTemps allocation rootAllocation
    targetMemory entry entryBound relation reads localEntry typed rootExtension rootedAt premises
    preserved entryHolds
  rw [entryBound] at bound
  obtain rfl : entry = entryState := Option.some.inj bound
  obtain ⟨root⟩ := f.rootAt projectionIds continuation relation reads localEntry
  have sourceExecution :
      Exec (CertiLean.Runtime.model { primitives with call := calls }) JoinEnv.empty entry
        f.callee.code (.returned result bodyState) :=
    execution
  have held := holds shaped below
  obtain ⟨certificate⟩ :=
    root.body_of_located f.callee.joinPoints fun located => by
      have recursive :=
        body rootedAt localEntry.functionAllocation premises.1 premises.2.1 premises.2.2.1
          premises.2.2.2
          located entryHolds typed
      rcases invariant with _ | invariant
      · exact recursive rootExtension preserved sourceExecution
      · exact recursive held rootExtension preserved sourceExecution
  obtain ⟨traces, steps⟩ := certificate.bodyExecution
  obtain ⟨resultRelated, kept, resultTyped⟩ := certificate.resultRelated
  obtain ⟨targetValue, finalMemory, target_eq, finalAllocation, extension, related, finalHolds,
      valueRelated⟩ := opens resultRelated
  rw [target_eq] at steps
  exact
    ⟨traces, targetValue, finalMemory, steps,
      ⟨finalAllocation, extension, related.ofSameHeap rfl rfl,
        jumps.of_heap_eq related rfl finalHolds, valueRelated⟩,
      kept _ _ _ target_eq, resultTyped _ _ rfl⟩

/--
**One run of the body of `f` at an entry premise runs from `_start`, on the states of an
invariant.** When the body of `f` under the call relation `calls` is a located recursive simulation
at the root frame of `reserved` and `rootMemory` (of every type `frameType`, which its premises do
not read) on the source states of the invariant `invariant`, from every located entry with the
entry premise `premise`, with the result relation `FramedResultRelation` at `returnType` of
`relation` at its continuation, in every local environment that the function entry of
`f.callee.lowered.function` allocates (`body`), where `relation` relates a returned result only to
a `returning` state of the continuation in a final world with `premise` (`opens`), and `premise`
survives a step that keeps the heap (`jumps`, `KeepsJumpUp`), a terminating run of the body under
`calls` from the parameters bound to `arguments` in the frame `Source.Model.enter state`, whose
bound state has the invariant when the arguments are shaped and the objects of `state` lie below
`next` (`holds`), is in `f.StartRunsAt P signature` at the root frame at `returnType` and
`premise`: as in `startRuns_of_locatedOn`, the root of the body at the callee frame takes the
located body at the premise of the entry as an exact body certificate, which runs from the
statements under `_start` to a `returning` state with `premise` at the final world, which carries
to the state after the return (`KeepsJumpUp.of_heap_eq`).
It is `startRunsAtOn_of_locatedOn` at the predicate of every root allocation.
-/
theorem startRunsAt_of_locatedOn (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise)
    {reserved : Block → Prop} {rootMemory : Memory.State} {frameType returnType : Expr}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (CertiLean.Runtime.model { primitives with call := calls }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    (body :
      ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation},
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            f.callee.lowered.function targetLocals →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType⟩) invariant program runtime
            { primitives with call := calls } projectionIds f.callee.directContext
            f.callee.lowered continuation continuation targetLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation continuation.callContinuation targetLocals rootAllocation))
            f.callee.code [] none [premise])
    (bound :
      bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (holds :
      ArgumentsShaped P signature f.callee.declaration.name state.heap arguments →
        state.HeapBelowNext → InvariantHolds invariant entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) calls) .empty entryState
        f.callee.code (.returned result bodyState)) :
    f.StartRunsAt P signature (some ⟨reserved, rootMemory, returnType⟩) premise primitives
      projectionIds f.callee.declaration.name arguments state (Source.Model.leave state bodyState)
      result :=
  fun shapedArguments below named continuation targetLocals targetTemps allocation rootAllocation
      targetMemory entry entryBound relation reads localEntry typed rootExtension =>
    f.startRunsAtOn_of_locatedOn jumps opens (rooted := fun _ => True)
      (fun _ allocated => body allocated) bound holds execution shapedArguments below named
      continuation targetLocals targetTemps allocation rootAllocation targetMemory entry entryBound
      relation reads localEntry typed rootExtension trivial

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}

/--
**The runs of the closed calls of a module from `_start` at the names of its self tail callees,
with a property of each call, and a property of the calls of its other names, from the runs of the
bodies under a restriction of the calls.** For a module `P` in which a declaration whose name is
that of the declaration of a callee of `fs` is that declaration (`unique`), over the primitive
calls `base`, which call no such name (`primitiveCalls`) and have the property `other`
(`primitiveOther`), a map `restricted` of call relations such that every terminating run of the
body of a callee under a call relation `R` of closed calls, from the parameters bound to shaped
arguments in the frame `Source.Model.enter state` of a state below `next`, is a run under
`restricted R` (`restrict`), every entry premise `premise` that survives a step that keeps the heap
(`jumps`, `KeepsJumpUp`), every precondition `pre`, every invariant `invariant g` of each callee
`g` that holds at the bound entry state of every call of `g` at `pre` (`entered`), every family
`relation` of result relations, one per call relation, that relates a returned result only to a
`returning` state of the continuation in a final world with `premise` (`opens`), and every property
`Q g` of the calls of each callee `g`: every closed call of the name of a callee `g` at `pre` has
`Q g` and is in `g.StartRunsAt … premise` at every root frame of its declaration's type, and every
closed call of a name of no callee has `other`, when, for every call relation `R` of closed calls
whose calls have these two properties, the body of each callee `g` under `restricted R` is a
located recursive simulation (at every root frame of the type `frameType g`, which its premises do
not read) on the states of `invariant g`, from every located entry with `premise`, with the result
relation `relation R` framed at the declaration's type, and every terminating run of the body of
`g` under `R` at `pre` has `Q g` (`body`), and every terminating run under `R` of the body of a
declaration of `P` whose name is that of no callee has `other` (`others`). A call of one member
from the body of another is a call of `R`, so `Q` and `other` carry the runs of these calls (the C
calls of the other members) to each body. By `Source.closedCall_induction`, with the runs of each
call of a callee from the body by `startRunsAt_of_locatedOn` at the calls of the induction.
-/
theorem startRunsAt_of_module (P : List (Decl .impure)) (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ P, ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    {signature : ShapeSignature}
    {base : Source.CallRel (CertiLean.Runtime.model primitives)}
    (primitiveCalls : ∀ g ∈ fs, ∀ arguments state finalState result,
      ¬ base g.callee.declaration.name arguments state finalState result)
    {other : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (primitiveOther : ∀ name arguments state finalState result,
      base name arguments state finalState result → other name arguments state finalState result)
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise) {frameType : SelfTailCallee program runtime → Expr}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {invariant : SelfTailCallee program runtime → CertiLean.Runtime.State → Prop}
    {Q : SelfTailCallee program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {restricted :
      Source.CallRel (CertiLean.Runtime.model primitives) →
        Source.CallRel (CertiLean.Runtime.model primitives)}
    (restrict :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives)
            P base Source.Model.enter Source.Model.leave name
            arguments state finalState result) →
        ∀ g ∈ fs, ∀ arguments state entryState result bodyState,
          ArgumentsShaped P signature g.callee.declaration.name
              state.heap arguments →
            state.HeapBelowNext →
            bindParams (CertiLean.Runtime.model primitives) g.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState
                g.callee.code (.returned result bodyState) →
              Exec (Source.withCall (CertiLean.Runtime.model primitives) (restricted R)) .empty
                entryState g.callee.code (.returned result bodyState))
    (entered :
      ∀ g ∈ fs, ∀ arguments state entryState,
        ArgumentsShaped P signature g.callee.declaration.name
            state.heap arguments →
          state.HeapBelowNext → pre g.callee.declaration.name arguments state →
            bindParams (CertiLean.Runtime.model primitives) g.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
              invariant g entryState)
    {relation :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (CertiLean.Runtime.model { primitives with call := restricted R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {R : Source.CallRel (CertiLean.Runtime.model primitives)}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {result : CertiLean.Runtime.Value}
        {bodyState : CertiLean.Runtime.State}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation R continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    (body :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives)
            P base Source.Model.enter Source.Model.leave name
            arguments state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ h ∈ fs, name = h.callee.declaration.name → pre name arguments state →
            Q h arguments state finalState result ∧
              ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
                h.StartRunsAt P signature
                  (some ⟨reserved, rootMemory, h.callee.declaration.type⟩) premise primitives
                  projectionIds name arguments state finalState result) ∧
            ((∀ h ∈ fs, name ≠ h.callee.declaration.name) →
              other name arguments state finalState result)) →
        ∀ g ∈ fs,
          (∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
            (bodyState : CertiLean.Runtime.State),
            ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
                g.callee.lowered.function targetLocals →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType g⟩)
                (some (invariant g)) program runtime { primitives with call := restricted R }
                projectionIds g.callee.directContext g.callee.lowered continuation continuation
                targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
                (FramedResultRelation reserved rootMemory g.callee.declaration.type
                  (relation R continuation.callContinuation targetLocals rootAllocation))
                g.callee.code [] none [premise]) ∧
          ∀ arguments state entryState result bodyState,
            pre g.callee.declaration.name arguments state →
            bindParams (CertiLean.Runtime.model primitives) g.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState
                g.callee.code (.returned result bodyState) →
              Q g arguments state (Source.Model.leave state bodyState) result)
    (others :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives)
            P base Source.Model.enter Source.Model.leave name
            arguments state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ h ∈ fs, name = h.callee.declaration.name → pre name arguments state →
            Q h arguments state finalState result ∧
              ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
                h.StartRunsAt P signature
                  (some ⟨reserved, rootMemory, h.callee.declaration.type⟩) premise primitives
                  projectionIds name arguments state finalState result) ∧
            ((∀ h ∈ fs, name ≠ h.callee.declaration.name) →
              other name arguments state finalState result)) →
        ∀ d ∈ P, (∀ g ∈ fs, d.name ≠ g.callee.declaration.name) → ∀ code, d.value = .code code →
          ∀ arguments state entryState result bodyState,
            bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState code
                (.returned result bodyState) →
              other d.name arguments state (Source.Model.leave state bodyState) result) :
    ∀ name arguments state finalState result,
      Source.closedCall (rt := CertiLean.Runtime.model primitives)
          P base Source.Model.enter Source.Model.leave name arguments
          state finalState result →
        (∀ g ∈ fs, name = g.callee.declaration.name → pre name arguments state →
          Q g arguments state finalState result ∧
            ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
              g.StartRunsAt P signature
                (some ⟨reserved, rootMemory, g.callee.declaration.type⟩) premise primitives
                projectionIds name arguments state finalState result) ∧
          ((∀ g ∈ fs, name ≠ g.callee.declaration.name) →
            other name arguments state finalState result) := by
  intro name arguments state finalState result closed
  refine Source.closedCall_induction
    (T := fun name arguments state finalState result =>
      (∀ g ∈ fs, name = g.callee.declaration.name → pre name arguments state →
        Q g arguments state finalState result ∧
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
            g.StartRunsAt P signature
              (some ⟨reserved, rootMemory, g.callee.declaration.type⟩) premise primitives
              projectionIds name arguments state finalState result) ∧
        ((∀ g ∈ fs, name ≠ g.callee.declaration.name) →
          other name arguments state finalState result))
    (fun _ _ _ _ _ primitive =>
      ⟨fun g member same => by
        subst same
        exact (primitiveCalls g member _ _ _ _ primitive).elim,
       fun _ => primitiveOther _ _ _ _ _ primitive⟩) ?_ closed
  intro R closedR runs d member code value arguments state entryState result bodyState bound
    execution
  refine ⟨fun g gMember same callPre => ?_, fun notTail =>
    others R closedR runs d member notTail code value _ _ _ _ _ bound execution⟩
  obtain rfl := unique d member g gMember same
  have code_eq : code = g.callee.code := by
    have sameValue := value.symm.trans g.callee.value
    injection sameValue
  subst code_eq
  obtain ⟨located, holds⟩ := body R closedR runs g gMember
  refine ⟨holds _ _ _ _ _ callPre bound execution, fun reserved rootMemory shaped below named => ?_⟩
  exact g.startRunsAt_of_locatedOn jumps (calls := restricted R) (invariant := some (invariant g))
    (relation := relation R) opens
    (fun allocated => located reserved rootMemory _ _ _ _ _ allocated)
    bound (fun shaped below => entered g gMember _ _ _ shaped below callPre bound)
    (restrict R closedR g gMember _ _ _ _ _ shaped below bound execution) shaped below named

/--
**The runs of the closed calls of a module of self tail callees from `_start`, with a property of
each call, from the runs of the bodies under a restriction of the calls.** For the module
`fs.map (·.callee.declaration)` of the declarations of the callees `fs`, in which a declaration
whose name is that of the declaration of a callee is that declaration (`unique`), over the
primitive calls `base`, which call no such name (`primitiveCalls`), a map `restricted` of call
relations such that every terminating run of the body of a callee under a call relation `R` of
closed calls, from the parameters bound to shaped arguments in the frame `Source.Model.enter state`
of a state below `next`, is a run under `restricted R` (`restrict`), every entry premise `premise`
that survives a step that keeps the heap (`jumps`, `KeepsJumpUp`), every precondition `pre`, every
invariant `invariant g` of each callee `g` that holds at the bound entry state of every call of
`g` at `pre` (`entered`), every family `relation` of result relations, one per call relation, that
relates a returned result only to a `returning` state of the continuation in a final world with
`premise` (`opens`), and every property `Q g` of the calls of each callee `g`: every closed call of
the name of a callee `g` at `pre` has `Q g` and is in `g.StartRunsAt … premise` at every root frame
of its declaration's type, when, for every call relation `R` of closed calls whose calls of the name
of a callee `h` at `pre` have `Q h` and are in `h.StartRunsAt`, the body of each callee `g` under
`restricted R` is a located recursive simulation (at every root frame of the type `frameType g`,
which its premises do not read) on the states of `invariant g`, from every located entry with
`premise`, with the result relation `relation R` framed at the declaration's type, and every
terminating run of the body of `g` under `R` at `pre` has `Q g` (`body`). A call of one callee from
the body of another is a call of `R`, so `Q` carries the runs of these calls (the C calls of the
other members) to each body. It is `startRunsAt_of_module` at the module of the callees, with no
property of the other calls.
-/
theorem startRunsAt_of_members (fs : List (SelfTailCallee program runtime))
    (unique : ∀ d ∈ fs.map (·.callee.declaration), ∀ g ∈ fs,
      d.name = g.callee.declaration.name → d = g.callee.declaration)
    {signature : ShapeSignature}
    {base : Source.CallRel (CertiLean.Runtime.model primitives)}
    (primitiveCalls : ∀ g ∈ fs, ∀ arguments state finalState result,
      ¬ base g.callee.declaration.name arguments state finalState result)
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise) {frameType : SelfTailCallee program runtime → Expr}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {invariant : SelfTailCallee program runtime → CertiLean.Runtime.State → Prop}
    {Q : SelfTailCallee program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {restricted :
      Source.CallRel (CertiLean.Runtime.model primitives) →
        Source.CallRel (CertiLean.Runtime.model primitives)}
    (restrict :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives)
            (fs.map (·.callee.declaration)) base Source.Model.enter Source.Model.leave name
            arguments state finalState result) →
        ∀ g ∈ fs, ∀ arguments state entryState result bodyState,
          ArgumentsShaped (fs.map (·.callee.declaration)) signature g.callee.declaration.name
              state.heap arguments →
            state.HeapBelowNext →
            bindParams (CertiLean.Runtime.model primitives) g.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState
                g.callee.code (.returned result bodyState) →
              Exec (Source.withCall (CertiLean.Runtime.model primitives) (restricted R)) .empty
                entryState g.callee.code (.returned result bodyState))
    (entered :
      ∀ g ∈ fs, ∀ arguments state entryState,
        ArgumentsShaped (fs.map (·.callee.declaration)) signature g.callee.declaration.name
            state.heap arguments →
          state.HeapBelowNext → pre g.callee.declaration.name arguments state →
            bindParams (CertiLean.Runtime.model primitives) g.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
              invariant g entryState)
    {relation :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (CertiLean.Runtime.model { primitives with call := restricted R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {R : Source.CallRel (CertiLean.Runtime.model primitives)}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {result : CertiLean.Runtime.Value}
        {bodyState : CertiLean.Runtime.State}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation R continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    (body :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives)
            (fs.map (·.callee.declaration)) base Source.Model.enter Source.Model.leave name
            arguments state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          ∀ h ∈ fs, name = h.callee.declaration.name → pre name arguments state →
            Q h arguments state finalState result ∧
              ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
                h.StartRunsAt (fs.map (·.callee.declaration)) signature
                  (some ⟨reserved, rootMemory, h.callee.declaration.type⟩) premise primitives
                  projectionIds name arguments state finalState result) →
        ∀ g ∈ fs,
          (∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
            (bodyState : CertiLean.Runtime.State),
            ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
                g.callee.lowered.function targetLocals →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType g⟩)
                (some (invariant g)) program runtime { primitives with call := restricted R }
                projectionIds g.callee.directContext g.callee.lowered continuation continuation
                targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
                (FramedResultRelation reserved rootMemory g.callee.declaration.type
                  (relation R continuation.callContinuation targetLocals rootAllocation))
                g.callee.code [] none [premise]) ∧
          ∀ arguments state entryState result bodyState,
            pre g.callee.declaration.name arguments state →
            bindParams (CertiLean.Runtime.model primitives) g.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState
                g.callee.code (.returned result bodyState) →
              Q g arguments state (Source.Model.leave state bodyState) result) :
    ∀ name arguments state finalState result,
      Source.closedCall (rt := CertiLean.Runtime.model primitives)
          (fs.map (·.callee.declaration)) base Source.Model.enter Source.Model.leave name arguments
          state finalState result →
        ∀ g ∈ fs, name = g.callee.declaration.name → pre name arguments state →
          Q g arguments state finalState result ∧
            ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
              g.StartRunsAt (fs.map (·.callee.declaration)) signature
                (some ⟨reserved, rootMemory, g.callee.declaration.type⟩) premise primitives
                projectionIds name arguments state finalState result :=
  fun name arguments state finalState result closed =>
    (startRunsAt_of_module (fs.map (·.callee.declaration)) fs unique primitiveCalls
      (other := fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ => trivial) jumps restrict entered opens
      (fun R closedR runs => body R closedR fun _ _ _ _ _ call => (runs _ _ _ _ _ call).1)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) name arguments state finalState result
      closed).1


/--
**The runs of the closed calls of the module of `f` from `_start`, from the runs of its body under
a restriction of the calls, at a precondition and an entry premise.** For the module
`[f.callee.declaration]` over the primitive calls `base`, which do not call the declaration's name
(`primitiveCalls`), and a map `restricted` of call relations such that every terminating run of
the body under a call relation `R` of closed calls, from the parameters bound to shaped arguments
in the frame `Source.Model.enter state` of a state below `next`, is a run under `restricted R`
(`restrict`; `restricted R = R` needs no shapes), every entry premise `premise` that survives a
step that keeps the heap (`jumps`, `KeepsJumpUp`), every precondition `pre` and invariant
`invariant` that holds at the bound entry state of every call at `pre` (`entered`), and every family
`relation` of result relations, one per call relation, that relates a returned result only to a
`returning` state of the continuation in a final world with `premise` (`opens`): every closed call
at `pre` is in `f.StartRunsAt … premise` at every root frame of the declaration's type, when, for
every call relation `R` of closed calls whose calls at `pre` are in `StartRunsAt`, the body of `f`
under `restricted R` is a located recursive simulation (at every root frame type `frameType`,
which its premises do not read) on the states of `invariant`, from every located entry with
`premise`, with the result relation `relation R` framed at the declaration's type (`body`). By
`Source.closedCall_induction`, with the runs of each call from the body by
`startRunsAt_of_locatedOn` at the calls of the induction.
-/
theorem startRunsAt_of_restricted (f : SelfTailCallee program runtime)
    {signature : ShapeSignature}
    {base : Source.CallRel (CertiLean.Runtime.model primitives)}
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ base f.callee.declaration.name arguments state finalState result)
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise) {frameType : Expr}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {invariant : CertiLean.Runtime.State → Prop}
    {restricted :
      Source.CallRel (CertiLean.Runtime.model primitives) →
        Source.CallRel (CertiLean.Runtime.model primitives)}
    (restrict :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) [f.callee.declaration]
            base Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ arguments state entryState result bodyState,
          ArgumentsShaped [f.callee.declaration] signature f.callee.declaration.name state.heap
              arguments →
            state.HeapBelowNext →
            bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState
                f.callee.code (.returned result bodyState) →
              Exec (Source.withCall (CertiLean.Runtime.model primitives) (restricted R)) .empty
                entryState f.callee.code (.returned result bodyState))
    (entered :
      ∀ arguments state entryState,
        ArgumentsShaped [f.callee.declaration] signature f.callee.declaration.name state.heap
            arguments →
          state.HeapBelowNext → pre f.callee.declaration.name arguments state →
            bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
                arguments (Source.Model.enter state) = some entryState →
              invariant entryState)
    {relation :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (CertiLean.Runtime.model { primitives with call := restricted R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {R : Source.CallRel (CertiLean.Runtime.model primitives)}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {result : CertiLean.Runtime.Value}
        {bodyState : CertiLean.Runtime.State}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation R continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    (body :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) [f.callee.declaration]
            base Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          (∀ name arguments state finalState result, R name arguments state finalState result →
            pre name arguments state → f.StartRunsAt [f.callee.declaration] signature
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) premise primitives
              projectionIds name arguments state finalState result) →
          ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
            (bodyState : CertiLean.Runtime.State),
            ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
                f.callee.lowered.function targetLocals →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType⟩)
                (some invariant) program runtime { primitives with call := restricted R }
                projectionIds f.callee.directContext f.callee.lowered continuation continuation
                targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
                (FramedResultRelation reserved rootMemory f.callee.declaration.type
                  (relation R continuation.callContinuation targetLocals rootAllocation))
                f.callee.code [] none [premise]) :
    ∀ name arguments state finalState result,
      Source.closedCall (rt := CertiLean.Runtime.model primitives) [f.callee.declaration] base
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State), pre name arguments state →
          f.StartRunsAt [f.callee.declaration] signature
            (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) premise primitives
            projectionIds name arguments state finalState result := by
  intro name arguments state finalState result closed reserved rootMemory callPre shaped below same
  have single : ∀ {g}, g ∈ [f] → g = f := fun member => List.mem_singleton.1 member
  exact (startRunsAt_of_members [f]
    (fun _ member _ gMember _ => by rw [List.mem_singleton.1 member, single gMember])
    (fun _ gMember => by rw [single gMember]; exact primitiveCalls) jumps
    (frameType := fun _ => frameType) (invariant := fun _ => invariant)
    (Q := fun _ _ _ _ _ => True)
    (fun R closedR _ gMember => by rw [single gMember]; exact restrict R closedR)
    (fun _ gMember => by rw [single gMember]; exact entered) opens
    (fun R closedR runs _ gMember => by
      rw [single gMember]
      exact ⟨fun reserved rootMemory =>
          body R closedR reserved rootMemory fun _ _ _ _ _ call callPre shaped below same =>
            (runs _ _ _ _ _ call f List.mem_cons_self same callPre).2 reserved rootMemory shaped
              below same,
        fun _ _ _ _ _ _ _ _ => trivial⟩)
    name arguments state finalState result closed f List.mem_cons_self same callPre).2
    reserved rootMemory shaped below same

/--
**The runs of the closed calls of the module of `f` from `_start` at a precondition, at an entry
premise**: `startRunsAt_of_closedCall` where the closed calls run from `_start` only at the
precondition `pre` on their caller state and argument values, the body needs the runs of the calls
of `R` only at `pre`, and the body runs on the states of an invariant `invariant` that holds at
the bound entry state of every call at `pre` with the heap-shape invariant (`entered`). It is
`startRunsAt_of_restricted` at the shaped calls (`shapedCalls`), to which the run of a closed call
is restricted (`HeapInvariant.exec_shapedCalls`).
-/
theorem startRunsAt_of_closedCallPre (f : SelfTailCallee program runtime)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise) {frameType : Expr}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {invariant : CertiLean.Runtime.State → Prop}
    (entered :
      ∀ arguments state entryState,
        state.HeapBelowNext → pre f.callee.declaration.name arguments state →
          bindParams
              (CertiLean.Runtime.model
                (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
              f.callee.declaration.params.toList arguments (Source.Model.enter state) =
            some entryState →
            HeapInvariant (signature.locals f.callee.declaration.name) entryState →
              invariant entryState)
    {relation :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult
          (CertiLean.Runtime.model
            { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
              call := shapedCalls [f.callee.declaration] signature R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {R : Source.CallRel
            (CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {result : CertiLean.Runtime.Value}
        {bodyState : CertiLean.Runtime.State}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation R continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    (body :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          (∀ name arguments state finalState result, R name arguments state finalState result →
            pre name arguments state → f.StartRunsAt [f.callee.declaration] signature
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) premise
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
              projectionIds name arguments state finalState result) →
          ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
            (bodyState : CertiLean.Runtime.State),
            ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
                f.callee.lowered.function targetLocals →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType⟩)
                (some invariant) program runtime
                { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
                  call := shapedCalls [f.callee.declaration] signature R }
                projectionIds f.callee.directContext f.callee.lowered continuation continuation
                targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
                (FramedResultRelation reserved rootMemory f.callee.declaration.type
                  (relation R continuation.callContinuation targetLocals rootAllocation))
                f.callee.code [] none [premise]) :
    ∀ name arguments state finalState result,
      Source.closedCall
          (rt := CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
          [f.callee.declaration]
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State), pre name arguments state →
          f.StartRunsAt [f.callee.declaration] signature
            (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) premise
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
            projectionIds name arguments state finalState result :=
  f.startRunsAt_of_restricted primitiveCalls jumps
    (restricted := shapedCalls [f.callee.declaration] signature)
    (fun R closedR _ _ _ _ _ shaped below bound execution =>
      HeapInvariant.exec_shapedCalls
        (primitives :=
          { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
            call := R })
        (result := signature.result f.callee.declaration.name) literal ⟨boxing.box, boxing.unbox⟩
        (CallsShaped.mono closedR (closedCall_callsShaped literal boxing primitiveShaped module))
        execution (module _ (List.mem_singleton.mpr rfl) _ f.callee.value)
        (HeapInvariant.bindParams_enter (shaped _ (List.mem_singleton.mpr rfl) rfl) below bound))
    (fun _ _ _ shaped below callPre bound =>
      entered _ _ _ below callPre bound
        (HeapInvariant.bindParams_enter (shaped _ (List.mem_singleton.mpr rfl) rfl) below bound))
    opens body

/--
**The runs of the closed calls of the module of `f` from `_start`, at an entry premise.** For the
module `[f.callee.declaration]` over `primitives` with the partial applications at its arity,
whose bodies pass the shape check (`module`) and whose primitives preserve the shapes
(`primitiveShaped`, `literal`, `boxing`) and do not call the declaration's name
(`primitiveCalls`), for every entry premise `premise` that survives a step that keeps the heap
(`jumps`, `KeepsJumpUp`) and every family `relation` of result relations, one per call relation,
that relates a returned result only to a `returning` state of the continuation in a final world
with `premise` (`opens`), every closed call is in `f.StartRunsAt … premise` at every root frame
of the declaration's type, when, for every call relation `R` of closed calls whose calls are in
`StartRunsAt`, the body of `f` under the shaped calls of `R` is a located recursive simulation (at
every root frame type `frameType`, which its premises do not read) on the states of the
heap-shape invariant, from every located entry with `premise`, with the result relation
`relation R` framed at the declaration's type (`body`). By `Source.closedCall_induction`: the run
of a closed call is restricted to shaped calls (`HeapInvariant.exec_shapedCalls`), and
`startRunsAt_of_locatedOn` gives its runs from the body at the calls of the induction. It is
`startRunsAt_of_closedCallPre` at the precondition `True` and the heap-shape invariant.
-/
theorem startRunsAt_of_closedCall (f : SelfTailCallee program runtime)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise) {frameType : Expr}
    {relation :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult
          (CertiLean.Runtime.model
            { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
              call := shapedCalls [f.callee.declaration] signature R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {R : Source.CallRel
            (CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {result : CertiLean.Runtime.Value}
        {bodyState : CertiLean.Runtime.State}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation R continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    (body :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          (∀ name arguments state finalState result, R name arguments state finalState result →
            f.StartRunsAt [f.callee.declaration] signature
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) premise
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
              projectionIds name arguments state finalState result) →
          ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
            (bodyState : CertiLean.Runtime.State),
            ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
                f.callee.lowered.function targetLocals →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType⟩)
                (some (HeapInvariant (signature.locals f.callee.declaration.name))) program
                runtime
                { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
                  call := shapedCalls [f.callee.declaration] signature R }
                projectionIds f.callee.directContext f.callee.lowered continuation continuation
                targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
                (FramedResultRelation reserved rootMemory f.callee.declaration.type
                  (relation R continuation.callContinuation targetLocals rootAllocation))
                f.callee.code [] none [premise]) :
    ∀ name arguments state finalState result,
      Source.closedCall
          (rt := CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
          [f.callee.declaration]
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          f.StartRunsAt [f.callee.declaration] signature
            (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) premise
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
            projectionIds name arguments state finalState result :=
  fun name arguments state finalState result closed reserved rootMemory =>
    f.startRunsAt_of_closedCallPre literal boxing primitiveShaped primitiveCalls module jumps
      (pre := fun _ _ _ => True) (fun _ _ _ _ _ _ held => held) opens
      (fun R closedR reserved rootMemory runs =>
        body R closedR reserved rootMemory fun name arguments state finalState result call =>
          runs name arguments state finalState result call trivial)
      name arguments state finalState result closed reserved rootMemory trivial

/--
**The claim of a counted self tail recursive body with object `cases` and increments, at a call
table (claim level (1)).** A body of the generated function of `f` certified by
`CountedShapedReadyWith … true` (its `body` arms may make self tail calls) for the module
`[f.callee.declaration]` over `primitives` with the partial applications at its arity and the
function map `functions` of its call table, whose closed calls are counted runs at headroom 0
(`refined`: every call relation of closed calls is `CountedCallsRefine` over `functions`), at
the parameter shapes of the
declaration under `signature` (`ready`), in a module whose bodies pass the shape check
(`module`), whose primitives preserve the shapes (`primitiveShaped`, `literal`, `boxing`), do
not call the declaration's name (`primitiveCalls`) and keep counted objects counted (`keeps`), and
whose leaves pass the setter check (`guarded`), refines in the model of its closed calls from
every caller memory with the counts (`CountedShapedCallRefines`). Every closed call is in
`f.StartRunsAt … (CountsReady 0)` at every root frame of the declaration's type
(`startRunsAt_of_closedCall` at `KeepsJump.up` of `CountsReady.keepsJump` and
`CountedResultRelation`, by
`CountedResultRelation.exists_returning`): the body is `CountedShapedReadyWith.countedRecursive`
whose self tail calls restart by `restartAt_of_shapedCalls` at the calls of the induction. The top
call is `CountedClightCallRun.of_countedReturnRecursive` at the same body under the shaped closed
calls.
-/
theorem countedShapedCallRefinesWith (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {functions : Name → Option Clight.Function}
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CountedCallsRefine program runtime projectionIds [f.callee.declaration] functions 0 R)
    (unmapped : functions f.callee.declaration.name = none)
    {leaf : Code .impure → Prop}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee (signature.locals f.callee.declaration.name) true leaf f.callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).KeepsCounted)
    (guarded : ∀ code, leaf code → Runtime.setsGuarded true [] [] code = true) :
    CountedShapedCallRefines program runtime projectionIds primitives
      (signature.locals f.callee.declaration.name) f.callee.lowered.function f.callee.declaration
      f.callee.code := by
  have knot :=
    f.startRunsAt_of_closedCall literal boxing primitiveShaped primitiveCalls module
      (KeepsJump.up (CountsReady.keepsJump 0)) (frameType := default)
      (relation := fun R continuation targetLocals rootAllocation =>
        CountedResultRelation program runtime
          { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
            call := shapedCalls [f.callee.declaration] signature R }
          projectionIds continuation targetLocals rootAllocation 0)
      (fun related => by
        obtain ⟨targetValue, finalMemory, target_eq, -, finalAllocation, extension, finalRelation,
            counts, valueRelated⟩ := CountedResultRelation.exists_returning related
        exact ⟨targetValue, finalMemory, target_eq, finalAllocation, extension, finalRelation,
          counts, valueRelated⟩)
      fun R closedR reserved rootMemory runs _ _ _ _ _ allocated =>
        ready.countedRecursive checkedProgramInput baseContext_eq
          (refined _ fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
          (CallsRefineWith.entries_of_unmapped
            (run := fun function resultTyped arguments state finalState result =>
                CountedClightCallRun program runtime projectionIds function resultTyped 0 0
                  arguments state finalState result)
            (fun _ member => by rw [List.mem_singleton.1 member]; exact unmapped)
            (refined _ fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1))
          (fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
          (keeps.closedCall fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1) guarded
          f.callee.returnTypesReady allocated
          (fun _ _ argumentArray resultId =>
            f.restartAt_of_shapedCalls (KeepsJump.up (CountsReady.keepsJump 0))
              (fun _ _ _ held => held _ List.mem_cons_self) runs
              (fun extension related counts valueRelated =>
                ⟨rfl, _, extension, related, counts, valueRelated⟩)
              argumentArray resultId)
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine CountedClightCallRun.of_heapBelowNext fun below => ?_
  have restricted :=
    HeapInvariant.exec_shapedCalls
      (primitives := primitives.closeCalls [f.callee.declaration])
      (result := signature.result f.callee.declaration.name) literal ⟨boxing.box, boxing.unbox⟩
      (closedCall_callsShaped literal boxing primitiveShaped module) execution
      (module _ (List.mem_singleton.mpr rfl) _ f.callee.value)
      (HeapInvariant.bindParams_enter shaped below bound)
  refine CountedClightCallRun.of_countedReturnRecursive f.callee
    (primitives :=
      { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
        call := shapedCalls [f.callee.declaration] signature
          (primitives.closeCalls [f.callee.declaration]).call })
    (fact := HeapInvariant (signature.locals f.callee.declaration.name))
    (fun _ allocated _ reserved rootMemory => ?_)
    ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
        (shapedCalls [f.callee.declaration] signature
          (primitives.closeCalls [f.callee.declaration]).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
        (primitives.closeCalls [f.callee.declaration]).call _ _ _).symm.trans bound))
    (SourceStateTyped.of_bindParams f.callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (HeapInvariant.bindParams_enter shaped below bound) restricted
  intro valid avoids frontier unreserved _ _ _ _ _ located counts holds typed extension preserved
    run
  exact
    ready.countedRecursive checkedProgramInput baseContext_eq
      (refined _ fun _ _ _ _ _ call => call.1)
      (CallsRefineWith.entries_of_unmapped
        (run := fun function resultTyped arguments state finalState result =>
            CountedClightCallRun program runtime projectionIds function resultTyped 0 0 arguments
              state finalState result)
        (fun _ member => by rw [List.mem_singleton.1 member]; exact unmapped)
        (refined _ fun _ _ _ _ _ call => call.1))
      (fun _ _ _ _ _ call => call.1) (keeps.closedCall fun _ _ _ _ _ call => call.1) guarded
      f.callee.returnTypesReady allocated
      (fun _ _ argumentArray resultId =>
        f.restartAt_of_shapedCalls (KeepsJump.up (CountsReady.keepsJump 0))
          (fun _ _ _ held => held _ List.mem_cons_self)
          (fun _ _ _ _ _ call => knot _ _ _ _ _ call reserved rootMemory)
          (fun extension related counts valueRelated =>
            ⟨rfl, _, extension, related, counts, valueRelated⟩)
          argumentArray resultId)
      valid avoids frontier unreserved located counts typed holds extension preserved run

/--
**The claim of a counted self tail recursive body with object `cases` and increments (claim level
(1)).** `countedShapedCallRefinesWith` at the empty call table, whose function map maps no name
(`CountedCallsRefine.of_none`): a body of the generated function of `f` certified by
`CountedShapedReadyWith … true` for the module `[f.callee.declaration]` over `primitives` with the
partial applications at its arity and the empty call table, at the parameter shapes of the
declaration under `signature` (`ready`), in a module whose bodies pass the shape check (`module`),
whose primitives preserve the shapes (`primitiveShaped`, `literal`, `boxing`), do not call the
declaration's name (`primitiveCalls`) and keep counted objects counted (`keeps`), and whose leaves
pass the setter check (`guarded`), refines in the model of its closed calls from every caller
memory with the counts (`CountedShapedCallRefines`).
-/
theorem countedShapedCallRefines (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {leaf : Code .impure → Prop}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) (fun _ => none)
        f.callee (signature.locals f.callee.declaration.name) true leaf f.callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).KeepsCounted)
    (guarded : ∀ code, leaf code → Runtime.setsGuarded true [] [] code = true) :
    CountedShapedCallRefines program runtime projectionIds primitives
      (signature.locals f.callee.declaration.name) f.callee.lowered.function f.callee.declaration
      f.callee.code :=
  f.countedShapedCallRefinesWith checkedProgramInput baseContext_eq literal boxing primitiveShaped
    primitiveCalls module (fun _ _ => CountedCallsRefine.of_none) rfl ready keeps guarded

end

end SelfTailCallee

end CertiLean.CompCert.V318.Concrete.Runtime
