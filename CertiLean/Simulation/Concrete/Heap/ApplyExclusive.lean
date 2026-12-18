/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ApplyShared
import CertiLean.Simulation.Concrete.Heap.CallFrame

/-!
# The ownership contract of a saturating closure application

An exclusive application (`exclusiveApplyClosure call`, `lean_apply_n` at a closure whose count is
an exclusive 1) calls the function of the closure on its fixed arguments and the new arguments
while the closure cell is still allocated, and frees the cell after the call without touching the
fixed arguments, which the call consumed. This module gives it the ownership contract
`ApplyContractWith` from the call contract `CallContractWith` and the frame law `CallFrameOut` of
`call`, and joins it with the shared case:

* `ApplyContractWith.exclusive`: under `CallContractWith heap` and `CallFrameOut call`, at every
  heap condition `heap` that a synchronous release keeps and whose closures are `ClosureTyped`,
  the exclusive application of `call` satisfies `ApplyContractWith heap cost`. The closure is the
  sole holder of its cell, so no object reaches the cell and no fixed argument is the cell; the
  frame law runs the call from the state where the closure is released (its fixed arguments handed
  to the call), and the cell freed after the call is the one the frame law puts back.
* `ApplyContractWith.saturating`: the same for every saturating application
  (`saturatingApplyClosure call`), with `ApplyContractWith.shared` at the shared case;
  `ApplyContractWith.saturatingKind` is its case at `State.KindHeap kind` with
  `State.AllPayloads (ClosureTyped signature objects cost)`.

All three hold for every call relation, signature, heap condition, cost and state.
`closedCall_frameKeep` and `CallFrameKeep.frameOut` give the frame law for the closed calls of
every program.
-/

namespace CertiLean.Runtime

open Lean

/-- **The ownership contract of an exclusive closure application.** Under the call contract
`CallContractWith heap` and the frame law `CallFrameOut` of `call`, at every heap condition `heap`
that every synchronous release keeps (`keepsRelease`) and whose objects have `ClosureTyped`
payloads (`typed`), the exclusive application of `call` satisfies `ApplyContractWith heap cost`:
the call runs as from the state where the closure is released, at `Entry` for its fixed arguments,
the new arguments and the frame, and freeing the cell after the call gives back its result. -/
theorem ApplyContractWith.exclusive {heap : State → Prop}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop} {cost : Nat}
    (contract : CallContractWith heap signature objects call) (frameLaw : CallFrameOut call)
    (keepsRelease : ∀ {worklist worklist' : List Value} {state later : State}, heap state →
      SynchronousRelease worklist state worklist' later → heap later)
    (typed : ∀ {state : State} {address : Address} {object : HeapObject}, heap state →
      state.heap address = some object → ClosureTyped signature objects cost object.payload) :
    ApplyContractWith heap cost (exclusiveApplyClosure call) := by
  intro closure arguments state state' result frame headroom run entry scope fits allocated
    boxed bounded
  obtain ⟨address, object, function, fixedArgs, returnState, rfl, lookup, single, payload, _,
    _, called, rfl⟩ := run
  have closureTyped := typed scope.2 lookup
  rw [payload] at closureTyped
  obtain ⟨calleeCost, signed, within, objectResult⟩ := closureTyped
  obtain ⟨fixed, synchronous, present⟩ := scope.1 _ _ lookup
  have fixedEq := synchronous
  rw [payload] at fixedEq
  simp only [Payload.synchronousChildren?, Option.some.injEq] at fixedEq
  subst fixedEq
  rw [List.cons_append] at entry
  -- the closure is the sole holder of its cell
  have atCell := entry.covers address object 1 lookup (by rw [single]; rfl)
  rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at atCell
  simp only [ownedAddressCount_nil] at atCell
  have tokensAway : ∀ value ∈ arguments ++ frame, value ≠ .heap address := by
    intro value member same
    subst same
    have := ownedAddressCount_pos_of_mem member
    omega
  have away : ∀ value ∈ fixedArgs ++ arguments, value ≠ .heap address := by
    intro value member same
    subst same
    rcases List.mem_append.mp member with held | argument
    · have := Source.Ownership.Invariant.heapOwnedCount_pos_of_mem entry.below lookup synchronous
        held
      omega
    · exact tokensAway _ (List.mem_append_left _ argument) rfl
  have noEdges : state.heapOwnedCountExcept [address] address = 0 := by
    have le := Heap.ownedCountUpToExcept_le state.heap [address] state.next address
    have count : state.heapOwnedCount address = state.heap.ownedCountUpTo state.next address := rfl
    show state.heap.ownedCountUpToExcept [address] state.next address = 0
    omega
  obtain ⟨erased', erasedRun, gone, _, rfl⟩ :=
    frameLaw function (fixedArgs ++ arguments) state returnState result address object lookup
      entry.below away noEdges (fun holder found _ lookupH =>
        let ⟨children, synchronous, _⟩ := scope.1 holder found lookupH
        ⟨children, synchronous⟩) called
  rw [State.eraseObject_insert_of_none gone]
  -- the release of the closure hands its fixed arguments to the call
  have release : SynchronousRelease [.heap address] state (fixedArgs ++ [])
      (state.eraseObject address) :=
    .tail (.final lookup (by rw [single]; exact .singleThreaded) synchronous) (.refl _ _)
  have released := release.preserves_covers entry.below entry.covers_cons
  have erasedOther : ∀ {target}, target ≠ address →
      (state.eraseObject address).heap target = state.heap target :=
    fun other => Heap.erase_other state.heap address _ other
  have presentErased : ∀ value ∈ fixedArgs ++ arguments,
      Source.Ownership.Invariant.PresentValue (state.eraseObject address) value := by
    intro value member
    have presentState : Source.Ownership.Invariant.PresentValue state value := by
      rcases List.mem_append.mp member with held | argument
      · exact present value held
      · match value, boxed value (List.mem_cons_of_mem _ argument) with
        | .tagged _, _ => trivial
        | .heap target, _ => exact allocated target (List.mem_cons_of_mem _ argument)
        | .scalar scalar, notScalar => exact absurd rfl (notScalar scalar)
    exact presentState.eraseObject fun target same equal => away value member (by rw [same, equal])
  have erasedEntry : Source.Ownership.Invariant.Entry
      (ownedArguments (List.replicate (fixedArgs.length + arguments.length) false)
        (fixedArgs ++ arguments) ++ frame)
      (state.eraseObject address) (state.eraseObject address) := by
    rw [← List.length_append, ownedArguments_replicate_false]
    refine Source.Ownership.Invariant.Entry.refl (release.preserves_heapBelowNext entry.below)
      ?_ ?_
    · intro target found references lookupT counted
      have bound := released target found references lookupT counted
      simp only [ownedAddressCount_append, ownedAddressCount_nil] at bound ⊢
      omega
    · intro target member
      rcases List.mem_append.mp member with inCall | inFrame
      · exact presentErased _ inCall
      · have other : target ≠ address := fun same =>
          tokensAway _ (List.mem_append_right _ inFrame) (by rw [same])
        rw [erasedOther other]
        exact entry.live target (List.mem_cons_of_mem _ (List.mem_append_right _ inFrame))
  have boxed' : ObjectArgumentsBoxed (objects function).1 (fixedArgs ++ arguments) := by
    intro value member scalar same
    subst same
    exact presentErased _ (List.of_mem_zip member).2
  obtain ⟨readsCalled, entryCalled, childrenCalled, heapCalled, fitsCalled, resultBoxed⟩ :=
    contract function _ calleeCost (fixedArgs ++ arguments) (state.eraseObject address) erased'
      result frame headroom signed erasedRun erasedEntry
      ⟨release.childrenPresent entry.below entry.covers_cons scope.1,
        keepsRelease scope.2 release⟩
      ((CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.release fits release).mono
        (by omega))
      (fun target member => presentErased _ member) boxed' (by omega)
  exact ⟨fun fvarId => readsCalled fvarId, entryCalled, childrenCalled, heapCalled, fitsCalled,
    resultBoxed objectResult⟩

/-- **The ownership contract of a saturating closure application.** Under `CallContractWith heap`
and `CallFrameOut call`, at every heap condition `heap` that an increment by one with room for one
and every synchronous release keep and whose objects have `ClosureTyped` payloads, every saturating
application of `call`, exclusive or shared, satisfies `ApplyContractWith heap cost`. -/
theorem ApplyContractWith.saturating {heap : State → Prop}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop} {cost : Nat}
    (contract : CallContractWith heap signature objects call) (frameLaw : CallFrameOut call)
    (keepsIncrement : ∀ {value : Value} {state later : State}, heap state →
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit 1 state →
        Increment value 1 true false state later → heap later)
    (keepsRelease : ∀ {worklist worklist' : List Value} {state later : State}, heap state →
      SynchronousRelease worklist state worklist' later → heap later)
    (typed : ∀ {state : State} {address : Address} {object : HeapObject}, heap state →
      state.heap address = some object → ClosureTyped signature objects cost object.payload) :
    ApplyContractWith heap cost (saturatingApplyClosure call) := by
  intro closure arguments state state' result frame headroom run
  rcases run with exclusive | shared
  · exact ApplyContractWith.exclusive contract frameLaw keepsRelease typed closure arguments
      state state' result frame headroom exclusive
  · exact ApplyContractWith.shared contract keepsIncrement keepsRelease typed closure arguments
      state state' result frame headroom shared

/-- `ApplyContractWith.saturating` at the heap condition `State.KindHeap kind` with `ClosureTyped`
payloads, which an increment with room and every synchronous release keep. -/
theorem ApplyContractWith.saturatingKind {kind : Payload → Prop}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop} {cost : Nat}
    (contract : CallContractWith
      (fun state => state.KindHeap kind ∧ state.AllPayloads (ClosureTyped signature objects cost))
      signature objects call) (frameLaw : CallFrameOut call) :
    ApplyContractWith
      (fun state => state.KindHeap kind ∧ state.AllPayloads (ClosureTyped signature objects cost))
      cost (saturatingApplyClosure call) :=
  ApplyContractWith.saturating contract frameLaw
    (fun holds fits step => State.KindHeap.incrementTyped holds fits step)
    (fun holds release => State.KindHeap.releaseTyped holds release)
    (fun holds lookup => holds.2 _ _ lookup)

end CertiLean.Runtime
