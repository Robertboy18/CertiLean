/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.ApplyContract
public import CertiLean.Simulation.Concrete.Heap.Covered.Run
public import CertiLean.Simulation.Contract.Increment
public import CertiLean.Source.ClosureApplication.Shared
public import CertiLean.Source.Ownership.Final
public import CertiLean.Source.Ownership.ResetEntry

/-!
# The ownership contract of a shared closure application

A shared application (`sharedApplyClosure call`, `lean_apply_n` at a closure whose count is not
an exclusive 1) increments the fixed arguments of the closure, releases the closure once, and calls
its function on the fixed arguments and the new arguments. This module gives it the
ownership contract `ApplyContractWith` from the call contract `CallContractWith` of `call`:

* `State.AllPayloads kind state`: every object of `state`, counted or not, has a payload of kind
  `kind`; `increment`, `increments`, `release` and `write` keep it.
* `ClosureTyped signature objects cost payload`: a closure payload names a function that
  `signature` gives owned parameters at the arity of the closure and an increment cost that,
  added to the number of fixed arguments, is at most `cost`, and that `objects` gives an object
  result; every other payload is `ClosureTyped`.
* `Increments.entry`: the increments of `values` from a state at `Entry` for `tokens` give `Entry`
  for `values ++ tokens` at the final state, keep `ChildrenPresent`, every heap condition that one
  increment with room keeps, the reads, and use room for `values.length`.
* `ApplyContractWith.shared`: under `CallContractWith heap`, at every heap condition `heap` that
  an increment with room and a synchronous release keep and whose closures are `ClosureTyped`,
  the shared application of `call` satisfies `ApplyContractWith heap cost`.
* `State.KindHeap.incrementTyped`, `State.KindHeap.releaseTyped`: an increment with room and every
  synchronous release keep `State.KindHeap kind` with `State.AllPayloads typed`.

All hold for every call relation, signature, heap condition, cost and state.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- Every object of `state`, counted or not, has a payload of kind `kind`. -/
def State.AllPayloads (kind : Payload → Prop) (state : State) : Prop :=
  ∀ address object, state.heap address = some object → kind object.payload

/-- An increment keeps `State.AllPayloads`: it changes counts only. -/
theorem State.AllPayloads.increment {kind : Payload → Prop} {value : Value} {count : Nat}
    {check persistent : Bool} {state later : State} (all : state.AllPayloads kind)
    (step : Increment value count check persistent state later) : later.AllPayloads kind :=
  fun _ _ lookup =>
    have ⟨_, before, same⟩ := step.payloads lookup
    same ▸ all _ _ before

/-- A synchronous release keeps `State.AllPayloads`: it lowers counts and frees objects. -/
theorem State.AllPayloads.release {kind : Payload → Prop} {worklist worklist' : List Value}
    {state state' : State} (hrelease : SynchronousRelease worklist state worklist' state')
    (all : state.AllPayloads kind) : state'.AllPayloads kind :=
  hrelease.keeps (keep := State.AllPayloads kind)
    (fun all lookup _ => fun _ _ found =>
      have ⟨_, before, same⟩ := State.payloads_replaceObject lookup _ found
      same ▸ all _ _ before)
    (fun address all => State.forall_eraseObject (kind := fun object => kind object.payload) all
      address)
    all

/-- Writing a local keeps `State.AllPayloads`. -/
theorem State.AllPayloads.write {kind : Payload → Prop} {state : State}
    (all : state.AllPayloads kind) (fvarId : FVarId) (value : Value) :
    (state.write fvarId value).AllPayloads kind :=
  all

/-- A closure payload names a function with owned parameters at the arity of the closure in
`signature`, whose increment cost plus the number of fixed arguments is at most `cost`, and with an
object result in `objects`; every other payload is `ClosureTyped`. -/
def ClosureTyped (signature : Name → Option (List Bool × Nat)) (objects : Name → List Bool × Bool)
    (cost : Nat) : Payload → Prop
  | .closure function arity fixedArgs =>
      ∃ calleeCost, signature function = some (List.replicate arity false, calleeCost) ∧
        fixedArgs.length + calleeCost ≤ cost ∧ (objects function).2 = true
  | _ => True

/-- At owned borrow flags every argument is owned. -/
theorem ownedArguments_replicate_false {α : Type} :
    ∀ (arguments : List α), ownedArguments (List.replicate arguments.length false) arguments =
      arguments
  | [] => rfl
  | argument :: arguments => by
      have rest := ownedArguments_replicate_false arguments
      unfold ownedArguments at rest ⊢
      simpa [List.replicate_succ, List.zip_cons_cons] using rest

/-- The increments of `values` from a state at `Entry` for `tokens` (at the state itself), with
present synchronous children, a heap condition `heap` that every increment by one with room for one
keeps (`keeps`), and room for `headroom + values.length`, reach a state at `Entry` for
`values ++ tokens`, with present synchronous children, `heap`, room for `headroom` and the same
reads. -/
theorem Increments.entry {heap : State → Prop} {values tokens : List Value} {state final : State}
    {headroom : Nat} (steps : Increments values state final)
    (keeps : ∀ {value : Value} {state later : State}, heap state →
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit 1 state →
        Increment value 1 true false state later → heap later)
    (entry : Source.Ownership.Invariant.Entry tokens state state)
    (children : Source.Ownership.Invariant.ChildrenPresent state) (holds : heap state)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + values.length)
      state) :
    Source.Ownership.Invariant.Entry (values ++ tokens) final final ∧
      Source.Ownership.Invariant.ChildrenPresent final ∧ heap final ∧
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom final ∧
      ∀ fvarId, final.read fvarId = state.read fvarId := by
  induction steps generalizing tokens with
  | nil => exact ⟨entry, children, holds, fits, fun _ => rfl⟩
  | @cons value values state middle final first _ ih =>
      have fits' : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit
          (headroom + values.length + 1) state := by
        simpa [List.length_cons, Nat.add_assoc] using fits
      have incremented := Source.Ownership.Invariant.Entry.increment entry first
      have done := ih (tokens := List.replicate 1 value ++ tokens)
        (Source.Ownership.Invariant.Entry.refl incremented.below incremented.covers
          incremented.live)
        (children.increment first)
        (keeps holds (fits'.mono (by omega)) first) (fits'.increment first)
      refine ⟨done.1.perm ?_, done.2.1, done.2.2.1, done.2.2.2.1, fun fvarId => ?_⟩
      · simp only [List.replicate_one, List.cons_append]
        exact List.perm_middle
      · rw [done.2.2.2.2 fvarId]
        exact Increment.preserves_read _ _ _ _ _ _ first fvarId

/-- The ownership contract of the shared application of a call relation `call` under its call
contract `CallContractWith heap`, at every heap condition `heap` that an increment by one with room
for one keeps (`keepsIncrement`), that every synchronous release keeps (`keepsRelease`) and whose
objects have `ClosureTyped` payloads (`typed`): the increments of the fixed arguments add them to
`Entry` and use room for their number, the release of the closure takes it out of `Entry`, and the
call consumes the fixed and the new arguments and leaves `Entry` for the result and the frame. -/
theorem ApplyContractWith.shared {heap : State → Prop}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop} {cost : Nat}
    (contract : CallContractWith heap signature objects call)
    (keepsIncrement : ∀ {value : Value} {state later : State}, heap state →
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit 1 state →
        Increment value 1 true false state later → heap later)
    (keepsRelease : ∀ {worklist worklist' : List Value} {state later : State}, heap state →
      SynchronousRelease worklist state worklist' later → heap later)
    (typed : ∀ {state : State} {address : Address} {object : HeapObject}, heap state →
      state.heap address = some object → ClosureTyped signature objects cost object.payload) :
    ApplyContractWith heap cost (sharedApplyClosure call) := by
  intro closure arguments state state' result frame headroom run entry scope fits allocated
    boxed bounded
  obtain ⟨address, object, function, fixedArgs, incremented, released, rfl, lookup, _,
    payload, _, _, increments, release, called⟩ := run
  have closureTyped := typed scope.2 lookup
  rw [payload] at closureTyped
  obtain ⟨calleeCost, signed, within, objectResult⟩ := closureTyped
  obtain ⟨fixed, synchronous, present⟩ := scope.1 _ _ lookup
  rw [payload] at synchronous
  simp only [Payload.synchronousChildren?, Option.some.injEq] at synchronous
  subst synchronous
  obtain ⟨entered, childrenEntered, heapEntered, fitsEntered, readsEntered⟩ :=
    increments.entry keepsIncrement entry scope.1 scope.2
      (headroom := headroom + calleeCost) (fits.mono (by omega))
  have perm : (fixedArgs ++ (Value.heap address :: arguments ++ frame)).Perm
      (Value.heap address :: (ownedArguments
        (List.replicate (fixedArgs.length + arguments.length) false)
        (fixedArgs ++ arguments) ++ frame)) := by
    rw [← List.length_append, ownedArguments_replicate_false]
    simp only [List.append_assoc, List.cons_append]
    exact List.perm_middle
  have presentAll : ∀ value ∈ fixedArgs ++ arguments,
      Source.Ownership.Invariant.PresentValue incremented value := by
    intro value member
    rcases List.mem_append.mp member with held | argument
    · exact (present value held).increments increments
    · refine Source.Ownership.Invariant.PresentValue.increments ?_ increments
      match value, boxed value (List.mem_cons_of_mem _ argument) with
      | .tagged _, _ => trivial
      | .heap address', _ => exact allocated address' (List.mem_cons_of_mem _ argument)
      | .scalar scalar, notScalar => exact absurd rfl (notScalar scalar)
  have front := entered.perm perm
  have afterRelease := front.release release
  have releasedEntry := Source.Ownership.Invariant.Entry.refl afterRelease.below
    afterRelease.covers afterRelease.live
  have allocated' : ∀ address', Value.heap address' ∈ fixedArgs ++ arguments →
      (released.heap address').isSome := fun address' member =>
    releasedEntry.live address' (List.mem_append_left _ (by
      rw [← List.length_append, ownedArguments_replicate_false]
      exact member))
  have boxed' : ObjectArgumentsBoxed (objects function).1 (fixedArgs ++ arguments) := by
    intro value member scalar same
    subst same
    exact presentAll _ (List.of_mem_zip member).2
  obtain ⟨readsCalled, entryCalled, childrenCalled, heapCalled, fitsCalled, resultBoxed⟩ :=
    contract function _ calleeCost (fixedArgs ++ arguments) released state' result frame headroom
      signed called releasedEntry
      ⟨release.childrenPresent front.below front.covers_cons childrenEntered,
        keepsRelease heapEntered release⟩
      (CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.release fitsEntered release)
      allocated' boxed' (by omega)
  refine ⟨fun fvarId => ?_, entryCalled, childrenCalled, heapCalled, fitsCalled,
    resultBoxed objectResult⟩
  rw [readsCalled, release.preserves_read, readsEntered]

/-- An increment by one with room for one keeps `State.KindHeap kind` with payloads of kind
`typed`, for every kind, value and state. -/
theorem State.KindHeap.incrementTyped {kind typed : Payload → Prop} {value : Value}
    {state later : State} (holds : state.KindHeap kind ∧ state.AllPayloads typed)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit 1 state)
    (step : Increment value 1 true false state later) :
    later.KindHeap kind ∧ later.AllPayloads typed :=
  ⟨holds.1.increment step fun _ _ _ _ lookup single => by
      simpa [RefCount.IncrementFits, single] using fits _ _ lookup,
    holds.2.increment step⟩

/-- Every synchronous release keeps `State.KindHeap kind` with payloads of kind `typed`. -/
theorem State.KindHeap.releaseTyped {kind typed : Payload → Prop}
    {worklist worklist' : List Value} {state later : State}
    (holds : state.KindHeap kind ∧ state.AllPayloads typed)
    (release : SynchronousRelease worklist state worklist' later) :
    later.KindHeap kind ∧ later.AllPayloads typed :=
  ⟨holds.1.release release, holds.2.release release⟩

end CertiLean.Runtime
