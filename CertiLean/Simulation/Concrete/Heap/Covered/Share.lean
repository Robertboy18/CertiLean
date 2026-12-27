/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Locals

/-!
# Owned locals of values that are not heap references

A value that is not a heap reference (a scalar or a tagged value) owns no address
(`Value.ownedAddressCount`), so on `OwnedLocalsCovered` a local holding one may be owned any
number of times. For all states, frames and owned locals:

* `OwnedLocalsCovered.writeOwned`: writing a local whose name no owned local has, to a value that
  is not a heap reference, adds it in front of the owned locals, with the same frame.
* `OwnedLocalsCovered.share`: an owned local that reads such a value may be owned `copies` more
  times, with the same frame and state.
* `OwnedLocalsCovered.writeOwnedShared`: `writeOwned`, then `share`: `copies + 1` owned copies of
  the new local.

The covered body check (`checkCoveredBody`) gives a boxed-scalar `let` one owned copy per use of
its local as an argument of a full application or a constructor in the rest of the body, so the
constructors and calls that consume the local each find a copy.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- A local binding of a value that is not a heap reference (a scalar or a tagged value) on
`OwnedLocalsCovered`: writing a local whose name no owned local has adds it in front of the owned
locals, with the same frame, since the value owns no address (`Value.ownedAddressCount`). -/
theorem OwnedLocalsCovered.writeOwned {frame : List Value} {owned : List FVarId}
    {state : State} {localId : FVarId} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name)
    (unheaped : ∀ address, value ≠ .heap address) :
    OwnedLocalsCovered frame (localId :: owned) (state.write localId value) := by
  have entry : Source.Ownership.Invariant.Entry (_ ++ frame) _ _ :=
    ready.write (value := value) fresh
  have head : (state.write localId value).read localId = some value := by
    rw [State.read_write]
    simp
  have values : (localId :: owned).filterMap (state.write localId value).read =
      value :: owned.filterMap (state.write localId value).read := by
    rw [List.filterMap_cons, head]
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [values, List.cons_append]
  refine ⟨entry.rel, entry.below, fun address object references lookup count => ?_,
    fun address member => ?_⟩
  · have cover := entry.covers address object references lookup count
    have zero : value.ownedAddressCount address = 0 := by
      cases value with
      | heap candidate => exact absurd rfl (unheaped candidate)
      | tagged _ => rfl
      | scalar _ => rfl
    have split := ownedAddressCount_cons address value
      (owned.filterMap (state.write localId value).read ++ frame)
    omega
  · rcases List.mem_cons.mp member with same | rest
    · exact absurd same.symm (unheaped address)
    · exact entry.live address rest

/-- An owned local whose value is not a heap reference (a scalar or a tagged value) on
`OwnedLocalsCovered` may be owned `copies` more times, with the same frame: the value owns no
address (`Value.ownedAddressCount`), so the counts and the live tokens do not change. -/
theorem OwnedLocalsCovered.share {frame : List Value} {owned : List FVarId}
    {state : State} {localId : FVarId} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (read : state.read localId = some value)
    (unheaped : ∀ address, value ≠ .heap address) (copies : Nat) :
    OwnedLocalsCovered frame (List.replicate copies localId ++ owned) state := by
  have values : (List.replicate copies localId ++ owned).filterMap state.read =
      List.replicate copies value ++ owned.filterMap state.read := by
    rw [List.filterMap_append]
    congr 1
    induction copies with
    | zero => rfl
    | succ copies ih => rw [List.replicate_succ, List.filterMap_cons, read, ih, List.replicate_succ]
  have zero : ∀ address, value.ownedAddressCount address = 0 := by
    intro address
    cases value with
    | heap candidate => exact absurd rfl (unheaped candidate)
    | tagged _ => rfl
    | scalar _ => rfl
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [values, List.append_assoc]
  refine ⟨ready.rel, ready.below, fun address object references lookup count => ?_,
    fun address member => ?_⟩
  · have cover := ready.covers address object references lookup count
    rw [ownedAddressCount_append, ownedAddressCount_replicate, zero, Nat.mul_zero, Nat.zero_add]
    exact cover
  · rcases List.mem_append.mp member with copy | rest
    · exact absurd (List.eq_of_mem_replicate copy).symm (unheaped address)
    · exact ready.live address rest

/-- `OwnedLocalsCovered.writeOwned` with `copies` more copies of the new local in front: a value
that is not a heap reference may be owned any number of times (`OwnedLocalsCovered.share`). -/
theorem OwnedLocalsCovered.writeOwnedShared {frame : List Value} {owned : List FVarId}
    {state : State} {localId : FVarId} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name)
    (unheaped : ∀ address, value ≠ .heap address) (copies : Nat) :
    OwnedLocalsCovered frame (List.replicate copies localId ++ localId :: owned)
      (state.write localId value) :=
  (ready.writeOwned fresh unheaped).share (by rw [State.read_write]; simp) unheaped copies

end CertiLean.Runtime
