/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.Run
import CertiLean.Source.Ownership.Values

/-!
# Persistent values as owned locals of the covered fact

A persistent value (`State.Persistent`: an address of an object with `m_rc = 0`, or no address)
owns no object that has a count, so the counts cover it whatever they are, and it is allocated.
It can therefore be a token of `Source.Ownership.Invariant.Entry` any number of times, and a local
that holds one can be an owned local of the covered fact: a call may take it at an owned or a
borrowed position, and a `return` may return it.

* `Source.Ownership.Invariant.Entry.append_persistent`: persistent values added to the tokens keep
  `Entry` (through `ownedAddressCount_eq_zero_of_persistent`).
* `OwnedLocalsCovered.write_persistent`: binding a persistent value to a local that no owned local
  names adds that local to the owned locals.
* `OwnedLocalsCovered.sharePersistent`: an owned local that holds a persistent value may be owned
  any number of times more; `OwnedLocalsCovered.write_persistentShared` binds such a local with
  `copies + 1` owned copies.
* `CoveredFact.write_persistent` and `CoveredFact.write_persistentShared`: the same for the covered
  fact, with the heap scope (`ChildrenPresent`, `State.CascadeHeap`) kept by the write.

These hold for every state and every persistent value: in particular for the reads of statics
whose values the module initializer marked persistent.
-/

namespace CertiLean.Source.Ownership.Invariant

open Lean
open CertiLean.Runtime

/-- Persistent values added in front of the tokens keep `Entry`: they own no object that has a
count (`ownedAddressCount_eq_zero_of_persistent`), and each address among them holds an object. -/
theorem Entry.append_persistent {tokens extra : List Runtime.Value}
    {logical counted : Runtime.State} (entry : Entry tokens logical counted)
    (persistent : ∀ value ∈ extra, counted.Persistent value) :
    Entry (extra ++ tokens) logical counted := by
  refine ⟨entry.rel, entry.below, fun address object references lookup counts => ?_,
    fun address member => ?_⟩
  · have covered := entry.covers address object references lookup counts
    have zero := ownedAddressCount_eq_zero_of_persistent lookup counts persistent
    simp only [ownedAddressCount_append] at covered ⊢
    omega
  · rcases List.mem_append.mp member with added | token
    · obtain ⟨object, lookup, -⟩ := persistent _ added address rfl
      simp [lookup]
    · exact entry.live address token

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.Runtime

open Lean

/-- Binding a persistent value to a local whose name no owned local has adds the local to the
owned locals of `OwnedLocalsCovered`, with the same frame. -/
theorem OwnedLocalsCovered.write_persistent {frame : List Value} {owned : List FVarId}
    {state : State} {localId : FVarId} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) (persistent : state.Persistent value) :
    OwnedLocalsCovered frame (localId :: owned) (state.write localId value) := by
  have written : (state.write localId value).read localId = some value := by
    simp [State.read, State.write]
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [List.filterMap_cons_some written, List.cons_append]
  exact Source.Ownership.Invariant.Entry.append_persistent (extra := [value]) (ready.write fresh)
    fun other member => by rw [List.mem_singleton.mp member]; exact persistent

/-- An owned local whose value is persistent on `OwnedLocalsCovered` may be owned `copies` more
times, with the same frame: the copies are persistent tokens (`Entry.append_persistent`). -/
theorem OwnedLocalsCovered.sharePersistent {frame : List Value} {owned : List FVarId}
    {state : State} {localId : FVarId} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (read : state.read localId = some value) (persistent : state.Persistent value)
    (copies : Nat) :
    OwnedLocalsCovered frame (List.replicate copies localId ++ owned) state := by
  have values : (List.replicate copies localId ++ owned).filterMap state.read =
      List.replicate copies value ++ owned.filterMap state.read := by
    rw [List.filterMap_append]
    congr 1
    induction copies with
    | zero => rfl
    | succ copies ih => rw [List.replicate_succ, List.filterMap_cons, read, ih, List.replicate_succ]
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [values, List.append_assoc]
  exact Source.Ownership.Invariant.Entry.append_persistent ready
    fun other member => by rw [List.eq_of_mem_replicate member]; exact persistent

/-- `OwnedLocalsCovered.write_persistent` with `copies` more copies of the new local in front: a
persistent value may be owned any number of times (`OwnedLocalsCovered.sharePersistent`). -/
theorem OwnedLocalsCovered.write_persistentShared {frame : List Value} {owned : List FVarId}
    {state : State} {localId : FVarId} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) (persistent : state.Persistent value)
    (copies : Nat) :
    OwnedLocalsCovered frame (List.replicate copies localId ++ localId :: owned)
      (state.write localId value) :=
  (ready.write_persistent fresh persistent).sharePersistent (by rw [State.read_write]; simp)
    persistent copies

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- Binding a persistent value to a local whose name no owned local has adds the local to the
owned locals of the covered fact, with the same frame. -/
theorem CoveredFact.write_persistent {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {state : CertiLean.Runtime.State} {localId : FVarId}
    {value : CertiLean.Runtime.Value} (holds : CoveredFact frame owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) (persistent : state.Persistent value) :
    CoveredFact frame (localId :: owned) (state.write localId value) :=
  ⟨holds.1.write_persistent fresh persistent, holds.2.1.write _ _, holds.2.2.write _ _⟩

/-- `CoveredFact.write_persistent` with `copies` more owned copies of the new local
(`OwnedLocalsCovered.write_persistentShared`). -/
theorem CoveredFact.write_persistentShared {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {state : CertiLean.Runtime.State} {localId : FVarId}
    {value : CertiLean.Runtime.Value} (holds : CoveredFact frame owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) (persistent : state.Persistent value)
    (copies : Nat) :
    CoveredFact frame (List.replicate copies localId ++ localId :: owned)
      (state.write localId value) :=
  ⟨holds.1.write_persistentShared fresh persistent copies, holds.2.1.write _ _,
    holds.2.2.write _ _⟩

end CertiLean.CompCert.V318.Concrete.Runtime
