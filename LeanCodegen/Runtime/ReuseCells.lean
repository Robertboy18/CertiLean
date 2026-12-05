/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Ownership

/-!
# Ownership coverage with exclusive reuse cells

`State.Covers roots worklist` counts every synchronous heap edge. In the fast arm of the
`isShared` switch of `ExpandResetReuse` (`Source.Ownership.Check`), the projections of the
fields of the exclusive cell become owned while the cell still holds the fields: for an edge
`A → B` with count 1 at `B`, counting both the owned projection of `B` and the edge needs
`1 + 1 ≤ 1`. `State.CoversExcept cells roots worklist` is `State.Covers` in which the objects at
`cells`, the exclusive reuse cells, contribute no edges.

* `State.CoversExcept.covers_of_nil`: with no reuse cells it gives `State.Covers`.
* `State.Covers.coversExcept` (after `State.OwnershipBalanced.covers` for a balanced state): it
  is the `≤` generalization of `State.OwnershipBalanced` for every list of reuse cells.
* `State.CoversExcept.moveCell`: when an object below `next` becomes a reuse cell, any sublist of
  its synchronous children can be counted as roots instead.
* `State.Covers.coversExcept_ownedField`: an owned projection of a field of a new reuse cell.

`Source/Ownership/Holds.lean` relates the checker's states to `State.CoversExcept`.
-/

namespace LeanCodegen.Runtime

/-- Incoming synchronous heap edges to `target` from the addresses below `bound` that are not in
`cells`. -/
def Heap.ownedCountUpToExcept (heap : Heap) (cells : List Address) : Nat → Address → Nat
  | 0, _ => 0
  | bound + 1, target =>
      heap.ownedCountUpToExcept cells bound target +
        if bound ∈ cells then 0 else heap.ownedContribution bound target

/-- With no excepted addresses every edge counts. -/
theorem Heap.ownedCountUpToExcept_nil (heap : Heap) (bound target : Address) :
    heap.ownedCountUpToExcept [] bound target = heap.ownedCountUpTo bound target := by
  induction bound with
  | zero => rfl
  | succ bound ih => simp [Heap.ownedCountUpToExcept, ih]

/-- Excepting addresses only removes edges. -/
theorem Heap.ownedCountUpToExcept_le (heap : Heap) (cells : List Address)
    (bound target : Address) :
    heap.ownedCountUpToExcept cells bound target ≤ heap.ownedCountUpTo bound target := by
  induction bound with
  | zero => exact Nat.le_refl 0
  | succ bound ih =>
      simp only [Heap.ownedCountUpToExcept, Heap.ownedCountUpTo_succ]
      split <;> omega

/-- An excepted address at or above `bound` changes nothing below `bound`. -/
theorem Heap.ownedCountUpToExcept_cons_of_le (heap : Heap) (cells : List Address)
    (cell bound target : Address) (hbound : bound ≤ cell) :
    heap.ownedCountUpToExcept (cell :: cells) bound target =
      heap.ownedCountUpToExcept cells bound target := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
      have hlt : bound < cell := Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hbound
      have hne : bound ≠ cell := Nat.ne_of_lt hlt
      simp only [Heap.ownedCountUpToExcept, List.mem_cons, hne, false_or,
        ih (Nat.le_of_lt hlt)]

/-- Excepting one more address below `bound` removes exactly its edges. -/
theorem Heap.ownedCountUpToExcept_cons (heap : Heap) (cells : List Address)
    (cell bound target : Address) (hcell : cell < bound) (hfresh : cell ∉ cells) :
    heap.ownedCountUpToExcept cells bound target =
      heap.ownedContribution cell target +
        heap.ownedCountUpToExcept (cell :: cells) bound target := by
  induction bound with
  | zero => exact absurd hcell (Nat.not_lt_zero cell)
  | succ bound ih =>
      simp only [Heap.ownedCountUpToExcept]
      by_cases hlast : cell = bound
      · subst hlast
        rw [Heap.ownedCountUpToExcept_cons_of_le heap cells cell cell target (Nat.le_refl cell),
          ite_eq_left (List.mem_cons_self), ite_eq_right hfresh]
        omega
      · have hlt : cell < bound := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hcell) hlast
        have hne : bound ≠ cell := fun h => hlast h.symm
        rw [ih hlt]
        simp only [List.mem_cons, hne, false_or]
        omega

/-- Incoming synchronous heap edges to `target` from the objects of `state` whose addresses are
not in `cells`. -/
def State.heapOwnedCountExcept (state : State) (cells : List Address) (target : Address) : Nat :=
  state.heap.ownedCountUpToExcept cells state.next target

/-- Every counted object has at least as many references as owners among the remaining external
roots, the synchronous heap edges of the objects outside the reuse cells `cells`, and queued
decrements: `State.Covers` in which the reuse cells contribute no edges. An object without a
counted count (`count?` is `none`: uncounted or `stuck`) is not bounded. -/
def State.CoversExcept (state : State) (cells : List Address) (roots worklist : List Value) :
    Prop :=
  ∀ address object references,
    state.heap address = some object →
    object.header.references.count? = some references →
    ownedAddressCount address roots + state.heapOwnedCountExcept cells address +
        ownedAddressCount address worklist ≤
      references

/-- With no reuse cells, `State.CoversExcept` gives `State.Covers` (the converse is
`State.Covers.coversExcept` at `cells := []`). -/
theorem State.CoversExcept.covers_of_nil {state : State} {roots worklist : List Value}
    (h : state.CoversExcept [] roots worklist) : state.Covers roots worklist := by
  simpa only [State.CoversExcept, State.Covers, State.heapOwnedCountExcept,
    Heap.ownedCountUpToExcept_nil, State.heapOwnedCount] using h

/-- A covering state covers its owners for every list of reuse cells. -/
theorem State.Covers.coversExcept {state : State} {roots worklist : List Value}
    (hcovers : state.Covers roots worklist) (cells : List Address) :
    state.CoversExcept cells roots worklist := by
  intro address object references hlookup hreferences
  have hle := Heap.ownedCountUpToExcept_le state.heap cells state.next address
  have hcount := hcovers address object references hlookup hreferences
  unfold State.heapOwnedCount at hcount
  unfold State.heapOwnedCountExcept
  omega

/-- A sublist owns each address at most as often as the list. -/
theorem ownedAddressCount_le_of_sublist {moved values : List Value}
    (hsublist : moved.Sublist values) (address : Address) :
    ownedAddressCount address moved ≤ ownedAddressCount address values := by
  induction hsublist with
  | slnil => exact Nat.le_refl 0
  | cons _ _ ih =>
      simp only [ownedAddressCount_cons]
      omega
  | cons_cons _ _ ih =>
      simp only [ownedAddressCount_cons]
      omega

/-- When the object at `cell`, below `next` and not yet a reuse cell, becomes a reuse cell, a
sublist `moved` of its synchronous children can be counted as roots: the projections that the
fast arm of an `isShared` switch makes owned. -/
theorem State.CoversExcept.moveCell {state : State} {cells : List Address}
    {roots worklist moved children : List Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells roots worklist)
    (hlookup : state.heap cell = some object)
    (hchildren : object.payload.synchronousChildren? = some children)
    (hcell : cell < state.next) (hfresh : cell ∉ cells) (hmoved : moved.Sublist children) :
    state.CoversExcept (cell :: cells) (moved ++ roots) worklist := by
  intro address other references hother hreferences
  have hcount := hcovers address other references hother hreferences
  have hsplit :=
    Heap.ownedCountUpToExcept_cons state.heap cells cell state.next address hcell hfresh
  have hcontribution :
      state.heap.ownedContribution cell address = ownedAddressCount address children := by
    simp [Heap.ownedContribution, HeapObject.synchronousOwnedCount, hlookup, hchildren]
  have hle := ownedAddressCount_le_of_sublist hmoved address
  unfold State.heapOwnedCountExcept at hcount ⊢
  rw [ownedAddressCount_append]
  omega

/-- An owned projection of a field of a reuse cell: in a covering state, let the object at `cell`
(below `next`) have
`.heap field` among its synchronous children. Once `cell` is a reuse cell, the owned projection
`.heap field` is covered as a root, even when the count at `field` is 1. -/
theorem State.Covers.coversExcept_ownedField {state : State} {roots worklist children : List Value}
    {cell field : Address} {object : HeapObject}
    (hcovers : state.Covers roots worklist)
    (hlookup : state.heap cell = some object)
    (hchildren : object.payload.synchronousChildren? = some children)
    (hfield : Value.heap field ∈ children) (hcell : cell < state.next) :
    state.CoversExcept [cell] (.heap field :: roots) worklist :=
  (hcovers.coversExcept []).moveCell hlookup hchildren hcell List.not_mem_nil
    (List.singleton_sublist.mpr hfield)

end LeanCodegen.Runtime
