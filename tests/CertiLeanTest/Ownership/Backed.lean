/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.Backed
import CertiLeanTest.Ownership.ReuseArms

/-!
# Instances of the invariant that backs the alive variables of the checker

`twoCell` (`tests/CertiLeanTest/Ownership/Invariant.lean`) has `p` reading `.heap 0`, whose
cell `outerCell` has the field `.heap 1`; `twoCellProj` (`tests/CertiLeanTest/Ownership/ReuseArms.lean`)
adds the projection `z` of that field, borrowed from `p` (`ownedProj`).

Positive instances:

* `ownedP_backed`: `Backed` for the owned `p` alone (an owned variable asks nothing).
* `twoCell_alivePresent`: `Backed.alivePresent` on `Tracks` for `ownedP` on `twoCell` and
  `twoCell_children`.
* `twoCell_descends`: field 0 of cell 0 descends from `.heap 0` (`Descends.child`).
* `twoCellProj_backed`: `Backed.cons` adds `z`, which descends from the value of its backer `p`.
* `twoCellProj_set`: `Backed.set` gives `p` one more token.
* `twoCellProj_backs`: `Backs.descends` from the token `.heap 0` of `p` to the value of `z`;
  `twoCellProj_present`: `Backs.present` on it, with `twoCell_children`.
* `twoCellProj_keeps_allocate`: `Keeps.of_below` for an allocation in `twoCellProj`, and
  `twoCellProj_backed_allocate`: `Backed.keep` along it; `twoCellProj_keeps_retains`:
  `Keeps.retains` and `Keeps.trans`.
* `twoCell_keeps_replace`: `Keeps.replaceObject` of cell 0 by itself;
  `twoCell_field_descends`: `Descends.field` for field 0 of cell 0.
* `ownedP_backed_consume`: `Backed.consume` of the token of `p`; `ownedP_alive`:
  `alive_of_requireAlive` for `p`.
-/

namespace CertiLeanTest.Ownership.Backed

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.ReuseRun
open CertiLeanTest.Ownership.ReuseArms

/-- An owned variable asks nothing of `Backed`. -/
theorem ownedP_backed (frame : List Value) (logical counted : Runtime.State) :
    Backed ownedP frame logical counted := by
  intro entry hmem _ _
  simp only [ownedP, List.mem_singleton] at hmem
  subst hmem
  trivial

/-- `Backed.alivePresent` for `ownedP` on `twoCell`: the alive `p` points to a present cell. -/
theorem twoCell_alivePresent : AlivePresent ownedP twoCell :=
  Backed.alivePresent (byteOrder := .little) ⟨twoCell_holds, ownedP_values twoCell twoCell⟩
    (ownedP_backed [] twoCell twoCell) twoCell_children

/-- Field 0 of cell 0 of `twoCell`, `.heap 1`, descends from `.heap 0`. -/
theorem twoCell_descends (state : Runtime.State) (hheap : state.heap = twoCell.heap)
    (hnext : state.next = twoCell.next) : Descends state (.heap 0) (.heap 1) := by
  refine .child .refl (by rw [hnext]; decide) fun object hlookup => ?_
  rw [hheap] at hlookup
  simp only [twoCell, ↓reduceIte, Option.some.injEq] at hlookup
  subst hlookup
  exact ⟨[.heap 1], rfl, List.mem_singleton_self _⟩

/-- `Backed.cons`: the projection `z` of field 0 of `p` descends from the value of its backer
`p`. -/
theorem twoCellProj_backed : Backed ownedProj [] twoCellProj twoCellProj :=
  Backed.cons (ownedP_backed [] twoCell twoCell) (by simp; decide) (.of_heap rfl rfl)
    (.inr ⟨uniqFVarId 1, List.mem_singleton_self _, by simp, .heap 0,
      by simp [State.read, State.write, twoCell]; decide,
      twoCell_descends _ rfl rfl⟩)

/-- `Backed.set`: `p` with two tokens keeps `Backed`. -/
theorem twoCellProj_set :
    Backed (ownedProj.set (uniqFVarId 1) { kind := .owned 2 }) [] twoCellProj twoCellProj :=
  twoCellProj_backed.set (var := { kind := .owned 1 }) twoCellProj_holds.nodup rfl
    fun _ _ => trivial

/-- `Backs.descends`: the value `.heap 1` of `z` is backed by the token `.heap 0` of `p`. -/
theorem twoCellProj_backs : Backs twoCellProj [.heap 0] (.heap 1) :=
  Backs.descends ⟨.heap 0, .inl (List.mem_singleton_self _), .refl⟩ (twoCell_descends _ rfl rfl)

/-- `Backs.present` on `twoCellProj_backs`: cell 1 is present. -/
theorem twoCellProj_present : (twoCellProj.heap 1).isSome :=
  twoCellProj_backs.present twoCell_children (fun address hmem => by
    rw [List.mem_singleton, Value.heap.injEq] at hmem
    subst hmem
    decide) 1 rfl

/-- `Keeps.of_below` for an allocation in `twoCellProj`. -/
theorem twoCellProj_keeps_allocate (object : HeapObject) :
    Keeps twoCellProj (twoCellProj.allocate object).1 :=
  Keeps.of_below twoCell_below (Nat.le_succ _) fun address hlt =>
    twoCellProj.allocate_preserves_lookup object address (Nat.ne_of_lt hlt)

/-- `Backed.keep` along the allocation of `twoCell_keeps_allocate`. -/
theorem twoCellProj_backed_allocate (object : HeapObject) :
    Backed ownedProj [] twoCellProj ((twoCellProj.allocate object).1) :=
  twoCellProj_backed.keep (twoCellProj_keeps_allocate object)

/-- `Keeps.retains` on `State.Retains.refl` and `Keeps.trans` with an allocation. -/
theorem twoCellProj_keeps_retains (object : HeapObject) :
    Keeps twoCellProj (twoCellProj.allocate object).1 :=
  (Keeps.retains (State.Retains.refl twoCellProj)).trans (twoCellProj_keeps_allocate object)

/-- `Keeps.replaceObject`: replacing cell 0 of `twoCell` by itself keeps the objects. -/
theorem twoCell_keeps_replace : Keeps twoCell (twoCell.replaceObject 0 outerCell) :=
  Keeps.replaceObject (by simp [twoCell]) rfl rfl

/-- `Descends.field`: field 0 of cell 0 of `twoCell` descends from `.heap 0`. -/
theorem twoCell_field_descends : Descends twoCell (.heap 0) (.heap 1) :=
  Descends.field (index := 0) ⟨by decide, fun object hlookup => by
    simp only [twoCell, ↓reduceIte, Option.some.injEq] at hlookup
    subst hlookup
    exact ⟨[.heap 1], _, _, rfl, rfl⟩⟩

/-- `Backed.consume`: consuming the token of `p` keeps `Backed`. -/
theorem ownedP_backed_consume :
    Backed (ownedP.set (uniqFVarId 1) { kind := .owned 0 }) [] twoCell twoCell :=
  (ownedP_backed [] twoCell twoCell).consume twoCell_holds.nodup (x := uniqFVarId 1)
    (by with_unfolding_all rfl)

/-- `alive_of_requireAlive`: the checker's `requireAlive` accepts `p` in `ownedP`, which is
alive. -/
theorem ownedP_alive : ownedP.alive (uniqFVarId 1) = true :=
  alive_of_requireAlive (var := { kind := .owned 1 }) (by with_unfolding_all rfl)

end CertiLeanTest.Ownership.Backed
