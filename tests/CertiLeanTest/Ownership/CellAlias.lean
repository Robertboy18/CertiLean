/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.CellAlias
import CertiLeanTest.Ownership.Backed

/-!
# Instances of the readers of an exclusive cell

* `BackedThrough.not_alive`: `y` borrows from `x`, which holds no token, so `y` is backed through
  `x` and is not alive (by `decide`).
* `Tracks.cellAlias` at `oneCell_tracks` (`ownedP` on `oneCell`): every premise holds; `p` is
  the only variable.
* `ownedBorrowed` (`p` owned once, `q` borrowed from `p`) on `twoReads` (`oneCell` with `q`
  reading `.heap 0` as well): `twoReads_entry`, `twoReads_holds`, `ownedBorrowed_values`,
  `twoReads_tracks`, `ownedBorrowed_backed` and `twoReads_children`; `twoReads_backedThrough`:
  `Tracks.cellAlias` gives that `q` is backed through `p`.
* `danglingCell` (`outerCell` at `0` with its child `.heap 1` freed): `danglingCell_children`
  (`ChildrenPresentExcept` at `0`), `danglingCell_not_children` (not `ChildrenPresent`: the
  variant is strictly weaker), `danglingCell_descends` and `danglingCell_present_or_child` (the
  absent `.heap 1` descends from a child of cell `0`).
* `Backed.alivePresent_or_child` at `oneCell_tracks` and `ownedP_backed`.
* `twoCell_edge`: `Descends.heapOwnedCountExcept_pos` at `twoCell` with no object at the
  excluded address `5`: the descent from `.heap 0` to `.heap 1` is an incoming edge of `1`.
-/

namespace CertiLeanTest.Ownership.CellAlias

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership.Invariant
open CertiLean.EndToEnd
open CertiLeanTest.Ownership.Invariant (oneCell ownedP oneCell_tracks oneCell_children cell
  outerCell twoCell twoCell_children)

/-- `y` borrows from `x`, which holds no token; `y` is backed through `x` and is not alive. -/
example : BackedThrough [(⟨`x⟩, { kind := .owned 0 }), (⟨`y⟩, { kind := .borrowed [⟨`x⟩] 0 })]
    ⟨`x⟩ ⟨`y⟩ ∧
    Ownership.State.alive [(⟨`x⟩, { kind := .owned 0 }), (⟨`y⟩, { kind := .borrowed [⟨`x⟩] 0 })]
      ⟨`y⟩ = false :=
  ⟨.direct (var := { kind := .borrowed [⟨`x⟩] 0 }) rfl rfl (by simp), by decide⟩

/-- `Tracks.cellAlias` at `oneCell`: `p` holds the one token of the exclusive cell `0`; every
other alive reader of the cell is backed through `p` (there is none in `ownedP`). -/
example : ∀ y, (ownedP.get? y).isSome → y ≠ uniqFVarId 1 → ownedP.alive y = true →
    oneCell.read y = some (.heap 0) → BackedThrough ownedP (uniqFVarId 1) y :=
  (oneCell_tracks (byteOrder := .little)).cellAlias
    (CertiLeanTest.Ownership.Backed.ownedP_backed [] oneCell oneCell) oneCell_children
    (xvar := { kind := .owned 1 }) rfl (by decide)
    (by simp [oneCell, Runtime.State.read]) (object := cell) rfl rfl

/-- `p` (`uniqFVarId 1`) owns one token and `q` (`uniqFVarId 2`) borrows from `p`. -/
def ownedBorrowed : Ownership.State :=
  [(uniqFVarId 1, { kind := .owned 1 }), (uniqFVarId 2, { kind := .borrowed [uniqFVarId 1] 0 })]

/-- `oneCell` where `q` reads `.heap 0` as well. -/
def twoReads : Runtime.State where
  locals := fun fvarId =>
    if fvarId.name = (uniqFVarId 1).name ∨ fvarId.name = (uniqFVarId 2).name then
      some (.heap 0)
    else none
  heap := fun address => if address = 0 then some cell else none
  next := 1

/-- `twoReads` is related to itself with the token `.heap 0` in the frame. -/
theorem twoReads_entry : Entry [.heap 0] twoReads twoReads := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
  · by_cases haddress : address = 0
    · subst haddress; decide
    · simp [twoReads, haddress] at hlookup
  · by_cases haddress : address = 0
    · subst haddress
      simp only [twoReads, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [twoReads, haddress] at hlookup
  · cases List.mem_singleton.mp hmem
    decide

/-- `Holds` for `ownedBorrowed` on `twoReads`: the one token is `p`'s, `.heap 0`. -/
theorem twoReads_holds : Holds ownedBorrowed [] [] twoReads twoReads := by
  have htokens : tokensOf twoReads ownedBorrowed ++ [] = [.heap 0] := by
    simp [ownedBorrowed, tokensOf, varTokens, twoReads, Runtime.State.read,
      Ownership.Kind.tokens]
  exact Holds.of_entry (htokens ▸ twoReads_entry) (by simp [ownedBorrowed])

/-- `Values` for `ownedBorrowed`: no variable records a field, a constructor or a slot. -/
theorem ownedBorrowed_values {byteOrder : ByteOrder} (logical counted : Runtime.State) :
    Values byteOrder ownedBorrowed logical counted := by
  intro entry hmem value _
  simp only [ownedBorrowed, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;>
  exact ⟨fun hk => (by rcases hk with hk | hk <;> cases hk), fun _ _ hf => (by cases hf),
    fun _ hc => (by cases hc), fun _ _ hs => (by cases hs)⟩

/-- `Tracks` for `ownedBorrowed` on `twoReads`. -/
theorem twoReads_tracks {byteOrder : ByteOrder} :
    Tracks byteOrder ownedBorrowed [] [] twoReads twoReads :=
  ⟨twoReads_holds, ownedBorrowed_values twoReads twoReads⟩

/-- `Backed` for `ownedBorrowed` on `twoReads`: `q`'s value is `p`'s. -/
theorem ownedBorrowed_backed : Backed ownedBorrowed [] twoReads twoReads := by
  intro entry hmem value hread
  simp only [ownedBorrowed, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · trivial
  · refine .inr ⟨uniqFVarId 1, List.mem_singleton_self _, by simp [ownedBorrowed], value, ?_,
      .refl⟩
    simpa [twoReads, Runtime.State.read] using hread

/-- Every object of `twoReads` has synchronous children, all present: `cell` has none. -/
theorem twoReads_children : ∀ address object, twoReads.heap address = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, PresentValue twoReads value := by
  intro address object hlookup
  by_cases haddress : address = 0
  · subst haddress
    simp only [twoReads, ↓reduceIte, Option.some.injEq] at hlookup
    subst hlookup
    exact ⟨[], rfl, fun _ hmem => by cases hmem⟩
  · simp [twoReads, haddress] at hlookup

/-- `Tracks.cellAlias` at `twoReads`: `q` is alive and reads the exclusive cell `0` that `p`
holds the token of, so `q` is backed through `p`. -/
theorem twoReads_backedThrough :
    BackedThrough ownedBorrowed (uniqFVarId 1) (uniqFVarId 2) :=
  (twoReads_tracks (byteOrder := .little)).cellAlias ownedBorrowed_backed twoReads_children
    (xvar := { kind := .owned 1 }) (cell := 0) rfl (by decide)
    (by simp [twoReads, Runtime.State.read]) (object := cell) rfl rfl (uniqFVarId 2) rfl
    (by simp) (by decide) (by simp [twoReads, Runtime.State.read])


/-- `outerCell` at address 0 after its field `.heap 1` was freed. -/
def danglingCell : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.heap 0) else none
  heap := fun address => if address = 0 then some outerCell else none
  next := 2

/-- Outside cell 0, `danglingCell` has no object. -/
theorem danglingCell_children : ChildrenPresentExcept danglingCell 0 := by
  intro address object hne hlookup
  simp [danglingCell, hne] at hlookup

/-- The child `.heap 1` of cell 0 is absent. -/
theorem danglingCell_not_children : ¬ ChildrenPresent danglingCell := by
  intro h
  obtain ⟨children, hsync, hpresent⟩ := h 0 outerCell rfl
  have hsync' : outerCell.payload.synchronousChildren? = some [.heap 1] := rfl
  rw [hsync'] at hsync
  cases hsync
  have habsent := hpresent (.heap 1) (List.mem_singleton_self _)
  simp [PresentValue, danglingCell] at habsent

/-- Field 0 of cell 0, `.heap 1`, descends from `.heap 0`. -/
theorem danglingCell_descends : Descends danglingCell (.heap 0) (.heap 1) := by
  refine .child .refl (by decide) fun object hlookup => ?_
  simp only [danglingCell, ↓reduceIte, Option.some.injEq] at hlookup
  subst hlookup
  exact ⟨[.heap 1], rfl, List.mem_singleton_self _⟩

/-- `Descends.present_or_child` at `danglingCell`: `.heap 1` is absent, so it descends from a
child of cell 0. -/
theorem danglingCell_present_or_child :
    ∃ object children, danglingCell.heap 0 = some object ∧
      object.payload.synchronousChildren? = some children ∧
      ∃ child ∈ children, Descends danglingCell child (.heap 1) := by
  rcases danglingCell_descends.present_or_child danglingCell_children
      (fun address heq => by cases heq; rfl) with habsent | h
  · have hpresent := habsent 1 rfl
    simp [danglingCell] at hpresent
  · exact h

/-- `Backed.alivePresent_or_child` at `oneCell` with cell 0: `p` points to the present cell 0. -/
example : ∀ x, ownedP.alive x = true → ∀ address, oneCell.read x = some (.heap address) →
    (oneCell.heap address).isSome ∨ ∃ object children, oneCell.heap 0 = some object ∧
      object.payload.synchronousChildren? = some children ∧
      ∃ child ∈ children, Descends oneCell child (.heap address) :=
  Backed.alivePresent_or_child (oneCell_tracks (byteOrder := .little))
    (CertiLeanTest.Ownership.Backed.ownedP_backed [] oneCell oneCell)
    (ChildrenPresent.except oneCell_children 0)

/-- `Descends.heapOwnedCountExcept_pos` at `twoCell` with no object at the excluded address `5`:
the descent from `.heap 0` to `.heap 1` gives `.heap 1` an incoming edge. -/
theorem twoCell_edge : 0 < twoCell.heapOwnedCountExcept [5] 1 := by
  have hdescends := CertiLeanTest.Ownership.Backed.twoCell_descends twoCell rfl rfl
  rcases hdescends.heapOwnedCountExcept_pos (cell := 5) (by simp) (twoCell_children.except 5)
      CertiLeanTest.Ownership.ReuseArms.twoCell_holds.below
      (fun address heq => by cases heq; rfl) with
    h | ⟨_, _, hlookup, -⟩ | ⟨_, -, _, _, hlookup, -⟩
  · exact h
  · simp [twoCell] at hlookup
  · simp [twoCell] at hlookup

end CertiLeanTest.Ownership.CellAlias
