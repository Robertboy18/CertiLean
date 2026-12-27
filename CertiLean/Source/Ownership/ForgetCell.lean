/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.NoSwitch

/-!
# The checker state without the facts about a reused cell

Before the two arms of a reuse switch on the flag of a `resetjp` token `t`, the checker forgets
the facts that the stores of the fast arm can make false (`State.forgetCell`,
`Source.Ownership.Check`). This module proves, for every checker state:

* `keys_forgetCell`, `tokensOf_forgetCell`, `get?_forgetCell`: the forget keeps the variables,
  the tokens and the kinds (`get?_mapVar` for any map of the records);
* `Holds.forgetCell`, `Values.forgetCell`, `Tracks.forgetCell`, `Backed.forgetCell`,
  `NoSwitch.forgetCell`: the invariants of the checker state survive the forget, since it only
  drops facts;
* `forgetCell_ctor`, `forgetCell_field`, `forgetCell_slot`: after the forget, a record that keeps
  a constructor with fields, a field fact or a slot fact either cannot read the cell by its kind,
  or its variable (for the field and slot facts, the origin of the fact) is the origin of another
  token (`PendingOrigin`, `mayReadCell_of_kind`, `pending_of_mayReadCellAt`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

variable {byteOrder : ByteOrder}

/-- `State.forgetCell` keeps the variables. -/
theorem keys_forgetCell (state : Ownership.State) (t : FVarId) :
    (state.forgetCell t).map (·.1) = state.map (·.1) :=
  keys_map fun _ _ => rfl

/-- `State.forgetCell` keeps the tokens. -/
theorem tokensOf_forgetCell (logical : Runtime.State) (state : Ownership.State) (t : FVarId) :
    tokensOf logical (state.forgetCell t) = tokensOf logical state :=
  tokensOf_map fun _ _ => ⟨rfl, rfl⟩

/-- Mapping the record of each variable keeps the variables found by `get?`. -/
theorem get?_mapVar (F : FVarId → Var → Var) (x : FVarId) :
    ∀ state : Ownership.State,
      Ownership.State.get? (state.map fun entry => (entry.1, F entry.1 entry.2)) x =
        (state.get? x).map (F x)
  | [] => rfl
  | (y, var) :: rest => by
      rw [List.map_cons, get?_cons, get?_cons]
      by_cases hb : (y == x) = true
      · obtain rfl := eq_of_beq hb
        simp only [hb, ↓reduceIte, Option.map_some]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact get?_mapVar F x rest

/-- `State.forgetCell` forgets in the record of every variable. -/
theorem get?_forgetCell (state : Ownership.State) (t x : FVarId) :
    (state.forgetCell t).get? x = (state.get? x).map (state.forgetCellVar t x) :=
  get?_mapVar _ x state

/-- A record without some of its facts (`State.forgetCellVar`) holds of a value when the record
does. -/
theorem VarHolds.forgetCellVar {keys : List FVarId} {logical counted : Runtime.State}
    {var : Var} {value : Runtime.Value} (h : VarHolds byteOrder keys logical counted var value)
    (state : Ownership.State) (t x : FVarId) :
    VarHolds byteOrder keys logical counted (state.forgetCellVar t x var) value :=
  ⟨h.noCounted,
    fun origin index hfield => h.field origin index (Option.eq_some_of_filter_eq_some hfield),
    fun info hctor => h.ctor info (Option.eq_some_of_filter_eq_some hctor),
    fun origin slot hslot => h.slot origin slot (Option.eq_some_of_filter_eq_some hslot)⟩

/-- `State.forgetCell` keeps `Holds`. -/
theorem Holds.forgetCell {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) (t : FVarId) :
    Holds (state.forgetCell t) frame cells logical counted :=
  h.mono (fun address => by rw [tokensOf_forgetCell]; exact Nat.le_refl _)
    (fun value hvalue => by rwa [tokensOf_forgetCell] at hvalue)
    ((keys_forgetCell state t).symm ▸ h.nodup)

/-- `State.forgetCell` keeps `Values`. -/
theorem Values.forgetCell {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) (t : FVarId) :
    Values byteOrder (state.forgetCell t) logical counted :=
  h.map fun entry _ => ⟨rfl, fun _ hvar => hvar.forgetCellVar state t entry.1⟩

/-- `State.forgetCell` keeps `Tracks`. -/
theorem Tracks.forgetCell {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) (t : FVarId) :
    Tracks byteOrder (state.forgetCell t) frame cells logical counted :=
  ⟨h.toHolds.forgetCell t, h.values.forgetCell t⟩

/-- `State.forgetCell` keeps `Backed`. -/
theorem Backed.forgetCell {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Backed state frame logical counted) (t : FVarId) :
    Backed (state.forgetCell t) frame logical counted := by
  intro entry hmem value hread
  obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
  rw [keys_forgetCell]
  exact h entry' hmem' value hread

/-- `State.forgetCell` keeps `NoSwitch`. -/
theorem NoSwitch.forgetCell {state : Ownership.State} (h : NoSwitch state) (t : FVarId) :
    NoSwitch (state.forgetCell t) :=
  h.of_kinds fun entry hmem _ => by
    obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
    exact ⟨entry', hmem', rfl, rfl⟩

/-- `x` is the origin of a `resetjp` token of `state` other than `t`. -/
def PendingOrigin (state : Ownership.State) (t x : FVarId) : Prop :=
  ∃ entry ∈ state, entry.1 ≠ t ∧ ∃ flag size, entry.2.kind = .token flag x size

/-- A record that may read the cell by its kind and is the origin of no other token may read
it. -/
theorem mayReadCell_of_kind {state : Ownership.State} {t x : FVarId} {var : Var}
    (hzero : var.kind.tokens = 0) (hscalar : var.kind ≠ .scalar)
    (hpersistent : var.kind ≠ .persistent) (hpending : ¬ PendingOrigin state t x) :
    state.mayReadCell t x var = true := by
  have hkind : var.kind.mayRead = true := by
    cases hk : var.kind <;> simp_all [Kind.mayRead, Kind.tokens]
  simp only [State.mayReadCell, hkind, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
  intro ⟨u, w⟩ hmem hother
  apply hpending
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hother
  obtain ⟨hne, hmatch⟩ := hother
  revert hmatch
  cases hw : w.kind <;> simp only [Bool.false_eq_true, false_implies]
  intro horigin
  have horigin' : _ = x := eq_of_beq horigin
  exact ⟨(u, w), hmem, hne, _, _, by rw [hw, horigin']⟩

/-- After `State.forgetCell state t`, no record that may read the cell by its kind and is the
origin of no other token claims a constructor with fields: `hctor` of `Tracks.not_cell`. -/
theorem forgetCell_ctor {state : Ownership.State} {t : FVarId} :
    ∀ entry ∈ state.forgetCell t, entry.2.kind.tokens = 0 → entry.2.kind ≠ .scalar →
      entry.2.kind ≠ .persistent → ¬ PendingOrigin state t entry.1 → ∀ info,
        entry.2.ctor? = some info → info.isRef = false := by
  intro entry hmem hzero hscalar hpersistent hpending info hctor
  obtain ⟨⟨x, var⟩, -, rfl⟩ := List.mem_map.mp hmem
  have hmay := mayReadCell_of_kind (var := var) hzero hscalar hpersistent hpending
  have hkeep := (Option.filter_eq_some_iff.mp hctor).2
  simp only [hmay, Bool.and_true, Bool.not_eq_true'] at hkeep
  exact hkeep

/-- A fact whose origin `State.forgetCell` keeps has an origin whose records cannot read the cell
by their kind or that is the origin of another token. -/
theorem pending_of_mayReadCellAt {state : Ownership.State} {t source : FVarId}
    (hat : state.mayReadCellAt t source = false) :
    ∀ entry' ∈ state.forgetCell t, entry'.1 = source → entry'.2.kind.tokens = 0 →
      entry'.2.kind ≠ .scalar → entry'.2.kind ≠ .persistent → PendingOrigin state t source := by
  intro entry' hmem' hsource hzero hscalar hpersistent
  obtain ⟨⟨y, var⟩, hmem, rfl⟩ := List.mem_map.mp hmem'
  subst hsource
  refine Classical.byContradiction fun hpending => ?_
  have hmay := mayReadCell_of_kind (var := var) hzero hscalar hpersistent hpending
  simp only [State.mayReadCellAt, List.any_eq_false] at hat
  exact hat (y, var) hmem (by simp [hmay])

/-- After `State.forgetCell state t`, the origin of every field fact cannot read the cell by its
kind or is the origin of another token: `hfield` of `Tracks.not_cell`. -/
theorem forgetCell_field {state : Ownership.State} {t : FVarId} :
    ∀ entry ∈ state.forgetCell t, ∀ source index, entry.2.field? = some (source, index) →
      ∀ entry' ∈ state.forgetCell t, entry'.1 = source → entry'.2.kind.tokens = 0 →
        entry'.2.kind ≠ .scalar → entry'.2.kind ≠ .persistent → PendingOrigin state t source := by
  intro entry hmem source index hfield
  obtain ⟨⟨x, var⟩, -, rfl⟩ := List.mem_map.mp hmem
  have hkeep := (Option.filter_eq_some_iff.mp hfield).2
  simp only [Bool.not_eq_true'] at hkeep
  exact pending_of_mayReadCellAt hkeep

/-- After `State.forgetCell state t`, the origin of every slot fact cannot read the cell by its
kind or is the origin of another token: `hslot` of `Tracks.not_cell`. -/
theorem forgetCell_slot {state : Ownership.State} {t : FVarId} :
    ∀ entry ∈ state.forgetCell t, ∀ source slot, entry.2.slot? = some (source, slot) →
      ∀ entry' ∈ state.forgetCell t, entry'.1 = source → entry'.2.kind.tokens = 0 →
        entry'.2.kind ≠ .scalar → entry'.2.kind ≠ .persistent → PendingOrigin state t source := by
  intro entry hmem source slot hslot
  obtain ⟨⟨x, var⟩, -, rfl⟩ := List.mem_map.mp hmem
  have hkeep := (Option.filter_eq_some_iff.mp hslot).2
  simp only [Bool.not_eq_true'] at hkeep
  exact pending_of_mayReadCellAt hkeep

end CertiLean.Source.Ownership.Invariant
