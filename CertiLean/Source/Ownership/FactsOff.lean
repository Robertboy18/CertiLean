/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.ForgetCell
public import CertiLean.Source.Ownership.RenameLaws

/-!
# No record claims a fact about the reused cell

`FactsOff state logical cell`: no record of the checker state claims a fact about the object at
`cell` (a constructor with fields of a variable that reads `.heap cell`, or a field or slot fact
whose origin reads it). It is the premise `hstale` of `Tracks.reuse_moved`, which moves `Tracks`
across the stores of the fast arm of a reuse switch. This module proves, for every program:

* `Tracks.forgetCell_not_cell`: at the reuse switch of the `resetjp` token `t`, after the forget
  of the checker (`State.forgetCell`), when the frame holds the token of `.heap cell` in front,
  the counted object at `cell` has the count 1 and no origin of another token reads the cell, no
  record points into the cell;
* `FactsOff.of_facts`, `FactsOff.set_bare`, `FactsOff.setKind`, `FactsOff.consume`,
  `FactsOff.consumeArgs`, `FactsOff.allocate` and `FactsOff.letValue_ctor`: `FactsOff` survives
  the steps of the checker on the slow arm, up to the allocation of a fresh variable at a cell
  other than `cell`;
* `Tracks.factsOff_slow`: `FactsOff` at the checker state after the allocation of the slow arm.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

variable {byteOrder : ByteOrder}

/-- `Tracks.not_cell` at `State.forgetCell state t`: when the frame holds the token of
`.heap cell` in front, the counted object at `cell` has the count 1 and no origin of another
token reads the cell (`hpending`), no record points into the cell. -/
theorem Tracks.forgetCell_not_cell {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {cell : Address}
    {object : HeapObject} {t : FVarId}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hpending : ∀ x, PendingOrigin state t x → logical.read x ≠ some (.heap cell)) :
    ∀ entry ∈ state.forgetCell t, ∀ value, logical.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap cell) ∧
      (∀ source index, entry.2.field? = some (source, index) →
        logical.read source ≠ some (.heap cell)) ∧
      (∀ source slot, entry.2.slot? = some (source, slot) →
        logical.read source ≠ some (.heap cell)) :=
  (h.forgetCell t).not_cell hlookup hexclusive hpending forgetCell_ctor forgetCell_field
    forgetCell_slot

/-- No record of `state` claims a fact about the object at `cell` of `logical`: no record that
reads `.heap cell` claims a constructor with fields, and no field or slot fact has an origin that
reads `.heap cell`. This is the premise `hstale` of `Tracks.reuse_moved`. -/
def FactsOff (state : Ownership.State) (logical : Runtime.State) (cell : Address) : Prop :=
  ∀ entry ∈ state, ∀ value, logical.read entry.1 = some value →
    (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap cell) ∧
    (∀ origin index, entry.2.field? = some (origin, index) →
      logical.read origin ≠ some (.heap cell)) ∧
    (∀ origin slot, entry.2.slot? = some (origin, slot) →
      logical.read origin ≠ some (.heap cell))

/-- `FactsOff` holds for a state whose every record claims no fact, or the facts of a record of
`state` with the same variable. -/
theorem FactsOff.of_facts {state state' : Ownership.State} {logical : Runtime.State}
    {cell : Address} (h : FactsOff state logical cell)
    (hfacts : ∀ entry ∈ state',
      (entry.2.ctor? = none ∧ entry.2.field? = none ∧ entry.2.slot? = none) ∨
        ∃ entry' ∈ state, entry'.1 = entry.1 ∧ entry'.2.ctor? = entry.2.ctor? ∧
          entry'.2.field? = entry.2.field? ∧ entry'.2.slot? = entry.2.slot?) :
    FactsOff state' logical cell := by
  intro entry hmem value hread
  rcases hfacts entry hmem with
    ⟨hctor, hfield, hslot⟩ | ⟨entry', hmem', hkey, hctor, hfield, hslot⟩
  · refine ⟨fun info h => ?_, fun origin index h => ?_, fun origin slot h => ?_⟩
    · rw [hctor] at h
      cases h
    · rw [hfield] at h
      cases h
    · rw [hslot] at h
      cases h
  · obtain ⟨hc, hf, hs⟩ := h entry' hmem' value (by rw [hkey]; exact hread)
    exact ⟨fun info hi => hc info (hctor ▸ hi),
      fun origin index hi => hf origin index (hfield ▸ hi),
      fun origin slot hi => hs origin slot (hslot ▸ hi)⟩

/-- Setting the record of `x` to one that claims no fact keeps `FactsOff`. -/
theorem FactsOff.set_bare {state : Ownership.State} {logical : Runtime.State} {cell : Address}
    (h : FactsOff state logical cell) (x : FVarId) {var : Var} (hctor : var.ctor? = none)
    (hfield : var.field? = none) (hslot : var.slot? = none) :
    FactsOff (state.set x var) logical cell :=
  h.of_facts fun entry hmem => by
    rcases mem_set hmem with hmem | rfl
    · exact .inr ⟨entry, hmem, rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨hctor, hfield, hslot⟩

/-- Setting the kind of the record of `x` keeps `FactsOff`. -/
theorem FactsOff.setKind {state : Ownership.State} {logical : Runtime.State} {cell : Address}
    (h : FactsOff state logical cell) {x : FVarId} {var : Var} (hget : state.get? x = some var)
    (kind : Kind) : FactsOff (state.set x { var with kind }) logical cell :=
  h.of_facts fun entry hmem => by
    rcases mem_set hmem with hmem | rfl
    · exact .inr ⟨entry, hmem, rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨(x, var), mem_of_get? hget, rfl, rfl, rfl, rfl⟩

/-- `consume` keeps `FactsOff`. -/
theorem FactsOff.consume {state state' : Ownership.State} {logical : Runtime.State}
    {cell : Address} (h : FactsOff state logical cell) {x : FVarId}
    (hconsume : Ownership.consume state x = .ok state') : FactsOff state' logical cell := by
  rcases consume_eq_ok_kind hconsume with rfl | ⟨var, kind, hget, -, rfl⟩
  · exact h
  · exact h.setKind hget kind

/-- `consumeArgs` keeps `FactsOff`. -/
theorem FactsOff.consumeArgs {logical : Runtime.State} {cell : Address} :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      FactsOff state logical cell → Ownership.consumeArgs state args = .ok state' →
        FactsOff state' logical cell
  | [], _, _, h, hconsume => by
      cases hconsume
      exact h
  | .fvar x :: args, state, state', h, hconsume => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next middle hmiddle => exact FactsOff.consumeArgs (h.consume hmiddle) hconsume
  | .erased :: args, _, _, h, hconsume => FactsOff.consumeArgs (args := args) h hconsume
  | .type _ _ :: args, _, _, h, hconsume => FactsOff.consumeArgs (args := args) h hconsume

/-- Allocating a cell `next` other than `cell` and binding a fresh variable `y` to it, with a
record that claims no field or slot fact, keeps `FactsOff`. -/
theorem FactsOff.allocate {state : Ownership.State} {logical : Runtime.State}
    {cell next : Address} (h : FactsOff state logical cell) {y : FVarId} {var : Var}
    (info : CtorInfo) (fields : List Runtime.Value)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ y.name) (hcell : next ≠ cell)
    (hfield : var.field? = none) (hslot : var.slot? = none) :
    FactsOff ((y, var) :: state)
      ((logical.allocateConstructor info fields).1.write y (.heap next)) cell := by
  have horigin : ∀ x, logical.read x ≠ some (.heap cell) →
      ((logical.allocateConstructor info fields).1.write y (.heap next)).read x ≠
        some (.heap cell) := by
    intro x hx
    rw [State.read_write, State.read_allocateConstructor]
    split
    · intro hv
      cases hv
      exact hcell rfl
    · exact hx
  intro entry hmem value hvalue
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [State.read_write, ↓reduceIte] at hvalue
    cases hvalue
    refine ⟨fun _ _ _ hv => ?_, fun origin index h => ?_, fun origin slot h => ?_⟩
    · cases hv
      exact hcell rfl
    · rw [hfield] at h
      cases h
    · rw [hslot] at h
      cases h
  · have hne := hfresh entry.1 (List.mem_map_of_mem hmem)
    rw [State.read_write_of_name_ne _ _ _ _ hne, State.read_allocateConstructor] at hvalue
    obtain ⟨hc, hf, hs⟩ := h entry hmem value hvalue
    exact ⟨hc, fun origin index hi => horigin _ (hf origin index hi),
      fun origin slot hi => horigin _ (hs origin slot hi)⟩

/-- `FactsOff` after the slow arm of a reuse switch allocates: from `FactsOff` at the checker
state of the switch, at the state that `letValue` gives for the allocation `decl` of a constructor
(with the record of the token `t` set to `owned 0`), when the allocation binds a fresh variable to
a cell `next` other than `cell`. -/
theorem FactsOff.letValue_ctor {ctx : Ctx} {state slow : Ownership.State}
    {logical : Runtime.State} {cell next : Address} {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} (h : FactsOff state logical cell) (t : FVarId)
    (hdecl : decl.value = .ctor info args)
    (hslow : letValue ctx (state.set t { kind := .owned 0 }) decl = .ok slow)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ decl.fvarId.name) (hcell : next ≠ cell)
    (fields : List Runtime.Value) :
    FactsOff slow
      ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap next)) cell := by
  obtain ⟨middle, hmiddle, rfl⟩ := letValue_of_constructor hdecl hslow
  refine ((h.set_bare t rfl rfl rfl).consumeArgs hmiddle).allocate info fields ?_ hcell ?_ ?_
  · rw [keys_consumeArgs hmiddle, keys_set]
    exact hfresh
  · split
    · unfold freshVar
      split <;> rfl
    · rfl
  · split
    · unfold freshVar
      split <;> rfl
    · rfl

/-- `FactsOff` at the checker state after the allocation of the slow arm of a reuse switch, when
the checker forgets the facts about the reused cell first (`State.forgetCell`): from `Tracks` at
the switch, where the frame holds the token of `.heap cell` in front, the counted object at
`cell` has the count 1 and no origin of another token reads the cell, for an allocation that
binds a fresh variable to a cell `next` other than `cell`. -/
theorem Tracks.factsOff_slow {state slow : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {cell next : Address}
    {object : HeapObject} {t : FVarId} {ctx : Ctx} {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hpending : ∀ x, PendingOrigin state t x → logical.read x ≠ some (.heap cell))
    (hdecl : decl.value = .ctor info args)
    (hslow : letValue ctx ((state.forgetCell t).set t { kind := .owned 0 }) decl = .ok slow)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ decl.fvarId.name) (hcell : next ≠ cell)
    (fields : List Runtime.Value) :
    FactsOff slow
      ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap next)) cell :=
  FactsOff.letValue_ctor (h.forgetCell_not_cell hlookup hexclusive hpending) t hdecl hslow
    (by rw [keys_forgetCell]; exact hfresh) hcell fields

end CertiLean.Source.Ownership.Invariant
