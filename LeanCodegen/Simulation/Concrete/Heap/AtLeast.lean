/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.RefCount
import LeanCodegen.Source.Model

/-!
# Count floors that an increment raises

`CountsAtLeast floor source`: every local `x` with `0 < floor x` that `source` binds to a heap
address names a single-threaded object whose count is at least `floor x`. The floor `1` says that
the object is single-threaded (a live single-threaded count is positive); the zero floor
constrains nothing, so a local at floor `0` may name an uncounted or a multi-threaded object.
`CountsAtLeast floor` gives `CountsAbove (fun y => floor y - 1)` (`CountsAtLeast.countsAbove`),
which the non-final decrement steps of `Heap/Run.lean` take.

* `CountsAtLeast.increment`: an increment of `x` by `n` from a state whose counts have room for it
  (`CountsFit n`) raises the floor of `x` by `n` when it is positive (`raiseFloor floor x n`) and
  keeps every other floor; at floor `0` the kind of the
  object of `x` is unknown, and an increment keeps uncounted and multi-threaded counts outside the
  single-threaded ones.
* `CountsAtLeast.decrementNonfinal`: a non-final decrement keeps the floors `0` and `1` and lowers
  every floor above `1` by one (`lowerFloor floor`); it lowers at most one count, by one, and a
  non-final decrement of a single-threaded count leaves it positive.
* `ParametersAtLeast floor heap parameters arguments`: the call-site form, and
  `CountsAtLeast.bindParams_enter` the entry of a callee.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen

/--
`CountsAtLeast floor source`: every local `x` with `0 < floor x` that `source` binds to a heap
address names an object whose count is single-threaded and at least `floor x`. The zero floor
constrains nothing.
-/
def CountsAtLeast (floor : FVarId → Nat) (source : Runtime.State) : Prop :=
  ∀ fvarId address, 0 < floor fvarId →
    source.read fvarId = some (.heap address) →
      ∃ object references,
        source.heap address = some object ∧
          object.header.references = .singleThreaded references ∧
            floor fvarId ≤ references

/-- `raiseFloor floor x n`: the floor of `x` raised by `n` when it is positive; every other floor,
and the zero floor of `x`, as in `floor`. -/
def CountsAtLeast.raiseFloor (floor : FVarId → Nat) (objectId : FVarId) (count : Nat) :
    FVarId → Nat :=
  fun fvarId =>
    if fvarId.name = objectId.name ∧ 0 < floor fvarId then floor fvarId + count else floor fvarId

/-- `lowerFloor floor`: every floor above `1` lowered by one; the floors `0` and `1` kept. -/
def CountsAtLeast.lowerFloor (floor : FVarId → Nat) : FVarId → Nat :=
  fun fvarId => if floor fvarId ≤ 1 then floor fvarId else floor fvarId - 1

namespace CountsAtLeast

/-- A pointwise lower floor holds wherever a higher one does. -/
theorem mono {floor lower : FVarId → Nat} {source : Runtime.State}
    (atLeast : CountsAtLeast floor source)
    (le : ∀ fvarId, lower fvarId ≤ floor fvarId) :
    CountsAtLeast lower source := by
  intro fvarId address positive read
  obtain ⟨object, references, lookup, single, ge⟩ :=
    atLeast fvarId address (Nat.lt_of_lt_of_le positive (le fvarId)) read
  exact ⟨object, references, lookup, single, Nat.le_trans (le fvarId) ge⟩

/-- `CountsAtLeast floor` puts every count above the floor lowered by one. -/
theorem countsAbove {floor : FVarId → Nat} {source : Runtime.State}
    (atLeast : CountsAtLeast floor source) :
    CountsAbove (fun fvarId => floor fvarId - 1) source := by
  intro fvarId address positive read
  obtain ⟨object, references, lookup, single, ge⟩ :=
    atLeast fvarId address (by have : 0 < floor fvarId - 1 := positive; omega) read
  have : 0 < floor fvarId - 1 := positive
  exact ⟨object, references, lookup, single, show floor fvarId - 1 < references by omega⟩

/-- Writing a local `x` keeps `CountsAtLeast floor` when the written value meets the floor of
`x`. -/
theorem write {floor : FVarId → Nat} {state : Runtime.State} {written : FVarId}
    {value : Runtime.Value} (atLeast : CountsAtLeast floor state)
    (meets : ∀ address, 0 < floor written → value = .heap address →
      ∃ object references, state.heap address = some object ∧
        object.header.references = .singleThreaded references ∧
          floor written ≤ references) :
    CountsAtLeast floor (state.write written value) := by
  intro fvarId address positive read
  rw [Runtime.State.read_write] at read
  split at read
  · rename_i same
    cases read
    cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq same
    exact meets address positive rfl
  · exact atLeast fvarId address positive read

/-- Writing a local at the zero floor keeps `CountsAtLeast floor`. -/
theorem write_of_eq_zero {floor : FVarId → Nat} {state : Runtime.State} {written : FVarId}
    {value : Runtime.Value} (atLeast : CountsAtLeast floor state)
    (unclaimed : floor written = 0) :
    CountsAtLeast floor (state.write written value) :=
  atLeast.write fun _ positive => absurd positive (by rw [unclaimed]; exact Nat.lt_irrefl 0)

/--
Replacing the count of the object at `address` keeps a floor `lower` when every local whose
`lower` floor is positive either has a positive old floor `floor`, or reads the object at
`address`, and a single-threaded old count `n` at least its old floor becomes a single-threaded
count at least its `lower` floor (`replaced`), and when the `lower` floor of a local is at most
its old floor away from `address` (`others`).
-/
theorem replaceObject {floor lower : FVarId → Nat} {source : Runtime.State}
    {address : LeanCodegen.Runtime.Address} {object : LeanCodegen.Runtime.HeapObject}
    {references : LeanCodegen.Runtime.RefCount}
    (atLeast : CountsAtLeast floor source)
    (lookup : source.heap address = some object)
    (positiveFloor : ∀ fvarId, 0 < lower fvarId → 0 < floor fvarId)
    (others :
      ∀ fvarId candidate, 0 < lower fvarId → source.read fvarId = some (.heap candidate) →
        candidate ≠ address → lower fvarId ≤ floor fvarId)
    (replaced :
      ∀ fvarId n, 0 < lower fvarId → source.read fvarId = some (.heap address) →
        object.header.references = .singleThreaded n → floor fvarId ≤ n →
          ∃ m, references = .singleThreaded m ∧ lower fvarId ≤ m) :
    CountsAtLeast lower
      (source.replaceObject address (object.withReferences references)) := by
  intro fvarId candidate positive read
  have sourceRead : source.read fvarId = some (.heap candidate) := by
    simpa only [LeanCodegen.Runtime.State.replaceObject_read] using read
  obtain ⟨found, n, foundLookup, single, ge⟩ :=
    atLeast fvarId candidate (positiveFloor fvarId positive) sourceRead
  by_cases same : candidate = address
  · subst same
    obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
    obtain ⟨m, replacedEq, replacedGe⟩ := replaced fvarId n positive sourceRead single ge
    exact
      ⟨found.withReferences references, m,
        by simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert],
        replacedEq, replacedGe⟩
  · exact
      ⟨found, n,
        by simp [LeanCodegen.Runtime.State.replaceObject,
          LeanCodegen.Runtime.Heap.insert, same,
          foundLookup],
        single, Nat.le_trans (others fvarId candidate positive sourceRead same) ge⟩

/-- An increment keeps every floor when, if it is nonpersistent, every count has room for it
(`CountsFit`): it only raises the count it changes. Without room the count may become `stuck`,
which `CountsAtLeast` excludes at a positive floor. -/
theorem increment_keep {floor : FVarId → Nat} {value : Runtime.Value}
    {count : Nat} {check persistent : Bool} {source later : Runtime.State}
    (atLeast : CountsAtLeast floor source)
    (step :
      LeanCodegen.Runtime.Increment value count check persistent source later)
    (room : persistent = false → CountsFit count source) :
    CountsAtLeast floor later := by
  cases step with
  | persistent => exact atLeast
  | taggedChecked => exact atLeast
  | heap lookup =>
      have fits := room rfl _ _ lookup
      refine atLeast.replaceObject lookup (fun _ positive => positive)
        (fun _ _ _ _ _ => Nat.le_refl _) ?_
      intro fvarId n _ _ single ge
      rw [single] at fits
      refine ⟨n + count, ?_, Nat.le_trans ge (Nat.le_add_right n count)⟩
      rw [single]
      exact LeanCodegen.Runtime.RefCount.increment_singleThreaded_of_lt fits

/--
**Floor raising.** A nonpersistent increment by `count` of the value of `x` from a state whose
counts have room for it (`CountsFit count`) raises the floor of `x` by `count` when it is positive
and keeps every other floor (`raiseFloor`): the object of `x` at a positive floor is
single-threaded, and its count grows by `count`. Without room the count may become `stuck`, which
`CountsAtLeast` excludes at a positive floor.
-/
theorem increment {floor : FVarId → Nat} {objectId : FVarId} {value : Runtime.Value}
    {count : Nat} {check : Bool} {source later : Runtime.State}
    (atLeast : CountsAtLeast floor source)
    (read : source.read objectId = some value)
    (step : LeanCodegen.Runtime.Increment value count check false source later)
    (room : CountsFit count source) :
    CountsAtLeast (raiseFloor floor objectId count) later := by
  cases step with
  | taggedChecked =>
      intro fvarId address positive fvarRead
      unfold raiseFloor at positive ⊢
      split
      · rename_i raised
        cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq raised.1
        rw [read] at fvarRead
        cases fvarRead
      · rename_i kept
        simp only [kept, ↓reduceIte] at positive
        exact atLeast fvarId address positive fvarRead
  | heap lookup =>
      rename_i address object
      refine atLeast.replaceObject lookup ?_ ?_ ?_
      · intro fvarId positive
        unfold raiseFloor at positive
        split at positive
        · rename_i raised
          exact raised.2
        · exact positive
      · intro fvarId candidate _ fvarRead different
        unfold raiseFloor
        split
        · rename_i raised
          cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq raised.1
          rw [read] at fvarRead
          cases fvarRead
          exact absurd rfl different
        · exact Nat.le_refl _
      · intro fvarId n _ _ single ge
        have fits := room _ _ lookup
        rw [single] at fits
        refine ⟨n + count, by
          rw [single]; exact LeanCodegen.Runtime.RefCount.increment_singleThreaded_of_lt fits, ?_⟩
        unfold raiseFloor
        split
        · exact Nat.add_le_add_right ge count
        · exact Nat.le_trans ge (Nat.le_add_right n count)

/-- The lowered floor is at most the floor. -/
theorem lowerFloor_le (floor : FVarId → Nat) (fvarId : FVarId) :
    lowerFloor floor fvarId ≤ floor fvarId := by
  unfold lowerFloor
  split
  · exact Nat.le_refl _
  · exact Nat.sub_le _ _

/--
A non-final decrement keeps the floors `0` and `1` and lowers every higher floor by one
(`lowerFloor`): it lowers at most one count, by one, and a non-final decrement leaves a
single-threaded count at least `1`.
-/
theorem decrementNonfinal {floor : FVarId → Nat} {value : Runtime.Value}
    {check persistent : Bool} {knownObjects : Option Nat}
    {source later : Runtime.State}
    (atLeast : CountsAtLeast floor source)
    (step :
      LeanCodegen.Runtime.DecrementNonfinal value check persistent knownObjects source later) :
    CountsAtLeast (lowerFloor floor) later := by
  cases step with
  | persistent => exact atLeast.mono (lowerFloor_le floor)
  | taggedChecked => exact atLeast.mono (lowerFloor_le floor)
  | heap lookup decrement =>
      refine atLeast.replaceObject lookup ?_ (fun fvarId _ _ _ _ => lowerFloor_le floor fvarId) ?_
      · intro fvarId positive
        exact Nat.lt_of_lt_of_le positive (lowerFloor_le floor fvarId)
      · intro fvarId n _ _ single ge
        rw [single] at decrement
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := by
          match n, decrement with
          | k + 2, _ => exact ⟨k, rfl⟩
        simp only [LeanCodegen.Runtime.RefCount.decrementNonfinal,
          Option.some.injEq] at decrement
        refine ⟨k + 1, decrement.symm, ?_⟩
        unfold lowerFloor
        split <;> omega

end CountsAtLeast

/-! ## Call sites and the entry -/

/--
`ParametersAtLeast floor heap parameters arguments`: every argument bound to a parameter `x` with
`0 < floor x` that is a heap address names an object of `heap` whose count is single-threaded and
at least `floor x`; the call-site companion of `CountsAtLeast`. The zero floor constrains nothing
(`ParametersAtLeast.zero`).
-/
def ParametersAtLeast (floor : FVarId → Nat) (heap : Runtime.Heap) :
    List (Param .impure) → List Runtime.Value → Prop
  | parameter :: parameters, argument :: arguments =>
      (∀ address, 0 < floor parameter.fvarId → argument = .heap address →
        ∃ object references, heap address = some object ∧
          object.header.references = .singleThreaded references ∧
            floor parameter.fvarId ≤ references) ∧
        ParametersAtLeast floor heap parameters arguments
  | _, _ => True

/-- The zero floor holds of all arguments. -/
theorem ParametersAtLeast.zero (heap : Runtime.Heap) :
    ∀ (parameters : List (Param .impure)) (arguments : List Runtime.Value),
      ParametersAtLeast (fun _ => 0) heap parameters arguments
  | _ :: parameters, _ :: arguments =>
      ⟨fun _ positive => absurd positive (Nat.lt_irrefl 0), zero heap parameters arguments⟩
  | [], _ => trivial
  | _ :: _, [] => trivial

/-- Binding arguments that meet the floor of their parameters (`ParametersAtLeast`) keeps
`CountsAtLeast floor`, over every primitive set. -/
theorem CountsAtLeast.bindParams {primitives : Runtime.Primitives} {floor : FVarId → Nat} :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value}
      {state entryState : Runtime.State},
      LeanCodegen.bindParams (Runtime.model primitives) parameters arguments state =
        some entryState →
      ParametersAtLeast floor state.heap parameters arguments →
      CountsAtLeast floor state → CountsAtLeast floor entryState
  | [], [], state, entryState, bound, _, atLeast => by
      simp only [LeanCodegen.bindParams] at bound
      cases bound
      exact atLeast
  | [], _ :: _, _, _, bound, _, _ => by simp [LeanCodegen.bindParams] at bound
  | _ :: _, [], _, _, bound, _, _ => by simp [LeanCodegen.bindParams] at bound
  | parameter :: parameters, argument :: arguments, state, entryState, bound, meets, atLeast => by
      simp only [LeanCodegen.bindParams] at bound
      exact CountsAtLeast.bindParams (state := state.write parameter.fvarId argument) bound
        meets.2 (atLeast.write meets.1)

/-- **Entry.** Binding arguments that meet the floor of their parameters in the fresh frame
`Source.Model.enter state` gives a state with `CountsAtLeast floor`. -/
theorem CountsAtLeast.bindParams_enter {primitives : Runtime.Primitives} {floor : FVarId → Nat}
    {parameters : List (Param .impure)} {arguments : List Runtime.Value}
    {state entryState : Runtime.State}
    (meets : ParametersAtLeast floor state.heap parameters arguments)
    (bound : LeanCodegen.bindParams (Runtime.model primitives) parameters arguments
      (Source.Model.enter state) = some entryState) :
    CountsAtLeast floor entryState :=
  CountsAtLeast.bindParams (state := Source.Model.enter state) bound meets
    (fun _ _ _ read => nomatch read)


end LeanCodegen.CompCert.V318.Concrete.Runtime
