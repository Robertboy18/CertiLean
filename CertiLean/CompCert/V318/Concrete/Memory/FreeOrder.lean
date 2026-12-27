/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Lemmas

/-!
# The order of the frees at a return

A return frees the blocks of the local variables in the order of the names of the variables. The
order does not matter: two frees that succeed one after the other succeed in the other order and end
in the same memory (`State.free_comm`), so a list of ranges can be freed in every order
(`State.freeList_perm`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- An interval without bytes grants every permission, and otherwise `rangePermission` says that every
byte of it has the permission. -/
private theorem rangePermission_iff (memory : State) (block : Block) (low high : Int)
    (requested : Permission) :
    memory.rangePermission .current block low high requested = true ↔
      ∀ offset, low ≤ offset → offset < high →
        memory.hasPermission .current block offset requested = true := by
  by_cases ordered : low ≤ high
  · exact memory.rangePermission_eq_true_iff .current block low high requested ordered
  · have none : (high - low).toNat = 0 := by omega
    constructor
    · intro _ offset lower upper
      omega
    · intro _
      unfold State.rangePermission
      rw [none]
      rfl

/-- What a successful free says: every byte of the interval was freeable, and the memory after it is
the memory with the permissions of these bytes removed. -/
private theorem free_eq_some_iff (memory freed : State) (block : Block) (low high : Int) :
    memory.free block low high = some freed ↔
      (∀ offset, low ≤ offset → offset < high →
        memory.hasPermission .current block offset .freeable = true) ∧
        freed =
          { memory with
            currentPermission := clearRange memory.currentPermission block low high
            maximumPermission := clearRange memory.maximumPermission block low high } := by
  rw [← rangePermission_iff]
  unfold State.free
  by_cases available : memory.rangePermission .current block low high .freeable = true
  · simp only [available, ↓reduceIte, Option.some.injEq, true_and]
    exact eq_comm
  · simp [available]

/-- Two intervals are removed from a permission map in either order. -/
private theorem clearRange_comm (map : Block → Int → Option Permission) (block other : Block)
    (low high low' high' : Int) :
    clearRange (clearRange map block low high) other low' high' =
      clearRange (clearRange map other low' high') block low high := by
  funext query offset
  simp only [clearRange]
  split <;> split <;> rfl

/-- After the permissions of an interval are removed a byte has a permission exactly when it had it
before and is outside of the interval. -/
private theorem hasPermission_cleared (memory : State) (block other : Block) (low high offset : Int)
    (requested : Permission) :
    State.hasPermission
        { memory with
          currentPermission := clearRange memory.currentPermission block low high
          maximumPermission := clearRange memory.maximumPermission block low high }
        .current other offset requested = true ↔
      ¬(other = block ∧ low ≤ offset ∧ offset < high) ∧
        memory.hasPermission .current other offset requested = true := by
  simp only [State.hasPermission, State.permissionAt, clearRange]
  by_cases inside : other = block ∧ low ≤ offset ∧ offset < high
  · rw [ite_eq_left inside]
    exact ⟨fun impossible => absurd impossible Bool.false_ne_true, fun held => absurd inside held.1⟩
  · rw [ite_eq_right inside]
    exact ⟨fun held => ⟨inside, held⟩, fun held => held.2⟩

/-- **Two frees that succeed one after the other succeed in the other order, with the same
memory.** -/
theorem State.free_comm {memory first second : State} {block other : Block}
    {low high low' high' : Int} (one : memory.free block low high = some first)
    (two : first.free other low' high' = some second) :
    ∃ middle, memory.free other low' high' = some middle ∧
      middle.free block low high = some second := by
  obtain ⟨available, rfl⟩ := (free_eq_some_iff ..).mp one
  obtain ⟨available', rfl⟩ := (free_eq_some_iff ..).mp two
  have kept := fun offset lower upper =>
    (hasPermission_cleared ..).mp (available' offset lower upper)
  refine ⟨_, (free_eq_some_iff ..).mpr ⟨fun offset lower upper => (kept offset lower upper).2, rfl⟩,
    (free_eq_some_iff ..).mpr ⟨fun offset lower upper => (hasPermission_cleared ..).mpr
      ⟨fun inside => (kept offset inside.2.1 inside.2.2).1 ⟨inside.1.symm, lower, upper⟩,
        available offset lower upper⟩, ?_⟩⟩
  simp only [State.mk.injEq, true_and, and_true]
  exact ⟨clearRange_comm .., clearRange_comm ..⟩

/-- **A list of ranges can be freed in every order, with the same memory.** -/
theorem State.freeList_perm {ranges reordered : List (Block × Int × Int)}
    (permuted : ranges.Perm reordered) :
    ∀ {memory freed : State}, memory.freeList ranges = some freed →
      memory.freeList reordered = some freed := by
  induction permuted with
  | nil => exact id
  | cons range _ inductionHypothesis =>
      obtain ⟨block, low, high⟩ := range
      intro memory freed freeing
      simp only [State.freeList] at freeing ⊢
      cases head : memory.free block low high with
      | none => rw [head] at freeing; cases freeing
      | some middle =>
          rw [head] at freeing
          exact inductionHypothesis freeing
  | swap range range' ranges =>
      obtain ⟨block, low, high⟩ := range
      obtain ⟨other, low', high'⟩ := range'
      intro memory freed freeing
      simp only [State.freeList] at freeing ⊢
      cases head : memory.free other low' high' with
      | none => rw [head] at freeing; cases freeing
      | some first =>
          rw [head] at freeing
          dsimp only at freeing
          cases next : first.free block low high with
          | none => rw [next] at freeing; cases freeing
          | some second =>
              rw [next] at freeing
              obtain ⟨middle, one, two⟩ := State.free_comm head next
              rw [one]
              dsimp only
              rw [two]
              exact freeing
  | trans _ _ first second => exact fun freeing => second (first freeing)

end CertiLean.CompCert.V318.Concrete.Memory
