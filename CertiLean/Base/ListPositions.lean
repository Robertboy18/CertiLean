/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

/-!
# A test at increasing positions of a list

A check that reads the value at each position of a list by `values[position]?` walks from the first value for every
position, so a kernel evaluation takes a number of steps quadratic in the lengths. `allAt` goes through the values once
and tests the value at each position when it gets there. It needs increasing positions and fails without them
(`allAt_sound`), so a check that asks for increasing positions needs no comparison of every two of them either.
-/

@[expose] public section

namespace CertiLean.ListPositions

/-- Whether `test position value` holds for the value of `values` at each position of `positions`, in one pass over
`values`, whose first value has the position `start`. It fails for a position that is not above the one before it and
for one after the last value. -/
def allAt {α : Type} (test : Nat → α → Bool) : Nat → List α → List Nat → Bool
  | _, _, [] => true
  | _, [], _ :: _ => false
  | start, value :: values, position :: rest =>
    bif Nat.beq position start then test position value && allAt test (start + 1) values rest
    else allAt test (start + 1) values (position :: rest)

/-- `allAt` from the position `start` on: the positions increase, none is below `start`, and each has a value that
passes the test. -/
theorem allAt_from {α : Type} {test : Nat → α → Bool} {values : List α} {start : Nat} {positions : List Nat}
    (checked : allAt test start values positions = true) :
    positions.Pairwise (· < ·) ∧ ∀ position ∈ positions, start ≤ position ∧
      ∃ value, values[position - start]? = some value ∧ test position value = true := by
  induction values generalizing start positions with
  | nil =>
    cases positions with
    | nil => exact ⟨.nil, nofun⟩
    | cons position rest => cases checked
  | cons value values ih =>
    cases positions with
    | nil => exact ⟨.nil, nofun⟩
    | cons position rest =>
      have later : ∀ {other : Nat}, start + 1 ≤ other →
          (value :: values)[other - start]? = values[other - (start + 1)]? := by
        intro other above
        rw [show other - start = other - (start + 1) + 1 by omega, List.getElem?_cons_succ]
      rw [allAt] at checked
      cases here : Nat.beq position start with
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true here
        rw [here, cond_true, Bool.and_eq_true] at checked
        obtain ⟨increasing, found⟩ := ih checked.2
        refine ⟨.cons (fun other member => (found other member).1) increasing, fun other member => ?_⟩
        rcases List.mem_cons.mp member with rfl | inRest
        · exact ⟨Nat.le_refl _, value, by rw [Nat.sub_self]; rfl, checked.1⟩
        · obtain ⟨above, held⟩ := found other inRest
          exact ⟨Nat.le_of_succ_le above, by rw [later above]; exact held⟩
      | false =>
        rw [here, cond_false] at checked
        obtain ⟨increasing, found⟩ := ih checked
        refine ⟨increasing, fun other member => ?_⟩
        obtain ⟨above, held⟩ := found other member
        exact ⟨Nat.le_of_succ_le above, by rw [later above]; exact held⟩

/-- **`allAt` over a whole list**: the positions increase, and each is the position of a value that passes the test. -/
theorem allAt_sound {α : Type} {test : Nat → α → Bool} {values : List α} {positions : List Nat}
    (checked : allAt test 0 values positions = true) :
    positions.Pairwise (· < ·) ∧ ∀ position ∈ positions,
      ∃ value, values[position]? = some value ∧ test position value = true :=
  ⟨(allAt_from checked).1, fun position member => ((allAt_from checked).2 position member).2⟩

end CertiLean.ListPositions
