/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Source

/-!
# Character starts for the optional raw string lookup

A lookup can return `some default`. The precise success condition
therefore comes from the list traversal, independently of the value.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Option

open Utf8Position

local notation "Raw" => _root_.String.Pos.Raw

def start (l : List Char) (i p : Raw) : Prop :=
  (∃ j, p.byteIdx = i.byteIdx + (_root_.String.ofList (l.take j)).utf8ByteSize) ∧
    p.byteIdx < i.byteIdx + (_root_.String.ofList l).utf8ByteSize

theorem start_cons (c : Char) (l : List Char) (i p : Raw) (ne : i ≠ p) :
    start (c :: l) i p ↔ start l (i + c) p := by
  have diff : p.byteIdx ≠ i.byteIdx := by
    cases i
    cases p
    simp_all
    exact fun h => ne h.symm
  unfold start
  rw [size_cons, show (i + c).byteIdx = i.byteIdx + c.utf8Size from rfl, ← Nat.add_assoc]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_ | j, eq⟩
    · exact absurd (by simpa using eq) diff
    · exact ⟨j, by simpa only [List.take_succ_cons, size_cons, ← Nat.add_assoc] using eq⟩
  · rintro ⟨j, eq⟩
    exact ⟨j + 1, by simpa only [List.take_succ_cons, size_cons, ← Nat.add_assoc] using eq⟩

theorem aux (l : List Char) (i p : Raw) :
    (start l i p → String.Pos.Raw.utf8GetAux? l i p = some (String.Pos.Raw.utf8GetAux l i p)) ∧
    (¬ start l i p → String.Pos.Raw.utf8GetAux? l i p = none) := by
  induction l generalizing i with
  | nil =>
    refine ⟨fun ⟨⟨_, eq⟩, lt⟩ => ?_, fun _ => rfl⟩
    simp at eq lt
    omega
  | cons c l ih =>
    rw [String.Pos.Raw.utf8GetAux?, String.Pos.Raw.utf8GetAux]
    by_cases eq : i = p
    · subst p
      have yes : start (c :: l) i i :=
        ⟨⟨0, by simp⟩, by rw [size_cons]; have := Char.utf8Size_pos c; omega⟩
      simp [yes]
    · rw [ite_eq_right eq, ite_eq_right eq, start_cons c l i p eq]
      exact ih _

variable {s : _root_.String} {n : Nat}

theorem spec :
    let ok := (⟨n⟩ : Raw).IsValid s ∧ n < s.utf8ByteSize
    (ok → String.Pos.Raw.get? s ⟨n⟩ = some (String.Pos.Raw.get s ⟨n⟩)) ∧
    (¬ ok → String.Pos.Raw.get? s ⟨n⟩ = none) := by
  have eq : start s.toList 0 ⟨n⟩ ↔ (⟨n⟩ : Raw).IsValid s ∧ n < s.utf8ByteSize := by
    simp [start, String.Pos.Raw.isValid_iff_exists_take_toList]
  have h := aux s.toList 0 ⟨n⟩
  rw [eq] at h
  exact h

end CertiLean.Tactic.Header.Inline.Utf8Option
