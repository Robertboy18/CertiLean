/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.StringSet
public import CertiLean.Source.Claim.StringWrite

/-! # The strings returned by source writes -/

@[expose] public section

open CertiLean.Runtime

namespace CertiLean.Runtime.StringSet

/-- A continuation byte is never the offset reached after a prefix of characters. -/
theorem set_invalid (s : String) (c : Char) {n : Nat}
    (invalid : ¬ (⟨n⟩ : String.Pos.Raw).IsValid s) :
    String.Pos.Raw.set s ⟨n⟩ c = s := by
  have aux (cs : List Char) (i : Nat)
      (miss : ∀ k, n ≠ i + (String.ofList (cs.take k)).utf8ByteSize) :
      String.Pos.Raw.utf8SetAux c cs ⟨i⟩ ⟨n⟩ = cs := by
    induction cs generalizing i with
    | nil => rfl
    | cons d ds ih =>
      have ne : n ≠ i := by simpa using miss 0
      rw [String.Pos.Raw.utf8SetAux, ite_eq_right (by simp [String.Pos.Raw.ext_iff, Ne.symm ne])]
      congr 1
      apply ih
      intro k
      simpa only [List.take_succ_cons, String.ofList_cons, String.utf8ByteSize_append,
        String.utf8ByteSize_singleton, Nat.add_assoc] using miss (k + 1)
  rw [String.Pos.Raw.isValid_iff_exists_take_toList, not_exists] at invalid
  rw [String.Pos.Raw.set, show (0 : String.Pos.Raw) = ⟨0⟩ from rfl,
    aux s.toList 0 (by simpa using invalid), String.ofList_toList]

end CertiLean.Runtime.StringSet

namespace CertiLean.Source.Model

variable {s later : State} {a : Address} {o : HeapObject} {text out : String}
  {old : Nat} {r : Value}

/-- In-place writes and both forms of allocation return the updated text. -/
theorem WriteString.result {rule}
    (write : WriteString a o text old s rule out later r) : StringAt later out r := by
  cases write with
  | inPlace =>
    exact ⟨a, stringObject out old, _, _, _, rfl, by simp [State.replaceObject, Heap.insert], rfl⟩
  | copy | unicode => exact ⟨_, _, _, _, _, rfl, State.allocate_lookup _ _, rfl⟩

/-- Every scalar index, including an invalid one, gives the result of the Lean operation. -/
theorem StringWriteOp.SetStep.result {n : Nat} {c : Char}
    (before : StringAt s text (.heap a))
    (step : StringWriteOp.SetStep a o text old s (.tagged n) c later r) :
    StringAt later (String.Pos.Raw.set text ⟨n⟩ c) r := by
  have effect := step.2
  split at effect
  · exact effect.result
  · rename_i miss
    obtain ⟨rfl, rfl⟩ := effect
    by_cases lt : n < text.utf8ByteSize
    · rw [StringSet.set_invalid text c (fun ok => miss ⟨lt, ok⟩)]
      exact before
    · rw [StringSet.set_of_le text c (Nat.le_of_not_lt lt)]
      exact before

end CertiLean.Source.Model
