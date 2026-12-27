/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EmitC.NumberTrie

/-!
# Looking up growing lists during lowering

A declaration pushes a binding onto a list. A fixed depth lets all the
lookups on that list reuse the index of its tail during kernel evaluation.
The depth affects only the length of the bucket scans.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

/-- Index the values at their full numeric keys. The remainder chooses
a bucket and collisions are resolved by comparing the full keys. -/
noncomputable def numberIndex {α : Type} (key : α → Nat) (depth : Nat) :
    List α → KeyTrie Nat α :=
  List.rec (motive := fun _ => KeyTrie Nat α) (.empty depth)
    fun x _ rest => rest.insert (key x % 65521) (key x, x)

/-- The first value with the requested key, from the corresponding bucket.
For an empty list the result reduces even with a symbolic key. -/
noncomputable def lookupNumber {α : Type} (key : α → Nat) (depth n : Nat) (xs : List α) :
    Option α :=
  match xs with
  | [] => none
  | _ :: _ => ((numberIndex key depth xs).bucket (n % 65521)).lookup n

/-- The index preserves list order, including at duplicate keys. -/
theorem lookupNumber_eq {α : Type} (key : α → Nat) (depth n : Nat) (xs : List α) :
    lookupNumber key depth n xs = xs.find? (fun x => n == key x) := by
  have base (xs : List α) : lookupNumber key depth n xs =
      ((numberIndex key depth xs).bucket (n % 65521)).lookup n := by
    cases xs with
    | nil => simp [lookupNumber, numberIndex, KeyTrie.bucket_empty]
    | cons => rfl
  rw [base]
  induction xs with
  | nil => simp [numberIndex, KeyTrie.bucket_empty]
  | cons x xs ih =>
    change ((KeyTrie.insert (key x % 65521) (key x, x)
      (numberIndex key depth xs)).bucket (n % 65521)).lookup n = _
    rw [KeyTrie.lookup_bucket_insert _ _ _ _ _ (fun h => by rw [eq_of_beq h])]
    rw [List.find?_cons, ih]
    cases n == key x <;> rfl

end CertiLean.EmitC.ToClight
