/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EmitC.NumberTrie

/-!
# Looking up growing lists during lowering

A declaration pushes a binding onto a list. A fixed depth lets all the
lookups on that list reuse the index of its tail during kernel evaluation.
The depth affects only the length of the bucket scans.
-/

namespace CertiLean.EmitC.ToClight

/-- Base-256 encoding with a leading one to distinguish trailing zero bytes. -/
noncomputable def byteNumber : List UInt8 → Nat :=
  List.rec (motive := fun _ => Nat) 1 (fun byte _ n => n * 256 + byte.toNat)

/-- The leading one survives every digit. -/
private theorem byteNumber_pos (xs : List UInt8) : 0 < byteNumber xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons b xs ih =>
    change 0 < byteNumber xs * 256 + b.toNat
    omega

/-- The low byte determines the first character byte and the quotient
determines the remaining bytes. -/
theorem byteNumber_inj {xs ys : List UInt8} : byteNumber xs = byteNumber ys ↔ xs = ys := by
  refine ⟨fun h => ?_, congrArg _⟩
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      change 1 = byteNumber ys * 256 + b.toNat at h
      have := byteNumber_pos ys
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      change byteNumber xs * 256 + a.toNat = 1 at h
      have := byteNumber_pos xs
      omega
    | cons b ys =>
      change byteNumber xs * 256 + a.toNat = byteNumber ys * 256 + b.toNat at h
      have ha : a.toNat < 256 := a.toNat_lt
      have hb : b.toNat < 256 := b.toNat_lt
      have eq : a = b := UInt8.toNat_inj.mp (by omega)
      rw [eq, ih (ys := ys) (by omega)]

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
