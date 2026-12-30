/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Source

/-!
# One step of UTF-8 validation on arbitrary bytes

Relate the ordered four-mask classification to the actual Lean
validator. No string validity premise is used. A truncated encoding
fails before trying to read any missing byte.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open ByteArray.utf8DecodeChar?
open Utf8Position

def validAt (xs : ByteArray) (i : Nat) (before : i < xs.size) : Option Nat → Bool
  | some 1 => true
  | some 2 =>
    if h : i + 1 < xs.size then verify₂ xs[i] xs[i+1] else false
  | some 3 =>
    if h : i + 2 < xs.size then verify₃ xs[i] xs[i+1] xs[i+2] else false
  | some 4 =>
    if h : i + 3 < xs.size then verify₄ xs[i] xs[i+1] xs[i+2] xs[i+3] else false
  | _ => false

theorem specification (xs : ByteArray) (i : Nat) (before : i < xs.size) :
    xs.validateUTF8At i = validAt xs i before (width xs[i]) := by
  rw [Utf8Get.parse]
  unfold ByteArray.validateUTF8At
  rw [dite_eq_left before]
  split <;> rename_i eq <;> simp only [eq, verify₁, Utf8Get.count, validAt]

theorem width_eq {c : UInt8} (h : c.IsUTF8FirstByte) :
    (width c).getD 0 = c.utf8ByteSize h := by
  unfold width UInt8.utf8ByteSize
  rcases h with h | h | h | h <;> (repeat' split) <;> first | rfl | contradiction

theorem fits {xs : ByteArray} {i : Nat} (inside : i < xs.size)
    (accepted : xs.validateUTF8At i = true) :
    i + (width xs[i]).getD 0 ≤ xs.size := by
  rw [specification xs i inside] at accepted
  cases h : width xs[i] with
  | none => simp; omega
  | some n =>
    rw [h] at accepted
    match n with
    | 1 => exact inside
    | 2 | 3 | 4 =>
      simp only [validAt] at accepted
      split at accepted <;> first | contradiction | (simp; omega)
    | 0 | _+5 => contradiction

end CertiLean.Tactic.Header.Inline.Utf8Validate
