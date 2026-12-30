/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Position.Source

/-!
# Byte sequences accepted by the source decoder

Lean checks continuation bytes as well as the resulting code point.
The runtime core relies on the enclosing string for the continuation
invariant. The following cases extract all the bounds and successful
range checks needed by that core directly from the Lean decoder.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get

open ByteArray.utf8DecodeChar?
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open Utf8Position

def count : FirstByte → Option Nat
  | .done => some 1
  | .oneMore => some 2
  | .twoMore => some 3
  | .threeMore => some 4
  | .invalid => none

theorem parse (b : UInt8) : width b = count (parseFirstByte b) := by
  unfold width parseFirstByte
  simp only [beq_iff_eq]
  repeat' split
  all_goals first | rfl | contradiction

/-- Exact results of the integer expressions in the four decoding branches. -/
inductive Payload (bytes : ByteArray) (i : Nat) (before : i < bytes.size) : UInt32 → Prop
  | ascii (lead : width bytes[i] = some 1) : Payload bytes i before bytes[i].toUInt32
  | pair (lead : width bytes[i] = some 2) (last : i + 1 < bytes.size)
      (low : 0x80 ≤ assemble₂Unchecked bytes[i] bytes[i + 1]) :
      Payload bytes i before (assemble₂Unchecked bytes[i] bytes[i + 1])
  | triple (lead : width bytes[i] = some 3) (last : i + 2 < bytes.size)
      (low : 0x800 ≤ assemble₃Unchecked bytes[i] bytes[i + 1] bytes[i + 2])
      (scalar : assemble₃Unchecked bytes[i] bytes[i + 1] bytes[i + 2] < 0xd800 ∨
        0xdfff < assemble₃Unchecked bytes[i] bytes[i + 1] bytes[i + 2]) :
      Payload bytes i before (assemble₃Unchecked bytes[i] bytes[i + 1] bytes[i + 2])
  | quad (lead : width bytes[i] = some 4) (last : i + 3 < bytes.size)
      (low : 0x10000 ≤ assemble₄Unchecked bytes[i] bytes[i + 1] bytes[i + 2] bytes[i + 3])
      (high : assemble₄Unchecked bytes[i] bytes[i + 1] bytes[i + 2] bytes[i + 3] ≤ 0x10ffff) :
      Payload bytes i before
        (assemble₄Unchecked bytes[i] bytes[i + 1] bytes[i + 2] bytes[i + 3])

/-- A successful Lean decoding supplies the complete range of the last
byte read. In particular the surrogate range is absent. -/
theorem of_decode {bytes : ByteArray} {i : Nat} {c : Char}
    (before : i < bytes.size) (ok : bytes.utf8DecodeChar? i = some c) :
    Payload bytes i before c.val := by
  unfold ByteArray.utf8DecodeChar? at ok
  rw [dite_eq_left before] at ok
  split at ok
  · contradiction
  · next base =>
    unfold assemble₁ at ok
    cases ok
    exact .ascii (by rw [parse, base]; rfl)
  · next base =>
    split at ok
    · next last =>
      simp only [assemble₂] at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      next low =>
        cases ok
        exact .pair (by rw [parse, base]; rfl) last (UInt32.not_lt.mp low)
    · contradiction
  · next base =>
    split at ok
    · next last =>
      simp only [assemble₃] at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      next low =>
        split at ok
        · contradiction
        next scalar =>
          cases ok
          refine .triple (by rw [parse, base]; rfl) last (UInt32.not_lt.mp low) ?_
          by_cases h : assemble₃Unchecked bytes[i] bytes[i + 1] bytes[i + 2] < 0xd800
          · exact .inl h
          · exact .inr (UInt32.not_le.mp (fun le => scalar ⟨UInt32.not_lt.mp h, le⟩))
    · contradiction
  · next base =>
    split at ok
    · next last =>
      simp only [assemble₄] at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      next low =>
        split at ok
        · contradiction
        next high =>
          cases ok
          exact .quad (by rw [parse, base]; rfl) last (UInt32.not_lt.mp low)
            (UInt32.not_lt.mp high)
    · contradiction

/-- A position on a character boundary before the end uses one of these cases. -/
theorem at_valid {s : _root_.String} {n : Nat} (inside : n < s.toByteArray.size)
    (valid : (⟨n⟩ : _root_.String.Pos.Raw).IsValid s) :
    Payload s.toByteArray n inside (String.Pos.Raw.get s ⟨n⟩).val := by
  let pos : s.Pos := ⟨⟨n⟩, valid⟩
  have before : n < s.utf8ByteSize := inside
  have ne : pos ≠ s.endPos :=
    raw_ne_endPos valid
      (by simp [String.Pos.Raw.atEnd, before])
  exact of_decode inside ((decode_offset pos ne).trans (congrArg some (rawGet_offset pos ne).symm))

end CertiLean.Tactic.Header.Inline.Utf8Get
