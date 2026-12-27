/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Literal

/-!
# `String.Pos.Raw.set` on the bytes of a string

`String.Pos.Raw.set text ⟨n⟩ c` replaces the character that starts at byte `n` of `text` by `c`
(`String.Pos.Raw.utf8SetAux` over the characters), and keeps `text` when no character starts
there. This module states it on the bytes that the runtime stores (`stringRuntimeBytes`), in the
two cases that `lean_string_utf8_set` handles without a copy:

* `set_of_le`: at a byte position at or past the end the string is kept.
* `stringRuntimeBytes_set`: at a byte position before the end whose byte is below 128 (an ASCII
  character, which starts at that byte), with a character `c` below 128, the bytes are the old
  bytes with the byte `n` replaced by `c.toUInt8`.
* `length_set`: the length in characters is kept at every position.

The lemmas on lists of characters under them are `utf8SetAux_flatMap` and `utf8SetAux_of_le`;
`lt_of_getElem_utf8EncodeChar` says that a byte below 128 of the encoding of a character is its
first byte and the character is below 128.
-/

@[expose] public section

namespace CertiLean.Runtime.StringSet

open CertiLean.Runtime (stringRuntimeBytes)

/-- A character below 128 is encoded as the one byte of its code point. -/
theorem utf8EncodeChar_of_lt (c : Char) (h : c.val.toNat < 128) :
    String.utf8EncodeChar c = [c.toUInt8] := by
  simp only [String.utf8EncodeChar]
  rw [ite_eq_left (by omega)]
  rfl

/-- A byte below 128 of the UTF-8 encoding of a character is its first byte, and the character
is below 128: every byte of a longer encoding is at least 128. -/
theorem lt_of_getElem_utf8EncodeChar (d : Char) (k : Nat)
    (hk : k < (String.utf8EncodeChar d).length)
    (small : ((String.utf8EncodeChar d)[k]).toNat < 128) : k = 0 ∧ d.val.toNat < 128 := by
  simp only [String.utf8EncodeChar] at hk small
  split at hk <;> rename_i h1
  · simp only [List.length_cons, List.length_nil] at hk
    exact ⟨by omega, by omega⟩
  · exfalso
    split at hk <;> rename_i h2
    · simp only [ite_eq_right h1, ite_eq_left h2] at small
      match k, hk with
      | 0, _ => simp [UInt8.toNat_ofNat] at small; omega
      | 1, _ => simp [UInt8.toNat_ofNat] at small; omega
    · split at hk <;> rename_i h3
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at small
        match k, hk with
        | 0, _ => simp [UInt8.toNat_ofNat] at small; omega
        | 1, _ => simp [UInt8.toNat_ofNat] at small; omega
        | 2, _ => simp [UInt8.toNat_ofNat] at small; omega
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at small
        match k, hk with
        | 0, _ => simp [UInt8.toNat_ofNat] at small; omega
        | 1, _ => simp [UInt8.toNat_ofNat] at small; omega
        | 2, _ => simp [UInt8.toNat_ofNat] at small; omega
        | 3, _ => simp [UInt8.toNat_ofNat] at small; omega

/-- On a list of characters whose encoding starts at byte `i`, the replacement by `c` below 128
at the byte `i + k` of the encoding, a byte below 128, replaces that byte by `c.toUInt8` in the
encoding. -/
theorem utf8SetAux_flatMap (c : Char) (hc : c.val.toNat < 128) :
    ∀ (cs : List Char) (i k : Nat) (hk : k < (cs.flatMap String.utf8EncodeChar).length),
      ((cs.flatMap String.utf8EncodeChar)[k]).toNat < 128 →
      (String.Pos.Raw.utf8SetAux c cs ⟨i⟩ ⟨i + k⟩).flatMap String.utf8EncodeChar =
        (cs.flatMap String.utf8EncodeChar).set k c.toUInt8
  | [], _, _, hk, _ => by simp at hk
  | d :: ds, i, k, hk, small => by
    simp only [List.flatMap_cons] at hk small ⊢
    by_cases inside : k < (String.utf8EncodeChar d).length
    · rw [List.getElem_append_left inside] at small
      obtain ⟨rfl, ascii⟩ := lt_of_getElem_utf8EncodeChar d k inside small
      rw [String.Pos.Raw.utf8SetAux, ite_eq_left (by simp), List.flatMap_cons,
        utf8EncodeChar_of_lt c hc, utf8EncodeChar_of_lt d ascii]
      rfl
    · have pos : 0 < (String.utf8EncodeChar d).length := by
        simp [String.length_utf8EncodeChar, Char.utf8Size_pos]
      rw [List.getElem_append_right (by omega)] at small
      rw [String.Pos.Raw.utf8SetAux, ite_eq_right (by simp [String.Pos.Raw.ext_iff]; omega),
        List.flatMap_cons, List.set_append_right _ _ (by omega)]
      congr 1
      have := utf8SetAux_flatMap c hc ds (i + d.utf8Size) (k - (String.utf8EncodeChar d).length)
        (by simp only [List.length_append] at hk; omega) small
      rw [String.length_utf8EncodeChar] at this ⊢
      have e : i + d.utf8Size + (k - d.utf8Size) = i + k := by
        rw [String.length_utf8EncodeChar] at inside; omega
      rw [e] at this
      exact this

/-- On a list of characters whose encoding starts at byte `i`, the replacement at a byte at or
past the end of the encoding keeps the list. -/
theorem utf8SetAux_of_le (c : Char) :
    ∀ (cs : List Char) (i p : Nat), i + (cs.flatMap String.utf8EncodeChar).length ≤ p →
      String.Pos.Raw.utf8SetAux c cs ⟨i⟩ ⟨p⟩ = cs
  | [], _, _, _ => rfl
  | d :: ds, i, p, le => by
    simp only [List.flatMap_cons, List.length_append, String.length_utf8EncodeChar] at le
    have := Char.utf8Size_pos d
    rw [String.Pos.Raw.utf8SetAux, ite_eq_right (by simp [String.Pos.Raw.ext_iff]; omega)]
    congr 1
    exact utf8SetAux_of_le c ds (i + d.utf8Size) p (by omega)

/-- The encoding of the characters of a string is its bytes. -/
theorem flatMap_toList (text : String) :
    text.toList.flatMap String.utf8EncodeChar = text.toByteArray.data.toList := by
  rw [← String.utf8Encode_toList, List.utf8Encode]

/-- The encoding of the characters of a string has its UTF-8 size. -/
theorem length_flatMap_toList (text : String) :
    (text.toList.flatMap String.utf8EncodeChar).length = text.utf8ByteSize := by
  rw [flatMap_toList, ← String.size_toByteArray]
  rfl

/-- **At or past the end the string is kept.** -/
theorem set_of_le (text : String) (c : Char) {i : Nat} (le : text.utf8ByteSize ≤ i) :
    String.Pos.Raw.set text ⟨i⟩ c = text := by
  have := utf8SetAux_of_le c text.toList 0 i (by rw [length_flatMap_toList]; omega)
  simp only [String.Pos.Raw.set]
  rw [show (0 : String.Pos.Raw) = ⟨0⟩ from rfl, this, String.ofList_toList]

/-- **An ASCII character replaced by an ASCII character.** At a byte `i` before the end of
`text` whose byte `b` is below 128, the bytes of `String.Pos.Raw.set text ⟨i⟩ c` for a character
`c` below 128 are the bytes of `text` with the byte `i` replaced by `c.toUInt8`. -/
theorem stringRuntimeBytes_set (text : String) {i : Nat} {b : UInt8} (c : Char)
    (hc : c.val.toNat < 128) (below : i < text.utf8ByteSize)
    (byte : (stringRuntimeBytes text)[i]? = some b) (ascii : b.toNat < 128) :
    stringRuntimeBytes (String.Pos.Raw.set text ⟨i⟩ c) =
      (stringRuntimeBytes text).set i c.toUInt8 := by
  have hk : i < (text.toList.flatMap String.utf8EncodeChar).length := by
    rw [length_flatMap_toList]; exact below
  have small : ((text.toList.flatMap String.utf8EncodeChar)[i]).toNat < 128 := by
    have : (stringRuntimeBytes text)[i]? = some (text.toList.flatMap String.utf8EncodeChar)[i] := by
      simp only [stringRuntimeBytes, ← flatMap_toList]
      rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    rw [this] at byte
    cases byte
    exact ascii
  have := utf8SetAux_flatMap c hc text.toList 0 i hk small
  simp only [Nat.zero_add] at this
  simp only [stringRuntimeBytes, String.Pos.Raw.set, ← flatMap_toList, String.toList_ofList]
  rw [show (0 : String.Pos.Raw) = ⟨0⟩ from rfl, this, List.set_append_left _ _ hk]

/-- The replacement keeps the number of characters. -/
theorem length_utf8SetAux (c : Char) :
    ∀ (cs : List Char) (i p : String.Pos.Raw),
      (String.Pos.Raw.utf8SetAux c cs i p).length = cs.length
  | [], _, _ => rfl
  | d :: ds, i, p => by
    rw [String.Pos.Raw.utf8SetAux]
    split
    · rfl
    · simp only [List.length_cons, length_utf8SetAux c ds]

/-- `String.Pos.Raw.set` keeps the length in characters. -/
theorem length_set (text : String) (p : String.Pos.Raw) (c : Char) :
    (String.Pos.Raw.set text p c).length = text.length := by
  simp only [String.Pos.Raw.set, ← String.length_toList, String.toList_ofList, length_utf8SetAux]

/-- At the end of a prefix, replace the next character, leaving the suffix alone. -/
theorem utf8SetAux_split (c d : Char) (tail : List Char) :
    ∀ (front : List Char) (i n : Nat),
      i + (front.flatMap String.utf8EncodeChar).length = n →
      String.Pos.Raw.utf8SetAux c (front ++ d :: tail) ⟨i⟩ ⟨n⟩ = front ++ c :: tail
  | [], i, n, eq => by
    simp at eq
    subst n
    simp [String.Pos.Raw.utf8SetAux]
  | x :: xs, i, n, eq => by
    simp only [List.flatMap_cons, List.length_append, String.length_utf8EncodeChar] at eq
    have := x.utf8Size_pos
    rw [List.cons_append, String.Pos.Raw.utf8SetAux,
      ite_eq_right (by simp [String.Pos.Raw.ext_iff]; omega), List.cons_append]
    exact congrArg (x :: ·) (utf8SetAux_split c d tail xs (i + x.utf8Size) n (by omega))

/-- The raw byte-index operation and the position operation replace the same character. -/
theorem raw_eq_pos {s : String} (p : s.Pos) (hp : p ≠ s.endPos) (c : Char) :
    String.Pos.Raw.set s p.offset c = p.set c hp := by
  have split := congrArg String.toList (String.Pos.eq_copy_sliceTo_append_get hp)
  simp only [String.toList_append, String.toList_singleton, List.append_assoc, List.cons_append,
    List.nil_append] at split
  rw [String.Pos.set_eq_append]
  apply String.toList_inj.mp
  simp only [String.Pos.Raw.set, String.toList_ofList, String.toList_append,
    String.toList_singleton, List.append_assoc, List.cons_append, List.nil_append]
  rw [split]
  exact utf8SetAux_split c _ _ _ 0 p.offset.byteIdx (by
    rw [length_flatMap_toList, String.Slice.utf8ByteSize_copy, String.utf8ByteSize_sliceTo,
      Nat.zero_add])

end CertiLean.Runtime.StringSet
