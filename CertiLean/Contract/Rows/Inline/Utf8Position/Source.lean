/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Position.Lead

/-!
# Raw positions, including those between UTF-8 code units

A lookup at an invalid byte index returns the default character, whose
UTF-8 size is one. A valid position strictly before the end decodes
a character with the size read from its first byte. This identifies
the C result on the entire string, including continuation bytes.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

open CertiLean.CompCert.V318.Concrete.Runtime

local notation "Raw" => _root_.String.Pos.Raw

theorem size_cons (c : Char) (l : List Char) :
    (_root_.String.ofList (c :: l)).utf8ByteSize =
      c.utf8Size + (_root_.String.ofList l).utf8ByteSize := by
  rw [show c :: l = [c] ++ l from rfl, String.ofList_append, String.utf8ByteSize_append]
  simp

/-- A successful lookup must have encountered a character boundary
strictly before the end of the encoded text. -/
theorem lookup_boundary (l : List Char) (i p : Raw)
    (found : _root_.String.Pos.Raw.utf8GetAux l i p ≠ default) :
    ∃ j, p.byteIdx = i.byteIdx + (_root_.String.ofList (l.take j)).utf8ByteSize ∧
      p.byteIdx < i.byteIdx + (_root_.String.ofList l).utf8ByteSize := by
  induction l generalizing i with
  | nil => exact absurd rfl found
  | cons c cs ih =>
    rw [size_cons]
    rw [String.Pos.Raw.utf8GetAux] at found
    split at found
    · next equal =>
      subst i
      refine ⟨0, by simp, ?_⟩
      have := Char.utf8Size_pos c
      omega
    · obtain ⟨j, eq, lt⟩ := ih _ found
      rw [show (i + c).byteIdx = i.byteIdx + c.utf8Size from rfl] at eq lt
      refine ⟨j + 1, ?_, by omega⟩
      rw [List.take_succ_cons, size_cons, ← Nat.add_assoc]
      exact eq

variable {s : _root_.String} {n : Nat}

/-- A raw lookup at any continuation byte or at or past the end has
the one-byte default value. -/
theorem get_default
    (invalid : ¬ ((⟨n⟩ : Raw).IsValid s ∧ n < s.utf8ByteSize)) :
    (⟨n⟩ : Raw).get s = default := by
  apply Classical.byContradiction
  intro h
  obtain ⟨j, eq, lt⟩ := lookup_boundary s.toList 0 ⟨n⟩ h
  exact invalid ⟨String.Pos.Raw.isValid_iff_exists_take_toList.mpr ⟨j, by simpa using eq⟩,
    by simpa using lt⟩

theorem next_past (past : s.utf8ByteSize ≤ n) :
    (String.Pos.Raw.next s ⟨n⟩).byteIdx = n + 1 := by
  change n + (String.Pos.Raw.get s ⟨n⟩).utf8Size = _
  rw [get_default (fun h => Nat.not_lt_of_ge past h.2)]
  rfl

theorem next_before (inside : n < s.toByteArray.size) :
    (String.Pos.Raw.next s ⟨n⟩).byteIdx = n + (width s.toByteArray[n]).getD 1 := by
  change n + (String.Pos.Raw.get s ⟨n⟩).utf8Size = _
  have before : n < s.utf8ByteSize := inside
  by_cases valid : (⟨n⟩ : Raw).IsValid s
  · let pos : s.Pos := ⟨⟨n⟩, valid⟩
    have ne : pos ≠ s.endPos :=
      Contract.raw_ne_endPos valid (by simp [String.Pos.Raw.atEnd, before])
    have decoded : s.toByteArray.utf8DecodeChar? n = some (String.Pos.Raw.get s ⟨n⟩) :=
      (Contract.decode_offset pos ne).trans (congrArg some (Contract.rawGet_offset pos ne).symm)
    rw [width_of_decoded decoded inside]
  · have missing : ¬ s.toByteArray[n].IsUTF8FirstByte := fun h =>
      valid (String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr (.inr ⟨before, h⟩))
    have none := recognized s.toByteArray[n]
    rw [decide_eq_false missing] at none
    rw [get_default (fun h => valid h.1)]
    cases h : width s.toByteArray[n] with
    | none => rfl
    | some k => simp [h] at none

end CertiLean.Tactic.Header.Inline.Utf8Position
