/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Position.Source

/-!
# Locating the previous UTF-8 boundary

Lean's reference definition scans the character list from the front.
The C implementation scans bytes backwards. They meet at the unique
character whose initial and final byte offsets straddle the requested
position. This argument also covers a position inside a character.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

local notation "Raw" => _root_.String.Pos.Raw

theorem prefix_mono (xs : List Char) {i j : Nat} (ordered : i ≤ j) :
    (_root_.String.ofList (xs.take i)).utf8ByteSize ≤
      (_root_.String.ofList (xs.take j)).utf8ByteSize := by
  have eq := List.take_append_drop i (xs.take j)
  rw [List.take_take, Nat.min_eq_left ordered] at eq
  have h := congrArg (fun l => (_root_.String.ofList l).utf8ByteSize) eq
  simp only [String.ofList_append, String.utf8ByteSize_append] at h
  omega

/-- Beyond the last character, the source function returns the immediate
predecessor, independently of the final character's encoded width. -/
theorem prior_beyond (l : List Char) (i p : Raw)
    (past : i.byteIdx + (_root_.String.ofList l).utf8ByteSize < p.byteIdx) :
    (String.Pos.Raw.utf8PrevAux l i p).byteIdx = p.byteIdx - 1 := by
  induction l generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [size_cons] at past
    have lt : ¬ p ≤ i + c := by
      change ¬ p.byteIdx ≤ i.byteIdx + c.utf8Size
      omega
    simp only [String.Pos.Raw.utf8PrevAux, ite_eq_right lt]
    apply ih
    change i.byteIdx + c.utf8Size + _ < _
    omega

/-- The source scan finds a character with starting index strictly
before the position and ending index at or after it. -/
theorem prior_interval (l : List Char) (i p : Raw) (positive : i.byteIdx < p.byteIdx)
    (inside : p.byteIdx ≤ i.byteIdx + (_root_.String.ofList l).utf8ByteSize) :
    ∃ j, (String.Pos.Raw.utf8PrevAux l i p).byteIdx =
        i.byteIdx + (_root_.String.ofList (l.take j)).utf8ByteSize ∧
      p.byteIdx ≤ i.byteIdx + (_root_.String.ofList (l.take (j + 1))).utf8ByteSize := by
  induction l generalizing i with
  | nil => simp at inside; omega
  | cons c cs ih =>
    rw [size_cons] at inside
    simp only [String.Pos.Raw.utf8PrevAux]
    split
    · next le =>
      change p.byteIdx ≤ i.byteIdx + c.utf8Size at le
      exact ⟨0, by simp, by simpa using le⟩
    · next gt =>
      change ¬ p.byteIdx ≤ i.byteIdx + c.utf8Size at gt
      obtain ⟨j, eq, le⟩ := ih (i + c) (Nat.lt_of_not_ge gt)
        (by change p.byteIdx ≤ i.byteIdx + c.utf8Size + _; omega)
      refine ⟨j + 1, ?_, ?_⟩
      · rw [List.take_succ_cons, size_cons, ← Nat.add_assoc]
        exact eq
      · rw [List.take_succ_cons, size_cons, ← Nat.add_assoc]
        exact le

variable {s : _root_.String} {n : Nat}

def prior (s : _root_.String) (n : Nat) := (String.Pos.Raw.prev s ⟨n⟩).byteIdx

theorem prior_past (past : s.utf8ByteSize < n) : prior s n = n - 1 :=
  prior_beyond s.toList 0 ⟨n⟩ (by simpa using past)

theorem prior_lt (pos : 0 < n) : prior s n < n :=
  String.Pos.Raw.prev_lt_of_pos s ⟨n⟩ (by simp [String.Pos.Raw.ext_iff, Nat.ne_of_gt pos])

/-- The sole leading byte in the backwards scan range is its left endpoint. -/
theorem prior_first (pos : 0 < n) (inside : n ≤ s.utf8ByteSize) {i : Nat}
    (after : prior s n ≤ i) (before : i < n) :
    (width (s.toByteArray[i]'(Nat.lt_of_lt_of_le before inside))).isSome =
      decide (i = prior s n) := by
  have load : i < s.utf8ByteSize := Nat.lt_of_lt_of_le before inside
  obtain ⟨j, eq, le⟩ := prior_interval s.toList 0 ⟨n⟩ pos (by simpa using inside)
  change n ≤ _ at le
  change prior s n = _ at eq
  simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add] at eq le
  rw [recognized, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro first
    have valid : (⟨i⟩ : Raw).IsValid s :=
      String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr (.inr ⟨load, first⟩)
    obtain ⟨k, ek⟩ := String.Pos.Raw.isValid_iff_exists_take_toList.mp valid
    change i = _ at ek
    by_cases lower : k ≤ j
    · have h := prefix_mono s.toList lower
      omega
    · have h := prefix_mono s.toList (show j + 1 ≤ k from Nat.lt_of_not_ge lower)
      omega
  · intro h
    have valid : (⟨i⟩ : Raw).IsValid s :=
      String.Pos.Raw.isValid_iff_exists_take_toList.mpr ⟨j, h.trans eq⟩
    rcases String.Pos.Raw.isValid_iff_isUTF8FirstByte.mp valid with endEq | ⟨_, first⟩
    · have same : i = s.utf8ByteSize := congrArg String.Pos.Raw.byteIdx endEq
      omega
    · exact first

end CertiLean.Tactic.Header.Inline.Utf8Position
