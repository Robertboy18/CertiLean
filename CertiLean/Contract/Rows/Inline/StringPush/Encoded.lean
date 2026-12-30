/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import Init.Data.String.Decode

/-!
# Bytes written by Lean’s inline string push
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

/-- The scalar bits selected by each assignment in the UTF-8 writer.
Both the C expressions and the octets in memory use this description. -/
inductive Part where
  | ascii
  | lead (bits tag : UInt32)
  | follow (bits : UInt32)

/-- Value of a right hand side before the cast to unsigned char. -/
def Part.word (c : UInt32) : Part → UInt32
  | .ascii => c
  | .lead bits tag => tag ||| (c >>> bits)
  | .follow bits => 0x80 ||| ((c >>> bits) &&& 0x3f)

/-- A test on the character and the bytes written if the test succeeds. -/
abbrev Branch := UInt32 × List Part

/-- Thresholds in the order in which the header tests them. -/
def thresholds : List Branch :=
  [(0x80, [.ascii]), (0x800, [.lead 6 0xc0, .follow 0]),
   (0x10000, [.lead 12 0xe0, .follow 6, .follow 0])]

/-- The final arm handles four-byte sequences. -/
def four : List Part := [.lead 18 0xf0, .follow 12, .follow 6, .follow 0]

/-- Select the first arm whose bound holds. -/
def select (c : UInt32) : List Branch → List Part
  | [] => four
  | (bound, bytes) :: more => if c < bound then bytes else select c more

/-- The bytes selected by the header, in store order. -/
def parts (c : UInt32) : List Part := select c thresholds

/-- The leader has no bits above its payload. Lean masks them explicitly. -/
private theorem mask (b : UInt8) (n : Nat) (m : UInt8)
    (eq : m.toNat = 2 ^ n - 1) (fits : b.toNat < 2 ^ n) : b &&& m = b := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt fits]

/-- Lean and C select the same bytes for every Unicode scalar, including zero. -/
theorem encoded (c : Char) :
    (String.singleton c).toUTF8.data.toList =
      (parts c.val).map (fun p => (p.word c.val).toUInt8) := by
  have valid : c.val.toNat < 0x110000 := by
    have hc := c.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at hc
    omega
  change c.toNat < 0x110000 at valid
  change (String.singleton c).toByteArray.data.toList = _
  rw [String.toByteArray_singleton, List.utf8Encode_singleton,
    String.utf8EncodeChar_eq_utf8EncodeCharFast]
  simp [String.utf8EncodeCharFast, parts, select, thresholds, four, UInt32.le_iff_toNat_le,
    UInt32.lt_iff_toNat_lt]
  repeat' first | omega | split
  all_goals
    simp [Part.word, UInt8.or_comm, UInt32.toUInt8_or, UInt32.toUInt8_and]
  all_goals
    first | rw [mask _ 5 0x1f rfl] | rw [mask _ 4 0x0f rfl] | rw [mask _ 3 0x07 rfl]
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- The same width advances the size field and locates the terminating byte. -/
theorem length_parts (c : Char) : (parts c.val).length = (String.singleton c).utf8ByteSize := by
  have eq := congrArg List.length (encoded c)
  simpa [List.utf8Encode_singleton] using eq.symm

end CertiLean.Tactic.Header.Inline.StringPush
