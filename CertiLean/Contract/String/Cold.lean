/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.String.Byte

/-!
# The contracts of the slow paths of the fast UTF-8 reads

`lean_string_utf8_get_fast` and `lean_string_utf8_next_fast` are `static inline` functions of
`lean.h`. They answer for a character of one byte themselves, and call a function of the runtime
library for the others, compiled C++ without a body in the header (`src/runtime/object.cpp`):

* `stringGetColdEntry`: `lean_string_utf8_get_fast_cold(str, i, size, c)` decodes the character of
  two to four bytes at `i`. The contract is about the bytes of a string object, a position at which
  `ByteArray.utf8DecodeChar?` decodes a character, and the first byte `c` of this character, which
  has the bit `0x80`. The result is the code point of the character.
* `stringNextColdEntry`: `lean_string_utf8_next_fast_cold(i, c)` reads no memory. It adds to `i` the
  size that the first byte `c` gives (`sizeFromFirst`), for every byte `c`, and boxes the sum. The
  contract is about the sums below `2 ^ 63`, whose box is a tagged number.

Neither changes the memory. The models that meet the contracts are in `stringGetCold_model` and
`stringNextCold_rule`. `first_ascii` and `size_of_first` connect the two halves of the inline
functions with the decoder of Lean.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/-- The C type `char const *`. -/
abbrev charactersType : Clight.CType := .pointer (.int .i8 .signed Clight.noAttr) Clight.noAttr

/-! ## The decoder -/

/-- A decoded character whose first byte does not have the bit `0x80` is this byte. -/
theorem first_ascii {bytes : ByteArray} {n : Nat} {c : Char}
    (decoded : bytes.utf8DecodeChar? n = some c) (before : n < bytes.size)
    (ascii : bytes[n] &&& 0x80 = 0) : c.val = bytes[n].toUInt32 := by
  unfold ByteArray.utf8DecodeChar? at decoded
  rw [dite_eq_left before] at decoded
  have first : ByteArray.utf8DecodeChar?.parseFirstByte bytes[n] = .done := by
    simp [ByteArray.utf8DecodeChar?.parseFirstByte, ascii]
  split at decoded
  all_goals simp_all [ByteArray.utf8DecodeChar?.assemble₁]
  rw [← decoded]

/-- The number of bytes that `lean_string_utf8_next_fast_cold` reads off the first byte. -/
def sizeFromFirst (c : UInt8) : Nat :=
  if c &&& 0xe0 = 0xc0 then 2 else if c &&& 0xf0 = 0xe0 then 3 else
  if c &&& 0xf8 = 0xf0 then 4 else 1

/-- The first byte of a decoded character gives its size: 1 without the bit `0x80`, and
`sizeFromFirst` with it. -/
theorem size_of_first {bytes : ByteArray} {n : Nat} {c : Char}
    (decoded : bytes.utf8DecodeChar? n = some c) (before : n < bytes.size) :
    c.utf8Size = if bytes[n] &&& 0x80 = 0 then 1 else sizeFromFirst bytes[n] := by
  have isSome : (bytes.utf8DecodeChar? n).isSome := by rw [decoded]; rfl
  have same : bytes.utf8DecodeChar n isSome = c := by
    simp [ByteArray.utf8DecodeChar, decoded]
  have first := ByteArray.isUTF8FirstByte_of_isSome_utf8DecodeChar? isSome
  rw [← same, ByteArray.utf8Size_utf8DecodeChar]
  unfold UInt8.utf8ByteSize sizeFromFirst
  rcases first with h | h | h | h <;> (repeat' split) <;> first | rfl | contradiction

/-! ## The character -/

/-- The calls of `uint32_t lean_string_utf8_get_fast_cold(char const * str, size_t i, size_t size,
unsigned char c)` that the contract admits: `str` and `size` are the characters and the size word of
a string object, `i` is a position at which a character is decoded, and `c` is its first byte, with
the bit `0x80`. The result is the code point, and the memory is unchanged. -/
def StringGetCold (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block text n c, ∃ before : n < text.toByteArray.size,
    arguments = [.pointer block (Offset.ofInt 32), .long (UInt64.ofNat n),
      .long (UInt64.ofNat (text.utf8ByteSize + 1)), .int text.toByteArray[n].toUInt32] ∧
    stringObjectRep.holds memory text (.pointer block Offset.zero) ∧
    ¬ text.toByteArray[n] &&& 0x80 = 0 ∧ text.toByteArray.utf8DecodeChar? n = some c ∧
    result = .int c.val ∧ finalMemory = memory

/-- The registry entry of `lean_string_utf8_get_fast_cold`. -/
def stringGetColdEntry : Entry where
  spec := ⟨"lean_string_utf8_get_fast_cold", [charactersType,
      ScalarClight.uint64Type, ScalarClight.uint64Type, ScalarClight.uint8Type],
    ScalarClight.uint32Type⟩
  rule _ := StringGetCold

/-- The character that Lean decodes at a position of the string that the memory has at a block
(`stringTextModel`). -/
def stringGetColdModel (memory : Memory.State) : List Value → Option Value
  | [.pointer block _, .long i, _, _] => do
      let text ← stringTextModel memory block
      let c ← text.toByteArray.utf8DecodeChar? i.toNat
      some (.int c.val)
  | _ => none

/-- **Every character of a string whose first byte has the bit `0x80` has a result**, that of the
model. -/
theorem stringGetCold_model {memory : Memory.State} {block : Block} {text : String} {n : Nat}
    {c : Char} (holds : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (before : n < text.toByteArray.size) (long : ¬ text.toByteArray[n] &&& 0x80 = 0)
    (decoded : text.toByteArray.utf8DecodeChar? n = some c) :
    let arguments := [.pointer block (Offset.ofInt 32), .long (UInt64.ofNat n),
      .long (UInt64.ofNat (text.utf8ByteSize + 1)), .int text.toByteArray[n].toUInt32]
    ∃ result, stringGetColdModel memory arguments = some result ∧
      StringGetCold arguments memory result memory := by
  refine ⟨_, ?_, block, text, n, c, before, rfl, holds, long, decoded, rfl, rfl⟩
  have small : n < 2 ^ 64 := by
    obtain ⟨_, _, bounded, _⟩ := holds
    have : n < text.utf8ByteSize := before
    have size : UInt64.size = 2 ^ 64 := rfl
    unfold stringDataOffset at bounded
    omega
  simp only [stringGetColdModel, stringTextModel_of_holds holds, UInt64.toNat_ofNat_of_lt' small,
    Option.bind_eq_bind, Option.bind_some, decoded]

attribute [contract_row "lean_string_utf8_get_fast_cold" stringGetCold_model] stringGetColdEntry

/-! ## The next position -/

/-- The registry entry of `lean_obj_res lean_string_utf8_next_fast_cold(size_t i, unsigned char c)`:
at every word `i` and every byte `c`, the scalar object of `i` plus the size that `c` gives, where
that is below `2 ^ 63`. The memory is unchanged. -/
def stringNextColdEntry : Entry where
  spec := ⟨"lean_string_utf8_next_fast_cold", [ScalarClight.uint64Type, ScalarClight.uint8Type],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ arguments memory result finalMemory :=
    ∃ n c, arguments = [.long (UInt64.ofNat n), .int c.toUInt32] ∧
      n + sizeFromFirst c < Source.Model.bound ∧
      result = .long (taggedWord (n + sizeFromFirst c)) ∧ finalMemory = memory

/-- **Every position and every first byte have a result**, if it is below `2 ^ 63`. -/
theorem stringNextCold_rule {ghost : MpzGhost} {memory : Memory.State} {n : Nat} {c : UInt8}
    (small : n + sizeFromFirst c < Source.Model.bound) :
    stringNextColdEntry.rule ghost [.long (UInt64.ofNat n), .int c.toUInt32] memory
      (.long (taggedWord (n + sizeFromFirst c))) memory :=
  ⟨n, c, rfl, small, rfl, rfl⟩

attribute [contract_row "lean_string_utf8_next_fast_cold" stringNextCold_rule] stringNextColdEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
