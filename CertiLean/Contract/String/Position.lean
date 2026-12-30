/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.String.Byte

import all CertiLean.Contract.String.Byte

/-!
# The contracts of `lean_string_utf8_next` and `lean_string_utf8_prev`

`String.Pos.Raw.next` and `String.Pos.Raw.prev` are the externs `lean_string_utf8_next` and
`lean_string_utf8_prev`, compiled C++ of the runtime, outside `lean.h`. Their contracts are members
of the family `StringRead` of the reads of a string at a scalar position
(`Contract.String.Byte`), once for every position operation `op` on strings, so determinism,
the absence of a memory effect and the model implementation are those of the family
(`StringRead.det`, `StringRead.memory_eq`, `StringRead.result_eq`, `stringRead_model`):

* `stringPositionRead op`: the scalar object `lean_box` of the result position `op text ⟨n⟩` at a
  position `n` that is a valid position of `text` (the first byte of a character, or the end) or
  lies past the end, when that result position is below `2 ^ 63`; nothing elsewhere.
* `stringPositionEntry symbol op`: the entry `lean_object *symbol(lean_object *, lean_object *)`
  with the rule `StringRead (stringPositionRead op)`; `stringUtf8NextEntry` and
  `stringUtf8PrevEntry` are the entries of `lean_string_utf8_next` at `String.Pos.Raw.next` and of
  `lean_string_utf8_prev` at `String.Pos.Raw.prev`.
* `stringPositionRead_of_position`: the reading at such a position.
* `StringPosition.lt_of_next`, `StringPosition.prev_lt`: a position whose next position is below
  `2 ^ 63` is below `2 ^ 63`, and the position before a position below `2 ^ 63` is below `2 ^ 63`.

## Not covered

A position inside the encoding of a character (where the rule would have to follow the C function
on a byte that starts no character), a position that is not a scalar object (a `Nat` of `2 ^ 63`
or more) and a result position of `2 ^ 63` or more, which has no scalar object, are outside the
contracts: the rule admits no call there, so no theorem built on it says what the runtime returns
at such a position.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The reading of the C function of a position operation `op` on strings: the scalar object of
the result position `op text ⟨n⟩` at a valid position of `text` or at or past its end, when the
result position is below `2 ^ 63`; nothing elsewhere. -/
def stringPositionRead (op : String → String.Pos.Raw → String.Pos.Raw) (text : String) (n : Nat) :
    Option Value :=
  if ((⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n) ∧
      (op text ⟨n⟩).byteIdx < Source.Model.bound then
    some (.long (taggedWord (op text ⟨n⟩).byteIdx))
  else none

/-- The registry entry of `lean_object *symbol(lean_object *, lean_object *)`, with the rule
`StringRead (stringPositionRead op)` at every ghost. -/
def stringPositionEntry (symbol : String) (op : String → String.Pos.Raw → String.Pos.Raw) :
    Entry :=
  stringReadEntry symbol (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (stringPositionRead op)

/-- The registry entry of `lean_string_utf8_next`, the C function of `String.Pos.Raw.next`. -/
def stringUtf8NextEntry : Entry := stringPositionEntry "lean_string_utf8_next" String.Pos.Raw.next

/-- The registry entry of `lean_string_utf8_prev`, the C function of `String.Pos.Raw.prev`. -/
def stringUtf8PrevEntry : Entry := stringPositionEntry "lean_string_utf8_prev" String.Pos.Raw.prev

/-- At a valid position of `text` or at or past its end whose result position is below `2 ^ 63`,
the reading of the C function of `op` is the scalar object of the result position. -/
theorem stringPositionRead_of_position {op : String → String.Pos.Raw → String.Pos.Raw}
    {text : String} {n : Nat}
    (position : (⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n)
    (fits : (op text ⟨n⟩).byteIdx < Source.Model.bound) :
    stringPositionRead op text n = some (.long (taggedWord (op text ⟨n⟩).byteIdx)) :=
  ite_eq_left ⟨position, fits⟩

namespace StringPosition

/-- A position whose next position is below `2 ^ 63` is below `2 ^ 63`: the next position is
larger (`String.Pos.Raw.byteIdx_lt_byteIdx_next`). -/
theorem lt_of_next {text : String} {n : Nat}
    (fits : (String.Pos.Raw.next text ⟨n⟩).byteIdx < Source.Model.bound) :
    n < Source.Model.bound :=
  Nat.lt_trans (String.Pos.Raw.byteIdx_lt_byteIdx_next text ⟨n⟩) fits

/-- The position before a position below `2 ^ 63` is below `2 ^ 63`: it is `0` at `0`
(`String.Pos.Raw.prev_zero`) and smaller elsewhere (`String.Pos.Raw.prev_lt_of_pos`). -/
theorem prev_lt {text : String} {n : Nat} (small : n < Source.Model.bound) :
    (String.Pos.Raw.prev text ⟨n⟩).byteIdx < Source.Model.bound := by
  by_cases zero : (⟨n⟩ : String.Pos.Raw) = 0
  · rw [zero, String.Pos.Raw.prev_zero]
    exact Nat.lt_of_le_of_lt (Nat.zero_le n) small
  · exact Nat.lt_trans (String.Pos.Raw.prev_lt_of_pos text _ zero) small

end StringPosition

/-! The contract rows of `lean_string_utf8_next` and `lean_string_utf8_prev`: the entries
`stringUtf8NextEntry` and `stringUtf8PrevEntry`, met by `stringReadModel (stringPositionRead op)`
(`stringRead_model`), for `String.Pos.Raw.next` with `String.Internal.next` (one C function) and
`String.Pos.Raw.prev`. -/
attribute [contract_row "lean_string_utf8_next" stringRead_model String.Pos.Raw.next
  String.Internal.next] stringUtf8NextEntry

attribute [contract_row "lean_string_utf8_prev" stringRead_model String.Pos.Raw.prev]
  stringUtf8PrevEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
