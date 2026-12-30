/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.String.Byte

import all CertiLean.Contract.String.Byte

/-!
# The contract of `lean_string_utf8_get`

`String.Pos.Raw.get` is the extern `lean_string_utf8_get` (lean.h:1525), compiled C++ of the
runtime, outside `lean.h`. Its contract is the member of the family `StringRead` of the reads of
a string at a scalar position (`Contract.String.Byte`) whose reading is `stringUtf8GetRead`,
so determinism, the absence of a memory effect and the model implementation are those of the
family (`StringRead.det`, `StringRead.memory_eq`, `StringRead.result_eq`, `stringRead_model`):

* `stringUtf8GetRead`: the code point of `String.Pos.Raw.get text ⟨n⟩` (the character that starts
  at byte `n`, or the default character `'A'` from the end on) as a `uint32_t`, at a position that
  is a valid position of `text` (the first byte of a character, or the end) or lies past the end;
  nothing elsewhere.
* `stringUtf8GetEntry`: the entry `uint32_t lean_string_utf8_get(lean_object *, lean_object *)`
  with the rule `StringRead stringUtf8GetRead`.
* `stringUtf8GetRead_of_position`: the reading at such a position.

## Not covered

A position inside the encoding of a character, where `String.Pos.Raw.get` returns the default
character, and a position that is not a scalar object (a `Nat` of `2 ^ 63` or more) are outside
the contract: the rule admits no call there, so no theorem built on it says what the runtime
returns at such a position.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The reading of `lean_string_utf8_get`: the code point of `String.Pos.Raw.get text ⟨n⟩` as an
`int` at a valid position of `text` or at or past its end, nothing elsewhere. -/
def stringUtf8GetRead (text : String) (n : Nat) : Option Value :=
  if (⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n then
    some (.int (String.Pos.Raw.get text ⟨n⟩).val)
  else none

/-- The registry entry of `lean_string_utf8_get`, the C function of `String.Pos.Raw.get`. -/
def stringUtf8GetEntry : Entry :=
  stringReadEntry "lean_string_utf8_get" ScalarClight.uint32Type stringUtf8GetRead

/-- At a valid position of `text` or at or past its end, the reading of `lean_string_utf8_get` is
the code point of `String.Pos.Raw.get text ⟨n⟩`. -/
theorem stringUtf8GetRead_of_position {text : String} {n : Nat}
    (position : (⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n) :
    stringUtf8GetRead text n = some (.int (String.Pos.Raw.get text ⟨n⟩).val) :=
  ite_eq_left position

/-! The contract row of `lean_string_utf8_get`: the entry `stringUtf8GetEntry`, met by
`stringReadModel stringUtf8GetRead` (`stringRead_model`), for `String.Pos.Raw.get` and
`String.Internal.get` (one C function). -/
attribute [contract_row "lean_string_utf8_get" stringRead_model String.Pos.Raw.get
  String.Internal.get] stringUtf8GetEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
