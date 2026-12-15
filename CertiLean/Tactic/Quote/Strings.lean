/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Quote.Identifier

/-!
# Quoting string literals by their UTF-8 bytes

The kernel unfolds a string literal of the characters `cs` to `String.ofList cs`, whose bytes
`List.utf8Encode cs` it builds with `List.toByteArray`, one `ByteArray.push` (an append to a list)
per byte: the bytes of a literal of `n` characters cost the kernel time quadratic in `n`.
`ofCharacters cs` is the same string (`ofCharacters_eq`) with the bytes
`(cs.flatMap String.utf8EncodeChar).toArray`, which the kernel builds in one pass.

`quoteStrings` writes each string literal of a quoted value as `ofCharacters` of its characters,
except the names under `LP64ClightContext.sourceIdentifier`, which `unquoteSourceIdentifiers`
reads as literals. The value denoted is the same, so the equation that the kernel checks proves
the same thing.
-/

namespace CertiLean.Tactic.Quote

open Lean

/-- The string whose UTF-8 bytes are the bytes `String.utf8EncodeChar` gives the characters of
`characters`, in order: `String.ofList characters` (`ofCharacters_eq`). -/
noncomputable def ofCharacters (characters : List Char) : String :=
  String.ofByteArray ⟨(characters.flatMap String.utf8EncodeChar).toArray⟩
    (.intro characters (by rw [List.utf8Encode]; exact ByteArray.ext List.data_toByteArray.symm))

theorem ofCharacters_eq (characters : List Char) :
    ofCharacters characters = String.ofList characters := by
  apply String.toByteArray_inj.mp
  show (⟨(characters.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray) =
    (String.ofList characters).toByteArray
  rw [List.toByteArray_asString, List.utf8Encode]
  exact ByteArray.ext List.data_toByteArray.symm

/-- `literal` with each string literal `"s"` written `ofCharacters cs` for the characters `cs` of
`s` (`characterList`), except the arguments of `LP64ClightContext.sourceIdentifier`. -/
def quoteStrings (literal : Expr) : Expr :=
  literal.replace fun term => match term with
    | .app (.const ``EmitC.LP64ClightContext.sourceIdentifier _) (.lit (.strVal _)) => some term
    | .lit (.strVal name) => some (mkApp (mkConst ``ofCharacters) (characterList name))
    | _ => none

end CertiLean.Tactic.Quote
