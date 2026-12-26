/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.CellText
import CertiLean.Tactic.Axioms

/-!
# Reading a string back from its runtime bytes

`Text.ofBytes?` reads every string and nothing else: the empty string, one with a zero inside and one with bytes above
127 are read; bytes without the final zero and bytes that are no UTF-8 are refused. The measures are those of the string.
-/

namespace CertiLeanTest.Runtime.Text

open CertiLean.Runtime CertiLean.EndToEnd.CellReplay CertiLean.Source.Model

#assert_axioms plainBytes_iff length_plainString Text.of_ofBytes? Text.ofBytes?_stringRuntimeBytes measuredText_sound
  measuredText_eq readText_sound writeText_sound appendText_sound pushText_sound

/-- The string that the reader finds, with its size in bytes and its length in characters. -/
private def found (bytes : List UInt8) : Option (String × Nat × Nat) :=
  (Text.ofBytes? bytes).map fun text => (text.string, text.size, text.length)

example : found [0] = some ("", 0, 0) := by decide +kernel
example : found [104, 105, 0] = some ("hi", 2, 2) := by decide +kernel
-- A zero inside is a character of the string.
example : found [97, 0, 98, 0] = some ("a\x00b", 3, 3) := by decide +kernel
-- Characters of two, three and four bytes.
example : found [206, 187, 226, 134, 146, 240, 159, 153, 130, 0] = some ("λ→🙂", 9, 3) := by decide +kernel

-- The final zero is missing.
example : found [] = none := by decide +kernel
example : found [97] = none := by decide +kernel
example : found [206, 187] = none := by decide +kernel
-- No UTF-8: half a character, a longer encoding than needed, a surrogate, a byte that starts no character.
example : found [206, 0] = none := by decide +kernel
example : found [192, 128, 0] = none := by decide +kernel
example : found [237, 160, 128, 0] = none := by decide +kernel
example : found [97, 255, 0] = none := by decide +kernel

-- An append and a push keep the measures without another walk through the text.
example : let text := ((Text.of "λ").append (Text.of "ab")).push '→'
    (text.string, text.size, text.length) = ("λab→", 7, 4) := by decide +kernel

/-- A heap with the texts of a message at the addresses from 0. -/
private def heap (parts : List String) : State :=
  parts.foldl (fun s part => (s.allocate (.initialString part)).1) .empty

-- An object whose stored length is wrong is no string.
example : (measuredText ((State.empty.allocate { HeapObject.initialString "λ" with
    payload := .string 3 3 2 (stringRuntimeBytes "λ") }).1) 0).isNone = true := by decide +kernel

example : ((appendText (heap ["λ", " → "]) 0 1).bind fun (s, _) => (measuredText s 2).map
    fun (_, text, _) => (text.string, text.size, text.length)) = some ("λ → ", 7, 4) := by decide +kernel

-- The same object for a caller that needs the string alone.
example : ((appendText (heap ["λ", " → "]) 0 1).bind fun (s, _) => (readText s 2).map fun (_, text, _) => text) =
    some "λ → " := by decide +kernel

end CertiLeanTest.Runtime.Text
