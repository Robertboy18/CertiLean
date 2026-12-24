/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

/-! # Internal string length calls -/

namespace CertiLeanTest.Certify.StringCall

/-- The number of characters of a string: one call of `String.Internal.length`. -/
def internalLength (s : String) : Nat := String.Internal.length s

/-- The character at a byte position of a string: one call of `String.Internal.get`. -/
def internalChar (s : String) (p : String.Pos.Raw) : Char := String.Internal.get s p

/-- The position after the character at a byte position of a string: one call of
`String.Internal.next`. -/
def internalNext (s : String) (p : String.Pos.Raw) : String.Pos.Raw := String.Internal.next s p

/-- Whether a byte position is at or past the end of a string: one call of
`String.Internal.atEnd`. -/
def internalAtEnd (s : String) (p : String.Pos.Raw) : Bool := String.Internal.atEnd s p

/-- The byte at an index below the UTF-8 size of a string: one call of
`String.Internal.getUTF8Byte`. -/
def internalByte (s : String) (n : Nat) (h : n < s.utf8ByteSize) : UInt8 :=
  String.Internal.getUTF8Byte s n h

/-- The bytes of a string between two raw byte indices: one call of `String.Internal.extract`. -/
def internalSub (s : String) (b e : String.Pos.Raw) : String := String.Internal.extract s b e

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.internalLength.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``internalLength

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.internalChar.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``internalChar

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.internalNext.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``internalNext

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.internalAtEnd.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``internalAtEnd

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.internalByte.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``internalByte

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.internalSub.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? internalSub

end CertiLeanTest.Certify.StringCall
