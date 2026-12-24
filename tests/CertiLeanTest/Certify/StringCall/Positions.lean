/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

/-! # Reading UTF-8 at a byte position -/

namespace CertiLeanTest.Certify.StringCall

/-- The byte at a position before the end of a string: one call of `String.getUTF8Byte`. -/
def byteAt (s : String) (p : String.Pos.Raw) (h : p < s.rawEndPos) : UInt8 := s.getUTF8Byte p h

/-- The byte after a position of a string: `Nat.add` and one call of `String.getUTF8Byte`. -/
def byteAfter (s : String) (p : String.Pos.Raw)
    (h : (⟨p.byteIdx + 1⟩ : String.Pos.Raw) < s.rawEndPos) : UInt8 :=
  s.getUTF8Byte ⟨p.byteIdx + 1⟩ h

/-- The character decoded at a byte position of a string: one call of `String.decodeChar`. -/
def decodedAt (s : String) (n : Nat) (h : (s.toByteArray.utf8DecodeChar? n).isSome) : Char :=
  s.decodeChar n h

/-- The character at a position of a string that is not its end: `String.Pos.get`, whose body
is one call of `String.decodeChar`. -/
def posChar (s : String) (p : s.Pos) (h : p ≠ s.endPos) : Char := p.get h

/-- The position after the character at a position of a string that is not its end: one call of
`String.Pos.next`. -/
def posNext (s : String) (p : s.Pos) (h : p ≠ s.endPos) : s.Pos := p.next h

/-- Whether a byte position is at or past the end of a string: one call of
`String.Pos.Raw.atEnd`. -/
def atEndOf (s : String) (p : String.Pos.Raw) : Bool := p.atEnd s

/-- The number of characters of a string: one call of `String.length`. -/
def textLength (s : String) : Nat := s.length

/-- The position after the character at a byte position of a string before its end: one call of
`String.Pos.Raw.next'`. -/
def nextFast (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : String.Pos.Raw :=
  String.Pos.Raw.next' s p h

/-- The character at a byte position of a string before its end: one call of
`String.Pos.Raw.get'`. -/
def charFast (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : Char :=
  String.Pos.Raw.get' s p h

/-- The character at the position of an iterator that has a next character:
`String.Legacy.Iterator.curr'`, whose body projects the string and the position and calls
`String.Pos.Raw.get'`. -/
def iterChar (it : String.Legacy.Iterator) (h : it.hasNext) : Char := it.curr' h

/-- The character at a position of a slice that is not its end: `String.Slice.Pos.get`, whose
body adds the start of the slice to the position (`Nat.add`) and calls `String.decodeChar`. -/
def sliceChar (s : String.Slice) (p : s.Pos) (h : p ≠ s.endPos) : Char := p.get h

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.byteAfter.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``byteAfter

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.posNext.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``posNext

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.atEndOf.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``atEndOf

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.textLength.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``textLength

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.nextFast.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``nextFast

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.charFast.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``charFast

/--
info: array: the array module route at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.iterChar.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.HeaderArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``iterChar

/--
info: contract: the contract module route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.sliceChar.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sliceChar

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.byteAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? byteAt

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.decodedAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? decodedAt

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.posChar.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? posChar

end CertiLeanTest.Certify.StringCall
