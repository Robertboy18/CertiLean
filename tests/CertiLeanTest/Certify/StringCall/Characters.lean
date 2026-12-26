/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

/-! # Characters of a string: their number, fast reads, and reads of iterators and slices -/

namespace CertiLeanTest.Certify.StringCall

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

end CertiLeanTest.Certify.StringCall
