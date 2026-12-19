/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

namespace CertiLeanTest.Certify.StringCall

/-- The UTF-8 size of a string: one call of `String.utf8ByteSize`. -/
def byteSize (s : String) : Nat := s.utf8ByteSize

/-- The equality of two strings: one call of `String.decEq`. -/
def sameText (a b : String) : Bool := decide (a = b)

/-- The character at a byte position of a string: one call of `String.Pos.Raw.get`. -/
def charAt (s : String) (p : String.Pos.Raw) : Char := String.Pos.Raw.get s p

/-- The bytes of a string between two of its positions: one call of `String.extract`. -/
def slice (s : String) (b e : s.Pos) : String := s.extract b e

/-- The bytes of a string between two raw byte indices: one call of `String.Pos.Raw.extract`. -/
def sub (s : String) (b e : String.Pos.Raw) : String := String.Pos.Raw.extract s b e

/-- The concatenation of two strings: one call of `String.append`. -/
def joined (a b : String) : String := a ++ b

/-- The position after the character at a byte position of a string: one call of
`String.Pos.Raw.next`. -/
def nextPos (s : String) (p : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.next s p

/-- The position before the character at a byte position of a string: one call of
`String.Pos.Raw.prev`. -/
def prevPos (s : String) (p : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.prev s p

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.sameText.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sameText

/--
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.StringCall.joined (witness hole, without node checks): let _x.3 := String.append a.1 b.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``joined

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.charAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``charAt

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.slice.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``slice

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.sub.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sub

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.byteSize.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? byteSize

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.nextPos.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? nextPos

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.prevPos.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? prevPos

end CertiLeanTest.Certify.StringCall
