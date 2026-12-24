/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

/-! # Comparing ranges of string bytes -/

namespace CertiLeanTest.Certify.StringCall

open String.Slice.Pattern.Internal (memcmpStr memcmpStrLt memcmpStrCompare)

/-- Whether the `n` bytes of two strings from two byte positions are equal: one call of
`memcmpStr`. -/
def sameBytes (s t : String) (i j : String.Pos.Raw) (n : Nat)
    (h₁ : i.increaseBy n ≤ s.rawEndPos) (h₂ : j.increaseBy n ≤ t.rawEndPos) : Bool :=
  memcmpStr s t i j n h₁ h₂

/-- Whether the `n` bytes of a string from a byte position come before those of another: one call
of `memcmpStrLt`. -/
def bytesBefore (s t : String) (i j : String.Pos.Raw) (n : Nat)
    (h₁ : i.increaseBy n ≤ s.rawEndPos) (h₂ : j.increaseBy n ≤ t.rawEndPos) : Bool :=
  memcmpStrLt s t i j n h₁ h₂

/-- The order of the `n` bytes of two strings from two byte positions: one call of
`memcmpStrCompare`. -/
def bytesOrder (s t : String) (i j : String.Pos.Raw) (n : Nat)
    (h₁ : i.increaseBy n ≤ s.rawEndPos) (h₂ : j.increaseBy n ≤ t.rawEndPos) : Ordering :=
  memcmpStrCompare s t i j n h₁ h₂

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.sameBytes.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sameBytes

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.bytesBefore.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``bytesBefore

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.bytesOrder.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? bytesOrder

end CertiLeanTest.Certify.StringCall
