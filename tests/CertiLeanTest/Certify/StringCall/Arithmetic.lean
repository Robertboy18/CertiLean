/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

/-! # String size and arithmetic calls -/

namespace CertiLeanTest.Certify.StringCall

/-- Whether a string is empty: one call of `String.utf8ByteSize` and one of `Nat.decEq`. -/
def emptyText (s : String) : Bool := decide (s.utf8ByteSize = 0)

/-- Whether an array has fewer elements than a bound: one call of `Array.size` and one of
`Nat.decLt`. -/
def fewer (a : Array Nat) (n : Nat) : Bool := decide (a.size < n)

/-- The bytes of a string after a byte index: one call of `String.utf8ByteSize` and one of
`Nat.sub`. -/
def bytesLeft (s : String) (i : Nat) : Nat := s.utf8ByteSize - i

/-- A byte index past the end of a string: one call of `String.utf8ByteSize` and one of
`Nat.add`. -/
def sizeAfter (p : Nat) (s : String) : Nat := p + s.utf8ByteSize

/-- The UTF-8 size of a string modulo a bound: one call of `String.utf8ByteSize` and one of
`Nat.mod`. -/
def sizeMod (s : String) (n : Nat) : Nat := s.utf8ByteSize % n

/-- The character after a byte index of a string: one call of `Nat.add`, whose result the body
drops after the read, and one of `String.Pos.Raw.get`. -/
def charNext (s : String) (i : Nat) : Char := String.Pos.Raw.get s ⟨i + 1⟩

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.emptyText.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? emptyText

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.fewer.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? fewer

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.bytesLeft.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? bytesLeft

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.sizeAfter.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? sizeAfter

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.charNext.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? charNext

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.sizeMod.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? sizeMod

end CertiLeanTest.Certify.StringCall
