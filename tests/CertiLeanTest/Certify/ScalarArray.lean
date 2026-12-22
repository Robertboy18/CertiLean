/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Scalar array contracts

The compiled accessors must drop exactly the proof and preserve the index convention.
-/

namespace CertiLeanTest.Certify.ScalarArray

/-- A word index selects a byte. -/
def byte (a : @& ByteArray) (i : USize) (h : i.toNat < a.size) : UInt8 := a.uget i h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byte

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.ByteArrayCallRefines byte.certified.program
    byte.certified.function byte.certified.declaration byte.certified.code :=
  byte.certified.refines

/-- The size counts elements, each eight bytes long. -/
def count (a : @& FloatArray) : Nat := a.size

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean count

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.FloatCallRefines count.certified.program
    count.certified.function count.certified.declaration count.certified.code :=
  count.certified.refines

/-- A tagged index selects a double. -/
def boxed (a : @& FloatArray) (i : @& Nat) (h : i < a.size) : Float := a.get i h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boxed

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.FloatCallRefines boxed.certified.program
    boxed.certified.function boxed.certified.declaration boxed.certified.code :=
  boxed.certified.refines

/-- A word index selects a double. -/
def word (a : @& FloatArray) (i : USize) (h : i.toNat < a.size) : Float := a.uget i h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean word

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.FloatCallRefines word.certified.program
    word.certified.function word.certified.declaration word.certified.code :=
  word.certified.refines

end CertiLeanTest.Certify.ScalarArray
