/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Scalar stores in freshly allocated records -/

namespace CertiLeanTest.Certify.Written

structure Counted where
  count : UInt32
  label : String

/-- Store a nonconstant scalar in the area following an object field. -/
def counted (n : UInt32) (s : String) : Counted := ⟨n, s⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean counted
#assert_axioms counted.certified.refines counted.certified.total

structure Bounds where
  lower : Nat
  code : UInt16
  upper : Nat

/-- Interleave the scalar with two object operands in the source order. -/
def bounds (hi : Nat) (lo : Nat) (k : UInt16) : Bounds := ⟨lo, k, hi⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bounds
#assert_axioms bounds.certified.refines bounds.certified.total

inductive Bit where
  | one (b : Bool)
  | empty

/-- Even a record with no object operands must return the stored byte. -/
def bit (b : Bool) : Bit := .one b

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bit
#assert_axioms bit.certified.refines bit.certified.total

open CertiLean.EndToEnd.Written

/-- The same pointer in the same memory cannot also represent a
different scalar, even when all object fields agree. -/
theorem rejectsOtherUInt32 {m w count} {x y : UInt32} (ne : x ≠ y)
    (read : Bytes count (Slot.u32.bytes x) m w) :
    ¬ Bytes count (Slot.u32.bytes y) m w :=
  fun other => ne (Bytes.unique read other)

#assert_axioms rejectsOtherUInt32 call Checked.exec SourceRead.transport total
end CertiLeanTest.Certify.Written
