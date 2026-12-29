/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Two constructor arguments with unboxed fields -/

namespace CertiLeanTest.Certify.WordPairs

inductive Token where
  | first
  | last
  | value (n : UInt32)
  deriving BEq, DecidableEq

/-- Exercise reversed operand order and a default that skips the second test. -/
def after : Token → Token → Bool
  | .last, .last => false
  | .last, _ => true
  | .value x, .value y => decide (y < x)
  | .value _, .first => true
  | _, _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqToken.beq

example := @instBEqToken.beq.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqToken.decEq

example := @instDecidableEqToken.decEq.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean after

example := @after.certified.total

open CertiLean CertiLean.EndToEnd

private def sample : WordPair.Slot := ⟨⟨2, 0, 0, 2⟩, 0, .uint16 0x1234, [0x34, 0x12]⟩

example : sample.Holds (fun _ => some (sample.object.sourceObject [])) (.heap 0) :=
  .branch (.allocated rfl ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩)
    (.load rfl rfl rfl (by decide) rfl)

/-- A matching tag alone cannot justify a scalar comparison. -/
example (heap : Runtime.Heap) : ¬sample.Holds heap (.tagged 2) := by
  intro h
  cases h with
  | branch _ seen => cases seen

/-- A field may not straddle the end of the scalar area. -/
example : ¬({ sample with offset := 1 } : WordPair.Slot).Ready := by
  intro h
  have impossible : 1 + 2 ≤ 2 := h.bound
  contradiction

/-- The tag and physical width both match. A byte-swapped caller still
does not supply the source value used for the comparison. -/
example :
    let obj := { sample.object with scalarBytes := [0x12, 0x34] }
    ¬sample.Holds (fun _ => some (obj.sourceObject [])) (.heap 0) := by
  intro obj
  intro h
  cases h with
  | branch _ seen =>
    cases seen with
    | load found payload _ _ slice =>
      cases Option.some.inj found
      cases payload
      exact (by decide : ([0x12, 0x34] : List UInt8) ≠ [0x34, 0x12]) slice

/-- When both arguments alias the same object, two reads at the same
offset and width cannot disagree. -/
example {a b : WordPair.Slot} {heap : Runtime.Heap} {k : Nat}
    (left : a.Holds heap (.heap k)) (right : b.Holds heap (.heap k))
    (off : a.offset = b.offset) (len : a.bytes.length = b.bytes.length) :
    a.bytes = b.bytes := by
  cases left with
  | branch _ read =>
    cases read with
    | load get payload _ _ slice =>
      cases right with
      | branch _ next =>
        cases next with
        | load found contents _ _ other =>
          cases Option.some.inj (get.symm.trans found)
          cases payload.symm.trans contents
          rw [off, len] at slice
          exact slice.symm.trans other

end CertiLeanTest.Certify.WordPairs
