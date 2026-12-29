/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Constructor equality with projected numeric operands -/

namespace CertiLeanTest.Certify.TagPairs

inductive Limit where
  | finite (count : Nat)
  | any
  deriving BEq, DecidableEq

inductive Token where
  | absent
  | fixed
  | present (value : Nat)
  deriving BEq

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqLimit.beq

example := @instBEqLimit.beq.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqLimit.decEq

example := @instDecidableEqLimit.decEq.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqToken.beq

example := @instBEqToken.beq.certified.total

open CertiLean CertiLean.EmitC CertiLean.CompCert.V318 Concrete Concrete.Runtime

/-- A projected value must be in an allocated object at the specified slot. -/
example (m : Memory.State) (tag : UInt8) (f : NumberSlots.Field) (bits : UInt64) :
    ¬TagPair.Holds tag (some f) m (.long bits) := by
  intro h
  obtain ⟨_, bad, _⟩ := h.2 f rfl
  contradiction

/-- A mismatching header cannot be excused by a correct field. -/
example {m : Memory.State} {v : Value} {tag : UInt8} {f : NumberSlots.Field}
    (wrong : ¬StaticTag.Observes m tag v) : ¬TagPair.Holds tag (some f) m v :=
  fun h => wrong h.1

/-- A single value can occupy both formal positions, including a parent
whose selected field points to an MPZ block. -/
example (p : CheckedProgram) (rt : Interface) (m : Memory.State)
    (tag : UInt8) (f : NumberSlots.Field) (v : Value) (h : TagPair.Holds tag (some f) m v) :
    (TagPair.inputs p rt tag tag (some f) (some f)).Rep () ⟨[v, v], m, .stop⟩ :=
  ⟨v, v, rfl, h, h⟩


private noncomputable def literal? (a b : UInt8) : Option UInt32 := do
  let arm ← TagPair.inspect instBEqLimit.beq.certified.function a b
  let .sequence (.sequence .skip (.assign _ (.constInt n _))) _ := arm.leaf | none
  return n

/-- Only the equal constants return one. Matching payloads still need the getters. -/
example : literal? 1 1 = some 1 := rfl
example : literal? 0 1 = some 0 := rfl
example : literal? 1 0 = some 0 := rfl
example : literal? 0 0 = none := rfl

end CertiLeanTest.Certify.TagPairs
