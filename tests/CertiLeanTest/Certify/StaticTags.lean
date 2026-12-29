/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Static results selected by immediate or heap tags -/

namespace CertiLeanTest.Certify.StaticTags

inductive Shape where
  | absent
  | atom (n : Nat)
  | pair (a b : Nat)
  | nested (s : Shape)

def shapeName : Shape → String
  | .absent => "empty"
  | .atom _ => "one"
  | .pair .. => "many"
  | .nested _ => "other"

inductive Leaf where
  | empty
  | item (a : Nat)

def leafRange : Leaf → Nat × Nat
  | .empty => (2, 3)
  | .item _ => (4, 5)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shapeName

example := shapeName.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leafRange

example := leafRange.certified.total

open CertiLean.EmitC StaticTag
open CertiLean.CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.EndToEnd Closing CertiLean.Source.Claim

/-- The pointer to a complete image of `Shape.pair 5 8` is a valid
argument above the program globals. -/
example (initial : Memory.State) :
    let image : HeapImage := [⟨2, [.tagged 5, .tagged 8], [], []⟩]
    (StaticTag.inputs shapeName.certified.input initial 2 ⟨.anonymous, 2, 2, 0, 0⟩ rfl rfl).Rep ()
      ⟨[(ImageValue.ref 0).target (image.target initial).2], (image.target initial).1, .stop⟩ := by
  intro image
  have well : image.WellFormed := by
    refine ⟨⟨by decide, by decide, ?_, by decide⟩, trivial⟩
    intro v mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> unfold ImageValue.WellFormed <;> decide
  exact StaticTag.inputs_of_image _ _ _ _ _ _ well (v := .ref 0) (Nat.zero_lt_succ 0) rfl

/-- The source constructor cannot be matched by a different immediate. -/
example (m : Memory.State) : ¬ Observes m 2 (.long (taggedWord 1)) := by
  intro observed
  cases observed

/-- Dangling pointers never furnish an observed tag. -/
example (m : Memory.State) (a : Block) (bad : ¬ m.validBlock a) (b : UInt8) :
    ¬ Observes m b (.pointer a Offset.zero) := by
  intro observed
  cases observed with
  | heap live _ => exact bad live

/-- A heap tag that would wrap on truncation is rejected. -/
example : TagImage.valid (.last ⟨.anonymous, 256, 1, 0, 0⟩) = false := rfl

/-- The emitted assignment must load the very global selected in the proof. -/
example (i : Input) (l : Layout) (b : UInt8) (name actual : String)
    (wrong : LP64ClightContext.sourceIdentifier actual ≠ LP64ClightContext.sourceIdentifier name)
    (selected : l.test.selected b = some (GroundSwitch.arm l.dst actual)) :
    ¬ Checked i l b name := by
  intro ok
  exact wrong (by simpa [GroundSwitch.arm] using selected.symm.trans ok.selected)

/-- A local cannot shadow the alleged global. -/
example (i : Input) (l : Layout) (b : UInt8) (name : String)
    (shadow : LP64ClightContext.sourceIdentifier name ∈
      (i.function.parameters ++ i.function.variables).map Prod.fst) :
    ¬ Checked i l b name := fun ok => ok.free shadow

end CertiLeanTest.Certify.StaticTags
