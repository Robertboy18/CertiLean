/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Object tests with dependent decision results

The functions decide propositions that depend on the last argument.
The source theorem reads back the decision itself at every source input.
-/

namespace CertiLeanTest.Certify.TagDecision

def emptyList {α : Type u} (xs : List α) : Decidable (xs = []) :=
  match xs with
  | [] => .isTrue rfl
  | _ :: _ => .isFalse (by intro h; cases h)

def present {α : Type u} (x : Option α) : Decidable (x ≠ none) :=
  match x with
  | none => .isFalse (fun h => h rfl)
  | some _ => .isTrue (by intro h; cases h)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean emptyList

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean present

example := @emptyList.certified.total
example := @present.certified.total

end CertiLeanTest.Certify.TagDecision
