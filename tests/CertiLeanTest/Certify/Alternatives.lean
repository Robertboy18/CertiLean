/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Immediate and allocated results of a switch -/

namespace CertiLeanTest.Certify.Alternatives

inductive Choice (α : Type u) where
  | empty
  | pair (left right : α)

/-- One arm returns a tag. The other projects two fields and allocates twice. -/
def swap? {α : Type u} (x : @& Choice α) : Option (α × α) :=
  match x with
  | .empty => none
  | .pair a b => some (b, a)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swap?
#assert_axioms swap?.certified.refines swap?.certified.total

end CertiLeanTest.Certify.Alternatives
