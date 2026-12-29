/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # A recursive descent with a newly allocated result

The recursive child comes before the field to be returned. The second
branch is a sibling which the loop may safely leave untouched.
-/

namespace CertiLeanTest.Certify.Spine

inductive Branch (α : Type u) where
  | tip
  | node (left : Branch α) (value : α) (right : Branch α)

/-- Select the last field along the left branch. -/
def first? {α : Type u} : Branch α → Option α
  | .tip => none
  | .node .tip x _ => some x
  | .node l@(.node ..) _ _ => first? l

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean first?
#assert_axioms first?.certified.refines first?.certified.total


/-- A dependent second slot forces the decoder to keep both projections
in the same constructor. The compiled code allocates the pair and then
the optional result before returning. -/
inductive Link (α : Type u) (β : α → Type v) where
  | endOfChain
  | step (a : α) (next : Link α β) (b : β a)

def finalPair? {α : Type u} {β : α → Type v} : Link α β → Option ((a : α) × β a)
  | .endOfChain => none
  | .step a .endOfChain b => some ⟨a, b⟩
  | .step _ next@(.step ..) _ => finalPair? next

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean finalPair?
#assert_axioms finalPair?.certified.refines finalPair?.certified.total

end CertiLeanTest.Certify.Spine
