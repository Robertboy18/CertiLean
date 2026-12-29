/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Nested constructors and projected fields returned by workers -/

namespace CertiLeanTest.Certify.Construction

/-- Both allocations contribute to the result. The order of the pair's
fields is the opposite of the argument order. -/
def optionalPair {α : Type u} {β : Type v} (a : α) (b : β) : Option (β × α) :=
  some (b, a)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optionalPair
#assert_axioms optionalPair.certified.refines optionalPair.certified.total

/-- The worker receives only an erased state token. Its result stores the
tag of the unit constructor in the success payload. -/
def idle (_ : @& Nat) : EST String Unit Unit :=
  pure ()

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean idle
#assert_axioms idle.certified.refines idle.certified.total

structure Envelope (α : Type) where
  data : α
  flag : Bool

/-- Reach through a mixed ancestor and retain its object field across the
allocation in the worker. The first argument does not reach the worker. -/
def read {α : Type} (_ : @& Nat) (x : @& Envelope α) : EST String Unit α :=
  pure x.data

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean read
#assert_axioms read.certified.refines read.certified.total

end CertiLeanTest.Certify.Construction
