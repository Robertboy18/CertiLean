/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Reading siblings before and after allocations -/

namespace CertiLeanTest.Certify.Fields

structure Segment (α : Type u) where
  start : α
  stop : α
  label : Nat

/-- One source object supplies several fields. The stop field is used twice. -/
def endpoints {α : Type u} (s : @& Segment α) : (α × α) × α :=
  ((s.stop, s.start), s.stop)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean endpoints
#assert_axioms endpoints.certified.refines endpoints.certified.total

end CertiLeanTest.Certify.Fields
