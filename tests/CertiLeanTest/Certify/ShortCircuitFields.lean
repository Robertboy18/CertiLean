/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Multiple Boolean fields in one caller memory -/

namespace CertiLeanTest.Certify.ShortCircuitFields

structure Options where
  name : String
  count : UInt32
  first : Bool
  second : Bool

structure Pair where
  left : Options
  right : Options

structure Wrapped where
  pair : Pair
  extra : Bool

def either (x : Options) : Bool := x.first || x.second
def both (x : Pair) : Bool := x.left.first && x.right.first
def chain (x : Wrapped) : Bool :=
  x.pair.left.first || x.pair.right.first || x.pair.left.second || x.extra
def mixed (x : Pair) : Bool :=
  x.right.second && (x.left.first || x.right.first)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean either

example := either.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean both

example := both.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean chain

example := chain.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixed

example := mixed.certified.total

end CertiLeanTest.Certify.ShortCircuitFields
