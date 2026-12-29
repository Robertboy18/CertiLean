/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Scalar results of object and byte switches

The word in the second payload follows an eight-byte field. The other
constructor has its word at offset zero. The tag alone suffices when
there is no payload. The byte switch has a dependent proof after the
selected field and may return either a boolean or a wider literal.
-/

namespace CertiLeanTest.Certify.ScalarSwitch

inductive Entry where
  | empty
  | first (n : UInt32) (label : String)
  | second (ignored : UInt64) (n : UInt32)

def number : Entry → UInt32
  | .empty => 19
  | .first n _ => n
  | .second _ n => n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean number

example := number.certified.total

open CertiLean.EndToEnd.Field in
/-- The checked arm at tag zero cannot certify a different literal. -/
example :
    (selected? number.certified.declaration.params[0]!.fvarId 0 number.certified.code).bind
      literal? ≠ some (.uint32 18) := by
  intro h
  cases h

inductive Mode where
  | first
  | second
  | third

structure Config where
  prior : String
  mode : Mode
  valid : mode ≠ Mode.third

def applies (config : Config) : Bool :=
  match config.mode with
  | .first => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applies

example := applies.certified.total

def weight (config : Config) : UInt16 :=
  match config.mode with
  | .first => 1024
  | .second => 100
  | _ => 23

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean weight

example := weight.certified.total

end CertiLeanTest.Certify.ScalarSwitch
