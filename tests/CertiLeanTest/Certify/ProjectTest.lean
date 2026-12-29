/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Boxed enumeration fields in direct and forwarded tests -/

namespace CertiLeanTest.Certify.ProjectTest

inductive Hint where
  | yes
  | no
  | unknown

structure Config (phase : Bool) where
  key : String
  hint : Option Hint

def enabled {phase : Bool} (c : Config phase) : Bool :=
  match c.hint with
  | some .yes => true
  | _ => false

structure Inner where
  bit : Option Bool
  payload : String

structure Outer where
  key : String
  inner : Option Inner

def status (c : Outer) : Bool :=
  match c.inner with
  | some row => row.bit.getD false
  | none => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean enabled

example := @enabled.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean status

example := status.certified.total

open CertiLean.EndToEnd.ProjectTest in
/-- Heap objects with the right tag do not constitute boxed bytes. -/
example (heap : CertiLean.Runtime.Heap) : reads heap (.byte 1) (.heap 1) = false := rfl

end CertiLeanTest.Certify.ProjectTest
