/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # A comparison and a switch selecting static data -/

namespace CertiLeanTest.Certify.GroundSwitch

inductive State where
  | queued
  | running
  | complete

def description : State → String
  | .queued => "waiting"
  | .running => "working"
  | .complete => "finished"

def mark (ok : Bool) : String :=
  if ok then "✓" else "?"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean description

example := description.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mark

example := mark.certified.total

open CertiLean.EmitC.GroundSwitch
open CertiLean.CompCert.V318

/-- A default label must never override an explicitly matched label. -/
example (alternative selected : Clight.Statement) :
    Test.selected 2 (.switch (.cons none alternative (.cons (some 2) selected .nil))) =
      some selected := rfl

/-- An assignment to a different local cannot certify a selected arm. -/
example (i : CertiLean.EndToEnd.Closing.Input) (l : Layout) (b : UInt8) (name : String)
    (dst : Clight.Ident) (wrong : dst ≠ l.dst)
    (actual : l.test.selected b = some (arm dst name)) : ¬ Checked i l b name := by
  intro ok
  have same := Option.some.inj (actual.symm.trans ok.selected)
  exact wrong (by simpa [arm] using same)

end CertiLeanTest.Certify.GroundSwitch
