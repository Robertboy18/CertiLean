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

/-- The same static object is used in several leaves. Some paths
ignore the second argument while others inspect both bytes. -/
def status (state : State) (fresh : Bool) : String :=
  match state, fresh with
  | .queued, true => "new"
  | .running, false => "resumed"
  | _, _ => "unchanged"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean status

example := status.certified.total

open CertiLean.EmitC.GroundSwitch
open CertiLean.CompCert.V318

/-- A default label must never override an explicitly matched label. -/
example (alternative selected : Clight.Statement) :
    Test.selected 2 (.switch (.cons none alternative (.cons (some 2) selected .nil))) =
      some selected := rfl

/-- An assignment to a different local cannot certify a selected leaf. -/
example (i : CertiLean.EndToEnd.Closing.Input) (l : Layout) (bs : List UInt8) (name : String)
    (dst : Clight.Ident) (wrong : dst ≠ l.dst) (leaf : l.path = .load)
    (ending : l.ending = none)
    (actual : i.function.body = .label l.start (arm dst name)) : ¬ Checked i l bs name := by
  intro ok
  have same := actual.symm.trans ok.body
  exact wrong (by simpa [Layout.body, ending, leaf, Path.body, arm] using same)

/-- A missing argument cannot be used as a switch discriminant. -/
example (model : ClightSemantics.Model) (body : Clight.Statement)
    (x dst : Clight.Ident) (name : String) (b : UInt8) (t : Test) (next : Path) :
    ¬ (Path.branch x b t next).Agrees model body [] dst name := by
  simp [Path.Agrees]

/-- A valid read at a different label cannot justify a jump. -/
example (model : ClightSemantics.Model) (label target dst : Clight.Ident)
    (name : String) (wrong : label ≠ target) :
    ¬ (Path.jump label).Agrees model (.label target (arm dst name)) [] dst name := by
  simp [Path.Agrees, ClightSemantics.findLabel, Ne.symm wrong, arm]

/-- Even repeated labels with the same byte do not allow two formals
to alias. The entire parameter and local list must be distinct. -/
example (i : CertiLean.EndToEnd.Closing.Input) (l : Layout) (bs : List UInt8) (name : String)
    (alias : ¬ ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup) :
    ¬ Checked i l bs name := fun ok => alias ok.unique

/-- Zipping the formal and actual arguments during inspection cannot
silently truncate either list in a certificate. -/
example (i : CertiLean.EndToEnd.Closing.Input) (l : Layout) (bs : List UInt8) (name : String)
    (bad : bs.length ≠ i.function.parameters.length) : ¬ Checked i l bs name := by
  intro ok
  exact bad (by simp [ok.params, ok.actual, parameters])

end CertiLeanTest.Certify.GroundSwitch
