/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # A second constructor test reached inside an earlier alternative -/

namespace CertiLeanTest.Certify.TagCases

inductive Mark where
  | none
  | named (s : String)
  | data (n : Nat)

inductive Packet where
  | empty
  | one (key : String) (value : Mark)
  | two (key : String) (value : Mark) (trailer : UInt8)

def marked (p : Packet) : Bool :=
  match p with
  | .one _ (.named _) => true
  | _ => false

def amount (p : Packet) : UInt32 :=
  match p with
  | .empty => 20
  | .one _ .none => 21
  | .two _ (.data _) _ => 22
  | _ => 23

def deep (p : Option (Option Mark)) : Bool :=
  match p with
  | some (some (.named _)) => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean marked

example := marked.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean amount

example := amount.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean deep

example := deep.certified.total

open CertiLean.EndToEnd.TagImage in
/-- A child at an out-of-range slot cannot provide the image witness. -/
example : valid (.child ⟨.anonymous, 0, 1, 0, 0⟩ 1
    (.last ⟨.anonymous, 1, 0, 0, 0⟩)) = false := rfl

end CertiLeanTest.Certify.TagCases
