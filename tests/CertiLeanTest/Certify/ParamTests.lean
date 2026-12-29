/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Tests with an object and a scalar parameter -/

namespace CertiLeanTest.Certify.ParamTests

inductive Entry where
  | empty
  | item (key : Nat) (privateKey : Bool)

def canRead (x : Entry) (privileged : Bool) : Bool :=
  match x with
  | .empty => false
  | .item _ privateKey => !privateKey || privileged

def size (x : Entry) (fallback : UInt32) : UInt32 :=
  match x with
  | .empty => fallback
  | .item .. => 1

def active (enabled : Bool) (x : Entry) : Bool :=
  if enabled then
    match x with
    | .empty => false
    | .item .. => true
  else false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean canRead

example := canRead.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean size

example := size.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean active

example := active.certified.total

open Lean Compiler.LCNF
open CertiLean.EndToEnd ProjectTest
open CertiLean.Runtime (Scalar)

/-- An object projection to the same local clears the earlier scalar. -/
example (x : FVarId) (old : Scalar) :
    ¬ leaf (update (update (fun _ => none) x (some old)) x none) old (.return x) := by
  simp [leaf, update]

/-- A byte overwrite can only be returned at the new value. -/
example (x : FVarId) (old : Scalar) (b : UInt8) (bad : old ≠ .uint8 b) :
    ¬ answer (update (fun _ => none) x (some old)) old b x (.return x) := by
  simp [answer, update, Ne.symm bad]

/-- A checked argument layout must also satisfy distinct formal names. -/
example {i ctx fields x y first} (alias : x = y) :
    ¬ Parameter.Frame i ctx fields x y first := by
  intro frame
  have different := frame.different
  rw [alias] at different
  simp at different

end CertiLeanTest.Certify.ParamTests
