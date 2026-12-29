/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Object switches returning tagged immediates -/

namespace CertiLeanTest.Certify.ImmediateTests

inductive State where
  | idle
  | value (n : Nat) (flag : Bool)
  | missing
  | done (name : String)

def rank : State → Nat
  | .idle => 17
  | .value .. => 5
  | .missing => 3
  | .done .. => 10

def compress (x : @& State) : State :=
  match x with
  | .idle => x
  | .value .. => .missing
  | .missing => x
  | .done .. => .idle

inductive Available (flag : Bool) where
  | value (n : Nat) (ok : flag = true)
  | absent (n : Nat) (bad : flag = false)
  | empty

def get? (x : @& Available true) : Option Nat :=
  match x with
  | .value n _ => some n
  | .empty => none

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean rank

example := @rank.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean compress

example := @compress.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean get?

example := @get?.certified.total

open Lean Compiler.LCNF CertiLean CertiLean.EndToEnd.ImmediateTest

/-- Observing just the constructor tag does not justify returning a pointer. -/
example (x : FVarId) (c : CtorInfo) : same? x (.last c) (.return x) = none := rfl

example (x : FVarId) (b : UInt8) :
    same? x (.byte b) (.return x) = some (.tagged b.toNat) := by
  simp [same?]

example (x y : FVarId) (b : UInt8) (different : x.name ≠ y.name) :
    same? x (.byte b) (.return y) = none := by
  simp [same?, different]

/-- A large Nat requires a different representation. -/
example (l : LetDecl .impure) (n : Nat) (lit : l.value = .lit (.nat n))
    (large : Runtime.smallNatBound RuntimeLimits.lean64 ≤ n) :
    literal? (.let l (.return l.fvarId)) = none := by
  simp [literal?, lit, guard, Nat.not_lt.mpr large]

end CertiLeanTest.Certify.ImmediateTests
