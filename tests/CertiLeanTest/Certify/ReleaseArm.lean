/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Releases beside a closure application

A body that branches on a byte, releases its closure parameter (and its other owned parameters) in
one arm and applies the closure in another arm, with an object result and no projection or
unboxing, has non-persistent decrements that the counted route reads only at the inline-closure
header. `Counted.releasesClosure` holds for such a body (`Module.persistentCounts` fails), so it
is evaluated at that header after the other routes of that header. Each definition below is
certified there, on the counted route.

So is a body that first calls a definition whose body is such (`Counted.takesClosureCall` at
`Counted.releasesClosure`): the compiler splits a definition with erased parameters into a wrapper
that calls its `_redArg` body, as `getElemAt` and `iteAt` below, the shapes of
`decidableGetElem?` and `iteInduction`.
-/

namespace CertiLean.Tactic.ReleaseArmTests

/-- One release in the `false` arm, a closure applied to a constant in the other. -/
def applyOne (b : Bool) (g : Nat → Nat) : Nat :=
  if b then g 5 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyOne

/-- The same with a closure applied to two constants. -/
def applyTwo (b : Bool) (g : Nat → Nat → Nat) : Nat :=
  if b then g 5 6 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwo

/-- Two releases in the `false` arm, the closure applied to the other parameter. -/
def applyParam (b : Bool) (g : Nat → Nat) (n : Nat) : Nat :=
  if b then g n else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyParam

/-- The release of the closure in the arm that returns the borrowed parameter. -/
def dropTwo (b : Bool) (g : Nat → Nat) (n : Nat) : Nat :=
  if b then g 5 else n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropTwo

/-- Three releases in one arm, the closure applied to two objects and a proof in the other. -/
def getRet (b : Bool) (g : Nat → Nat → b = true → Nat) (m n : Nat) : Nat :=
  if h : b = true then g m n h else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getRet

/-- `decidableGetElem?` (Init/GetElem.lean) at fixed types: the same with a constructor after
the application. -/
def getOpt (b : Bool) (g : Nat → Nat → b = true → Nat) (m n : Nat) : Option Nat :=
  if h : b = true then some (g m n h) else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getOpt

/-- `getOpt` at `Array Nat` arguments. -/
def getArr (b : Bool) (g : Array Nat → Array Nat → b = true → Nat) (m n : Array Nat) :
    Option Nat :=
  if h : b = true then some (g m n h) else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getArr

/-- `getOpt` without the erased argument. -/
def applyNat (b : Bool) (g : Nat → Nat → Nat) (m n : Nat) : Option Nat :=
  if b then some (g m n) else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyNat

/-- A copy of `decidableGetElem?`: a wrapper of `getElemAt._redArg`, which releases the
collection, the index and the instance in one arm and applies the instance in the other. -/
def getElemAt {coll idx elem : Type} {valid : coll → idx → Prop} [GetElem coll idx elem valid]
    (xs : coll) (i : idx) [Decidable (valid xs i)] : Option elem :=
  if h : valid xs i then some xs[i] else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getElemAt

/-- The shape of `iteInduction`: a wrapper of `iteAt._redArg`, each of whose arms releases one
closure and applies the other. -/
def iteAt {α : Type} {c : Prop} [Decidable c] (hpos : c → α) (hneg : ¬c → α) : α :=
  if h : c then hpos h else hneg h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean iteAt

end CertiLean.Tactic.ReleaseArmTests
