/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify

/-!
# Nested structure updates with steps in the nested reset block

Each function below updates the inner structure of its parameter. Lean 4.35 compiles it to a reset
block of `o` whose body reads fields of `o.inner` and declares the reset block of `o.inner`. Where
it also sets the outer natural `k` to a literal, the reuse join point of the inner block binds the
literal (`let _x := 3`, a `Nat` literal at an object type) and then holds the reuse switch of the
outer block. Where it sets an inner natural to a literal or to another field, the body of the inner
reset join point binds the literal (`let _x := 0`) or increments the field (`inc m`) before the
inner reuse join point.

* `Outer.swapK` and `Outer.setXK` (object fields only) take the covered joins route: the body of
  the inner reuse join point is `ResetHeldReady` steps, here the step `natural`, before the outer
  reuse switch (`CoveredJoinsReadyWith.resetReuseNestedHeld`).
* `Outer.setN`, `Outer.setNK` and `Outer.copyMK` take the same route: the body of the inner reset
  join point runs `ResetHeldReady` steps with no call before the inner reuse join point (here the
  step `natural` for `n := 0` and `n := 5`, and `inc` for `n := o.inner.m`), checked by
  `resetHeldStepsWith true` in `holderInnerBlock?`, and `setNK` and `copyMK` also run the step
  `natural` before the outer reuse switch.
* `FOuter.setK` (with `Bool` fields) takes the scalar joins route, whose inner reuse body runs the
  same steps (`resetHeldStepsWith true` in `checkResetHolderWith`).
* `FOuter.setKC`, which also clears the outer flag, passes `checkCoveredJoins` (its held steps
  include the constructor `let`s, `ResetHeldReady.constructor`) and the scalar check at no larger
  budget; it stores scalar fields (`touchesScalars`), so the route states the scalar joins claim.

All seven are pinned here as certified, at the claims `CoveredJoinsEntryRefines` and
`CoveredScalarJoinsEntryRefines`. The verdicts are examples; the soundness theorem of each route
holds for every program.
-/

namespace CertiLeanTest.Heap.ResetNestedHeld

/-- Two naturals. -/
structure Inner where
  /-- The first. -/
  n : Nat
  /-- The second. -/
  m : Nat

/-- An inner structure and a natural. -/
structure Outer where
  /-- The inner structure. -/
  inner : Inner
  /-- The natural. -/
  k : Nat

/-- `o` with the naturals of its inner structure swapped and `3` as its natural. -/
def Outer.swapK (o : Outer) : Outer :=
  { o with inner := { n := o.inner.m, m := o.inner.n }, k := 3 }

/-- `o` with `x` as the first natural of its inner structure and `3` as its natural. -/
def Outer.setXK (o : Outer) (x : Nat) : Outer := { o with inner := { o.inner with n := x }, k := 3 }

/-- `o` with `0` as the first natural of its inner structure. -/
def Outer.setN (o : Outer) : Outer := { o with inner := { o.inner with n := 0 } }

/-- `o` with `5` as the first natural of its inner structure and `3` as its natural. -/
def Outer.setNK (o : Outer) : Outer := { o with inner := { o.inner with n := 5 }, k := 3 }

/-- `o` with the second natural of its inner structure as its first and `3` as its natural. -/
def Outer.copyMK (o : Outer) : Outer :=
  { o with inner := { o.inner with n := o.inner.m }, k := 3 }

/-- A natural and a flag. -/
structure FInner where
  /-- The natural. -/
  n : Nat
  /-- The flag. -/
  b : Bool

/-- A flagged inner structure, a natural and a flag. -/
structure FOuter where
  /-- The inner structure. -/
  inner : FInner
  /-- The natural. -/
  k : Nat
  /-- The flag. -/
  c : Bool

/-- `o` with the inner flag set and `7` as its natural. -/
def FOuter.setK (o : FOuter) : FOuter := { o with inner := { o.inner with b := true }, k := 7 }

/-- `o` with the inner flag set, `7` as its natural and its flag cleared. -/
def FOuter.setKC (o : FOuter) : FOuter :=
  { o with inner := { o.inner with b := true }, k := 7, c := false }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.swapK

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.setXK

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.setN

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.setNK

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.copyMK

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean FOuter.setK

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean FOuter.setKC

run_meta do
  let states (refines claim : Lean.Name) : Lean.MetaM Bool := do
    return ((← Lean.getConstInfo refines).type.find? (·.isConstOf claim)).isSome
  for refines in [``Outer.swapK.certified.refines, ``Outer.setXK.certified.refines,
      ``Outer.setN.certified.refines, ``Outer.setNK.certified.refines,
      ``Outer.copyMK.certified.refines] do
    unless ← states refines ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines do
      throwError "{refines} is not stated in CoveredJoinsEntryRefines"
  for refines in [``FOuter.setK.certified.refines, ``FOuter.setKC.certified.refines] do
    unless ← states refines
        ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines do
      throwError "{refines} is not stated in CoveredScalarJoinsEntryRefines"

end CertiLeanTest.Heap.ResetNestedHeld
