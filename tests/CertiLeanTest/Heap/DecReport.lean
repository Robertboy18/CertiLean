/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on a final `dec` of an object that is not a constructor

Each function below takes an owned object of a kind other than a constructor (the `export`
attribute turns off borrow inference, so Lean 4.35 emits `lean_dec(x)` before the return) and
returns a scalar: a closure, a string, an array, a `Nat` (an MPZ object above `2^63`), a thunk
and a reference. The body validator and the counted route take no such nonpersistent `dec`
(the counted final decrement steps ask for a constructor, `not_cascade_of_closureCell` in
`Heap/CountedRelease.lean` of these tests), so certify used to reject them with a hole at the
`dec` (phase G). The covered route (`Tactic.Certify.CoveredRoute`) now certifies each one:
`refines` is `CoveredEntryRefines`, with the premise `ImageUnshared` of the owned arguments, and
no total. These six functions are examples of that route, which takes every module whose bodies
pass `CoveredRoute.candidate`.
-/

namespace CertiLeanTest.Heap.DecReport

/-- Drops an owned closure. -/
@[export certilean_test_drop_closure]
def dropClosure (_f : UInt32 → UInt32) (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropClosure

/-- Drops an owned string. -/
@[export certilean_test_drop_string]
def dropString (_s : String) (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropString

/-- Drops an owned array. -/
@[export certilean_test_drop_array]
def dropArray (_a : Array UInt32) (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropArray

/-- Drops an owned natural number, an MPZ object when it is at least `2^63`. -/
@[export certilean_test_drop_nat]
def dropNat (_n : Nat) (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropNat

/-- Drops an owned thunk. -/
@[export certilean_test_drop_thunk]
def dropThunk (_t : Thunk UInt32) (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropThunk

/-- Drops an owned reference. -/
@[export certilean_test_drop_ref]
def dropRef (_r : IO.Ref UInt32) (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropRef

end CertiLeanTest.Heap.DecReport
