/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify

/-!
# A reset block inside a reset block

`setA` updates a field of a field: `{ o with i := { o.i with a := x } }`. Lean's compiler gives it
two reset blocks, one inside the other. The outer one resets `o`. Its body projects the field `b` of
`i` and then resets `i` (the inner block). The reuse join point of the inner block builds the new
`Inner` and holds the reuse switch of the outer block, which builds the new `Outer` from it. The
`Std.Time.PlainDateTime.with*` functions have the same shape.

The covered joins route takes this body. The body of the outer reset block reads the field `b` of
`i` and is then the reset block of `i`, one of its masked locals (`resetReuseNestedHeld` of
`CoveredJoinsReadyWith`, with no held step). The field claim on `i` gives the layout of `Inner`.
`setA` is pinned here as certified, by the claim `CoveredJoinsEntryRefines` at its field layouts.
The verdict is an example; the soundness theorem of the covered joins route holds for every
program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.ResetNested

/-- Two lists. -/
structure Inner where
  a : List Nat
  b : List Nat

/-- An `Inner` and a list. -/
structure Outer where
  i : Inner
  c : List Nat

/-- `o` with the field `a` of its field `i` set to `x`. -/
def setA (o : Outer) (x : List Nat) : Outer := { o with i := { o.i with a := x } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setA

run_meta do
  let states (claim : Lean.Name) : Lean.MetaM Bool := do
    return ((← Lean.getConstInfo ``setA.certified.refines).type.find? (·.isConstOf claim)).isSome
  unless ← states ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines do
    throwError "setA.certified.refines is not stated in CoveredJoinsEntryRefines"
  unless ← states ``setA.certified.fieldLayouts do
    throwError "setA.certified.refines is not stated at setA.certified.fieldLayouts"

end CertiLeanTest.Heap.ResetNested
