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

The steps that the covered joins route takes before a reuse join point are lets, calls, releases and
increments. They do not include a second reset block, so `setA` is pinned here as a rejection.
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

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point resetjp.5 is not a let, a cases block on a byte or a return
  line: join point resetjp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean setA

end CertiLeanTest.Heap.ResetNested
