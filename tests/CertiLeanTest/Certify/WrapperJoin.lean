/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The wrapper route over a callee of the join route with call, field and unbox `let`s

The Lean 4.35 compiler drops an unused parameter of a definition by argument reduction: it emits
`sample01` as the wrapper `let _x := sample01._redArg x1; return _x`, and its callee
`sample01._redArg` as an object `cases` on the `Option` parameter whose arms jump to a join point
that subtracts with `UInt64.sub`, a call of a function of `lean.h` with a header row. The wrapper
route (`Tactic.Certify.Wrapper`) takes such a callee by the join route with object `cases` on
parameters and call `let`s (`Wrapper.joinCandidate?`), so `certilean` certifies `sample01`
and `sample00`, whose join point takes `USize.land` (`ShapedModuleCallRefines`, compiler IR → C refinement).
Both are copied word for word from the random corpus. The `let` check of the route
(`joinStepCheck`) also takes object fields and unboxes at `UInt8`, `UInt16` and `UInt32`: the
callee of `pickField` reads the field of the `some` arm, unboxes it at `UInt32` and widens it with
`UInt32.toUInt64`, and `pickField` is certified too. The route covers every body of this form;
these are three examples.

`pickWide` unboxes a `UInt64` on the heap. Keep the earlier rejection and check the counted
certificate for the wrapper and its callee.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Certify.WrapperJoin

open CertiLean.CompCert.V318.Concrete.Runtime

/-- Sample 1 of seed 8. -/
def sample01 (x0 : UInt8) (x1 : Option UInt32) : UInt64 :=
  ((match x1 with | some y1 => 200 | none => 1) - (18446744073709551615 * 200))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sample01

example := (sample01.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- Sample 0 of seed 11. -/
def sample00 (x0 : Option UInt32) (x1 : Option UInt32) : USize :=
  ((let y1 : UInt8 := (let y2 : UInt8 := 255; 0); (match x1 with | some y3 => 4294967295 | none => 1)) &&& (1 + (200 + 7)))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sample00

example := (sample00.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The word of the value, widened, minus `7`, or `1 - 7` for none; `flag` is unused. -/
def pickField (x : Option UInt32) (flag : Bool) : UInt64 :=
  (match x with | some y => y.toUInt64 | none => 1) - 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickField

example := (pickField.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The value minus `7`, or `1 - 7` for none; `flag` is unused. -/
def pickWide (x : Option UInt64) (flag : Bool) : UInt64 :=
  (match x with | some y => y | none => 1) - 7

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.WrapperJoin.pickWide (witness hole, without node checks): let _x.11 := CertiLeanTest.Certify.WrapperJoin.pickWide._redArg x.9; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickWide

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickWide

end CertiLeanTest.Certify.WrapperJoin
