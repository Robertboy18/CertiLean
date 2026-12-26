/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for a counted body with self calls in and outside tail position

`Pairs.flat` lists the leaves of a tree of pairs before a list, as `Lean.Grind.AC.Expr.toSeq'`
does: `(pair a b).flat s` is `a.flat (b.flat s)`, a self call outside tail position whose result
is the list argument of a self call in tail position. Its tree is borrowed, so the leaf arm
increments the leaf before it stores it in the list, an increment that is not persistent, which
the self tail module route rejects at `counted = false`. The shaped route with self tail calls
(`Tactic.Certify.Shaped.tailCandidate?`) takes it with self calls (`Candidate.selfCalls`): the
search with the declaration's own name as its first call target has a `call` node at the self call
outside tail position and a `hole` at the one in tail position (`SelfTail.tailHoles`), the counted
validator certifies the body at `tails = true` over the call table of the input alone
(`Closing.moduleLinkedFunctions`), and `refines` comes from
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member`. `Pairs.flat` is one
example; that theorem holds for every declaration and witness that the validator accepts.

`Pairs.flatAll` puts a zero before the leaves of each pair, so it has no self call in tail
position and the route with self tail calls does not take it; its list cell takes the cell of the
pair (a reset join point), which the line route rejects. The counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, takes both and certifies it.
-/

namespace CertiLean.Tactic.SelfCallCountedTests

/-- A tree with natural numbers at its leaves. -/
inductive Pairs where
  | leaf (x : Nat)
  | pair (a b : Pairs)

set_option compiler.postponeCompile false in
/-- The leaves of the tree, in order, before the list `s`: a self call outside tail position whose
result is the list argument of a self call in tail position. -/
def Pairs.flat : Pairs → List Nat → List Nat
  | .leaf x, s => x :: s
  | .pair a b, s => a.flat (b.flat s)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Pairs.flat

/-- The route states `CountedShapedCallRefines` for `Pairs.flat`, at the shape context of its
parameters (`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member`). -/
example := (Pairs.flat.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines _ _ _ _ _ _ _ _)

set_option compiler.postponeCompile false in
/-- Outside the routes before the last passes: the leaves of the tree, each after a zero, before the
list `s`, with self calls outside tail position only. -/
def Pairs.flatAll : Pairs → List Nat → List Nat
  | .leaf x, s => x :: s
  | .pair a b, s => 0 :: a.flatAll (b.flatAll s)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: cases on x.1 : obj: the discriminant has the type obj in the emitter context, not UInt8
  line: join point resetjp.7 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes Pairs.flatAll

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Pairs.flatAll

example := (Pairs.flatAll.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

end CertiLean.Tactic.SelfCallCountedTests
