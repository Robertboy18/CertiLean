/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Comparisons of the constructor indices of an enumeration

`Dir.ctorIdx`, the index of the constructor of an enumeration (a `switch` on the byte of the
enumeration whose cases return the scalar objects of `Nat` literals), is certified. So are the
`BEq` and `Ord` instances that `deriving` gives `Dir`: their bodies call `Dir.ctorIdx` on both
arguments, compare the two indices and release them. The call route takes them: the callee
`Dir.ctorIdx` is a node whose result is the tagged word of a `Nat`
(`Tactic.Certify.LeanScalar.taggedNatResult`), its `Computes` theorem runs the case that the
switch selects (`CallsReturn.switch`), and the comparison of two tagged words is a node of the
call route. So is the `DecidableEq` instance: its type `DecidableEq Dir` is unfolded to its binders,
and its result `Decidable (a = b)` is the `Bool` `decide (a = b)`, as Lean's compiler represents it
(`Tactic.Certify.parameterSignatureWith?`, `Tactic.Certify.Calls.declarationLean`).

The `DecidableEq` instance of a structure of scalars, `instDecidableEqPair`, is certified too: its
body returns the result of its call of `instDecidableEqPair.decEq`, whose body reads the scalar
fields of its two object parameters. The wrapper route (`Tactic.Certify.Wrapper`) certifies the
callee on the shaped route with field reads and the instance over its claim
(`Closing.Input.scalarMemberTailCallRefines_of_memberClaims`). So is the instance of a structure
of such
structures, `instDecidableEqQuad`: its callee compares the fields with the comparison of `Pair`,
which the module of the instance reaches too (`Tactic.Certify.Module.members?`). The wrapper route
certifies that comparison as a member with field reads and calls of `lean.h`, its claim from and
to the scalar heap relation (`Closing.Input.scalarMemberCallRefines`), and the callee over the
calls of that member (`Closing.Input.memberCallsOf`). The instance of a structure of two `Quad`s,
`instDecidableEqOct`, is outside this route: the comparison of `Quad` that its callee calls is no
such member, since it calls the comparison of `Pair` in turn. The counted route, one of the last
passes, certifies it.
-/

namespace CertiLean.Tactic.EnumBEqTests

/-- Four directions. -/
inductive Dir where
  | up
  | down
  | left
  | right
  deriving BEq, DecidableEq, Ord

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Dir.ctorIdx

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqDir.beq

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instOrdDir.ord

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqDir

/-- Two bytes. -/
structure Pair where
  first : UInt8
  second : UInt8
  deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqPair
example := (instDecidableEqPair.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- Two pairs. -/
structure Quad where
  low : Pair
  high : Pair
  deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqQuad
example := (instDecidableEqQuad.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- Two quads. -/
structure Oct where
  low : Quad
  high : Quad
  deriving DecidableEq

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.EnumBEqTests.instDecidableEqOct (witness hole, without node checks): let _x.27 := CertiLean.Tactic.EnumBEqTests.instDecidableEqOct.decEq x.25 x.26; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes instDecidableEqOct

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqOct
example := (instDecidableEqOct.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

end CertiLean.Tactic.EnumBEqTests
