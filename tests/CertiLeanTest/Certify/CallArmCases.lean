/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Object `cases` in the arms of a `cases` on the result of a call

The Lean 4.35 compiler emits `belowOrNone` as `let x_4 := USize.decLt x_1 x_2` followed by a
`cases` on the byte `x_4`, whose `false` arm is an object `cases` on the borrowed parameter `o` of
type `Option UInt32`. Such a body, without other definitions of the C file, is a candidate of the
shaped route with field reads (`Tactic.Certify.Shaped.candidate?`): the call is an `externCall`
of the function `lean_usize_dec_lt` of `lean.h`, the `cases` on its destination is a
`scalarCases` node and the object `cases` an `objectTag` node, and the shape context claims the
layouts of both constructors of `Option` for `o`. So `certilean` certifies `belowOrNone`, the
callee `pickAt._redArg` of the wrapper `pickAt` (one literal `let` above the call), and `nested`
(the object `cases` in an arm of a second `cases` on a call result).

The object `cases` of `pairBelow` is on the first field of the pair `p`, a local that an object
projection binds, not a parameter. The shaped route rejects it, and the counted route
(`Tactic.Certify.CountedRoute`) certifies it.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Certify.CallArmCases

open CertiLean.CompCert.V318.Concrete.Runtime

/-- `true` when `x` is below `y`, else whether `o` is `none`. -/
def belowOrNone (x y : USize) (o : Option UInt32) : Bool :=
  if x < y then true else (match o with | some _ => false | none => true)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean belowOrNone

example := (belowOrNone.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- `200` when `w` is the largest `UInt64`, else `1` or `0` as `o` is present or not; `p` is
unused. -/
def pickAt (o p : Option UInt32) (w : UInt64) : UInt16 :=
  if w == 18446744073709551615 then 200 else (match o with | some _ => 1 | none => 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickAt

example := (pickAt.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- `0` when `w` is below `10`, `7` or `200` when `w` is `20` and as `o` is present or not, and
`255` otherwise. -/
def nested (w : UInt64) (o : Option UInt32) : UInt8 :=
  if w < 10 then 0 else if w == 20 then (match o with | some _ => 7 | none => 200) else 255

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nested

example := (nested.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- `true` when `x` is below `y`, else whether the first component of `p` is `none`. -/
def pairBelow (x y : USize) (p : Option UInt32 × Bool) : Bool :=
  if x < y then true else (match p.1 with | some _ => false | none => true)

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.CallArmCases.pairBelow (witness call 0 (cases [hole, leaf])): let fst.5 := proj[0] p.3; the residual CertiLeanTest.Certify.CallArmCases.pairBelow.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pairBelow.certified.holes → CalleeBodyReady pairBelow.certified.input.programCertificate pairBelow.certified.program (CertiLean.EndToEnd.dispatcher pairBelow.certified.program) CertiLean.EndToEnd.dispatcherIds [pairBelow.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [pairBelow.certified.declaration])) (pairBelow.certified.input.linkedFunctions pairBelow.certified.links) (pairBelow.certified.ready.callee pairBelow.certified.program (CertiLean.EndToEnd.dispatcher pairBelow.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pairBelow

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairBelow

example :=
  (pairBelow.certified.refines : CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := []))

end CertiLeanTest.Certify.CallArmCases
