/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The wrapper route over a callee that calls functions of `lean.h`

The Lean 4.35 compiler drops an unused parameter of a definition by argument reduction: it emits
`pick` as the wrapper `let _x := pick._redArg x; return _x`, and its callee `pick._redArg` as an
object `cases` on `x` whose `some` arm compares the unboxed `UInt32` field with `==`, a call of the
function `lean_uint32_dec_eq` of `lean.h`. The wrapper route (`Tactic.Certify.Wrapper`) takes the
functions of `lean.h` with a header row that the body of the callee calls as the call targets of
its shaped route (the links `pick.certified.callee.….links`), so `certilean` certifies `pick`
(`ShapedModuleCallRefines`, compiler IR → C refinement).

The wrapper route does not take `pickNested`: its callee has a second object `cases` in an arm,
which is not a body of the shaped route. Nor does it take `pickList`, whose callee calls
`lean_uint32_dec_eq` and increments the count of a field (`Module.persistentCounts`). The counted
route (`Tactic.Certify.CountedRoute`), one of the last passes, certifies both.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Certify.WrapperHeader

open CertiLean.CompCert.V318.Concrete.Runtime

/-- `1` for the largest `UInt32`, `255` for another one, `1` for none; `flag` is unused. -/
def pick (x : Option UInt32) (flag : Bool) : UInt8 :=
  match x with
  | some y => if y == 4294967295 then 1 else 255
  | none => 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pick

example := (pick.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The function of `lean.h` that the callee calls, linked for its shaped route. -/
example : pick.certified.callee.CertiLeanTest.Certify.WrapperHeader.pick._redArg.links.length = 1 :=
  rfl

/-- `1` when both values are present and equal, `2` or `3` when only the first is present, `4`
otherwise; `flag` is unused. -/
def pickNested (x z : Option UInt32) (flag : Bool) : UInt8 :=
  match x with
  | some y => (match z with | some w => if y == w then 1 else 2 | none => 3)
  | none => 4

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.WrapperHeader.pickNested (witness hole): let _x.15 := CertiLeanTest.Certify.WrapperHeader.pickNested._redArg x.12 z.13; the residual CertiLeanTest.Certify.WrapperHeader.pickNested.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pickNested.certified.holes → CalleeBodyReady pickNested.certified.input.programCertificate pickNested.certified.program (CertiLean.EndToEnd.dispatcher pickNested.certified.program) CertiLean.EndToEnd.dispatcherIds [pickNested.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [pickNested.certified.declaration])) (pickNested.certified.input.linkedFunctions pickNested.certified.links) (pickNested.certified.ready.callee pickNested.certified.program (CertiLean.EndToEnd.dispatcher pickNested.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickNested

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickNested

example := (pickNested.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

/-- The list of the pair when its word is `0`, else the empty list; `flag` is unused. The arm that
returns the list increments its count, so the callee is not a body of the shaped validator. -/
def pickList (x : Option (UInt32 × List Nat)) (flag : Bool) : List Nat :=
  match x with
  | some (y, l) => if y == 0 then l else []
  | none => []

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.WrapperHeader.pickList (witness hole): let _x.12 := CertiLeanTest.Certify.WrapperHeader.pickList._redArg x.10; the residual CertiLeanTest.Certify.WrapperHeader.pickList.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pickList.certified.holes → CalleeBodyReady pickList.certified.input.programCertificate pickList.certified.program (CertiLean.EndToEnd.dispatcher pickList.certified.program) CertiLean.EndToEnd.dispatcherIds [pickList.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [pickList.certified.declaration])) (pickList.certified.input.linkedFunctions pickList.certified.links) (pickList.certified.ready.callee pickList.certified.program (CertiLean.EndToEnd.dispatcher pickList.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickList

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickList

example := (pickList.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

end CertiLeanTest.Certify.WrapperHeader
