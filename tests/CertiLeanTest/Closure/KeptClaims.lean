/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.ApplyRelease
import CertiLeanTest.Certify.ClosureParameter
import CertiLeanTest.Certify.ClosureParameter.Cases
import CertiLeanTest.Certify.ClosureSelfTail
import CertiLeanTest.Certify.ForwardArguments
import CertiLeanTest.Certify.PapHead
import CertiLeanTest.Certify.TaggedCall

/-!
# The claims of the routes before the last pass

The module route with closure applications runs after every other decision rejected the body
(`Verdict.Last.applied`), so a body that another route certifies keeps the claim of that route. The
check below states the claim of one body, certified in the imported test modules, for each form of
claim that a body with closure applications has from the other routes, and of a tagged call. The
names are those of commit 60f7d60c67, which has no route with the node `apply`.
-/

namespace CertiLeanTest.Closure.KeptClaims

open Lean

/-- The constant at the head of the conclusion of `f.certified.refines`. -/
def claimOf (f : Name) : CoreM Name := do
  let info ← getConstInfo (f ++ `certified ++ `refines)
  return info.type.getForallBody.getAppFn.constName?.getD .anonymous

/--
info: CertiLean.Tactic.ClosureParameterTests.applyByte: CertiLean.EndToEnd.ModuleEntryClosureCountedReachedRefines
CertiLean.Tactic.ApplyReleaseTests.fstOf: CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines
CertiLean.Tactic.ClosureParameterTests.listApply: CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines
CertiLean.Tactic.PapHeadTests.applyLoop: CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines
CertiLean.Tactic.ClosureSelfTailTests.elemLike: CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines
CertiLean.Tactic.PapHeadTests.optBeq: CertiLean.EndToEnd.ClosureWrapperRefines
CertiLeanTest.Certify.ForwardArguments.allOrd: CertiLean.EndToEnd.ClosureWrapperRefines
CertiLeanTest.Certify.TaggedCall.wrapRest: CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines
-/
#guard_msgs in
run_meta do
  let lines ← [`CertiLean.Tactic.ClosureParameterTests.applyByte,
    `CertiLean.Tactic.ApplyReleaseTests.fstOf, `CertiLean.Tactic.ClosureParameterTests.listApply,
    `CertiLean.Tactic.PapHeadTests.applyLoop, `CertiLean.Tactic.ClosureSelfTailTests.elemLike,
    `CertiLean.Tactic.PapHeadTests.optBeq, `CertiLeanTest.Certify.ForwardArguments.allOrd,
    `CertiLeanTest.Certify.TaggedCall.wrapRest].mapM fun f => return s!"{f}: {← claimOf f}"
  logInfo ("\n".intercalate lines)

end CertiLeanTest.Closure.KeptClaims
