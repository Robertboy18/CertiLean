/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# An open residual is rejected and leaves nothing behind

`certilean f` states the residual of a body with holes and rejects `f` when the residual stays open,
without a tactic and with one that leaves the goal open. Both rejections must restore the
environment. The test needs a function that every route rejects after its residual is stated: the
text says "the residual … is open". `gcdOf` is one, because `Nat.gcd` is a C function of the runtime
library without a contract. If a route certifies `gcdOf`, take another such function.

`getHd` has the same open residual at the validator route. The counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, certifies it with the claim
`HeaderRouteModuleCallRefines`; `certilean_before_passes` pins the decision before these passes.
-/

namespace CertiLean.Tactic.ResidualTests

/-- A borrowed projection uses the inline header with zero increment headroom. -/
def fstOf (p : @& UInt32 × UInt32) : UInt32 := p.1

certilean fstOf

/-- A projected list with a branch and an owned return leaves a residual at the validator route. -/
def getHd (p : List Nat × Nat) : Nat :=
  match p.1 with
  | [] => 0
  | x :: _ => x

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.ResidualTests.getHd (witness hole): let fst.2 := proj[0] p.1; the residual
CertiLean.Tactic.ResidualTests.getHd.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code
Lean.Compiler.LCNF.Purity.impure), hole ∈ getHd.certified.holes →
CompCert.V318.Concrete.Runtime.CalleeBodyReady getHd.certified.input.programCertificate
getHd.certified.program (EndToEnd.dispatcher getHd.certified.program) EndToEnd.dispatcherIds
[getHd.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
[getHd.certified.declaration])) getHd.certified.input.functions (getHd.certified.ready.callee
getHd.certified.program (EndToEnd.dispatcher getHd.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes getHd

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getHd

example := (getHd.certified.refines : EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _)

/-- A call of `Nat.gcd` on two owned projections. Check rollback both without a tactic and with one
that leaves the goal open. -/
def gcdOf (p : Nat × Nat) : Nat := Nat.gcd p.1 p.2

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.ResidualTests.gcdOf (witness hole): let fst.2 := proj[0] p.1; the search has no
case for this node, and the search with node checks leaves a hole at it or above it; the residual
CertiLean.Tactic.ResidualTests.gcdOf.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code
Lean.Compiler.LCNF.Purity.impure), hole ∈ gcdOf.certified.holes →
CompCert.V318.Concrete.Runtime.CalleeBodyReady gcdOf.certified.input.programCertificate
gcdOf.certified.program (EndToEnd.dispatcher gcdOf.certified.program) EndToEnd.dispatcherIds
[gcdOf.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
[gcdOf.certified.declaration])) gcdOf.certified.input.functions (gcdOf.certified.ready.callee
gcdOf.certified.program (EndToEnd.dispatcher gcdOf.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean gcdOf

/--
error: unsolved goals
⊢ gcdOf.certified.residual
---
error: certilean: G (residual): callee: the tactic leaves
CertiLean.Tactic.ResidualTests.gcdOf.certified.residual open
-/
#guard_msgs (drop warning, all) in
certilean gcdOf by skip

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    for suffix in [`record, `holes, `residual, `body_ready, `refines] do
      if env.contains (`CertiLean.Tactic.ResidualTests.gcdOf.certified ++ suffix) then
        throwError "gcdOf.certified.{suffix} was added"
  trivial

end CertiLean.Tactic.ResidualTests
