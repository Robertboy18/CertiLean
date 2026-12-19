/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

namespace CertiLean.Tactic.ResidualTests

/-- A borrowed projection uses the inline header with zero increment headroom. -/
def fstOf (p : @& UInt32 × UInt32) : UInt32 := p.1

certilean fstOf

/-- A projected list with a branch and an owned return still leaves a residual.
Check rollback both without a tactic and with one that leaves the goal open. -/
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
certilean getHd

/--
error: unsolved goals
⊢ getHd.certified.residual
---
error: certilean: G (residual): callee: the tactic leaves
CertiLean.Tactic.ResidualTests.getHd.certified.residual open
-/
#guard_msgs (drop warning, all) in
certilean getHd by skip

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    for suffix in [`record, `holes, `residual, `body_ready, `refines] do
      if env.contains (`CertiLean.Tactic.ResidualTests.getHd.certified ++ suffix) then
        throwError "getHd.certified.{suffix} was added"
  trivial

end CertiLean.Tactic.ResidualTests
