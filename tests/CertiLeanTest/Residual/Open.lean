/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# An open residual of the validator route

`fstOf` returns the first component of a borrowed pair of `UInt32`s: its impure LCNF body
projects the field (`oproj`), unboxes it and returns it. The validator route takes the body
(`Closing.ProjectedLineReady`), and the body validator leaves a hole at the projection: under
`BodyProfile.dispatcher` the case of a field projection (`CalleeBodyReadyWith.projection`) needs the
projection helpers of the generated main program, which the runtime of the closed theorems does
not have. Without a tactic, `certilean fstOf` fails in the phase `G (residual)` with the
statement of `fstOf.certified.residual` and adds nothing. With a tactic that does not close the
residual, the goal `fstOf.certified.residual` stays open: it is reported as an unsolved goal, and the
command adds nothing.
-/

namespace CertiLean.Tactic.ResidualTests

/-- The first component of a borrowed pair of `UInt32`s. -/
def fstOf (p : @& UInt32 × UInt32) : UInt32 := p.1

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.ResidualTests.fstOf (witness hole): let fst.2 := proj[0] p.1; the residual
CertiLean.Tactic.ResidualTests.fstOf.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code
Lean.Compiler.LCNF.Purity.impure), hole ∈ fstOf.certified.holes →
CompCert.V318.Concrete.Runtime.CalleeBodyReady fstOf.certified.input.programCertificate
fstOf.certified.program (EndToEnd.dispatcher fstOf.certified.program) EndToEnd.dispatcherIds
[fstOf.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
[fstOf.certified.declaration])) fstOf.certified.input.functions (fstOf.certified.ready.callee
fstOf.certified.program (EndToEnd.dispatcher fstOf.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean fstOf

/--
error: unsolved goals
⊢ fstOf.certified.residual
---
error: certilean: G (residual): callee: the tactic leaves
CertiLean.Tactic.ResidualTests.fstOf.certified.residual open
-/
#guard_msgs (drop warning, all) in
certilean fstOf by skip

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    for suffix in [`record, `holes, `residual, `body_ready, `refines] do
      if env.contains (`CertiLean.Tactic.ResidualTests.fstOf.certified ++ suffix) then
        throwError "fstOf.certified.{suffix} was added"
  trivial

end CertiLean.Tactic.ResidualTests
