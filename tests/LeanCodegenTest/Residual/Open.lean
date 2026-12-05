/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# An open residual of the validator route

`fstOf` returns the first component of a borrowed pair of `UInt32`s: its impure LCNF body
projects the field (`oproj`), unboxes it and returns it. The validator route takes the body
(`Closing.ProjectedLineReady`), and the body validator leaves a hole at the projection: under
`BodyProfile.dispatcher` the case of a field projection (`CalleeBodyReady.projection`) needs the
projection helpers of the generated main program, which the runtime of the closed theorems does
not have. Without a tactic, `certify_codegen fstOf` fails in the phase `G (residual)` with the
statement of `fstOf.codegen.residual` and adds nothing. With a tactic that does not close the
residual, the goal `fstOf.codegen.residual` stays open: it is reported as an unsolved goal, and the
command adds nothing.
-/

namespace LeanCodegen.Tactic.ResidualTests

/-- The first component of a borrowed pair of `UInt32`s. -/
def fstOf (p : @& UInt32 × UInt32) : UInt32 := p.1

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegen.Tactic.ResidualTests.fstOf (witness hole): let fst.2 := proj[0] p.1; the residual
LeanCodegen.Tactic.ResidualTests.fstOf.codegen.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code
Lean.Compiler.LCNF.Purity.impure), hole ∈ fstOf.codegen.holes →
CompCert.V318.Concrete.Runtime.CalleeBodyReady fstOf.codegen.input.programCertificate
fstOf.codegen.program (EndToEnd.dispatcher fstOf.codegen.program) EndToEnd.dispatcherIds
[fstOf.codegen.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
[fstOf.codegen.declaration])) fstOf.codegen.input.functions (fstOf.codegen.ready.callee
fstOf.codegen.program (EndToEnd.dispatcher fstOf.codegen.program)) hole
-/
#guard_msgs (drop warning, all) in
certify_codegen fstOf

/--
error: unsolved goals
⊢ fstOf.codegen.residual
---
error: certify_codegen: G (residual): callee: the tactic leaves
LeanCodegen.Tactic.ResidualTests.fstOf.codegen.residual open
-/
#guard_msgs (drop warning, all) in
certify_codegen fstOf by skip

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    for suffix in [`record, `holes, `residual, `body_ready, `refines] do
      if env.contains (`LeanCodegen.Tactic.ResidualTests.fstOf.codegen ++ suffix) then
        throwError "fstOf.codegen.{suffix} was added"
  trivial

end LeanCodegen.Tactic.ResidualTests
