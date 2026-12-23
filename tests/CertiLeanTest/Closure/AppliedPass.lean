/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# The pass for modules that apply closures, alone

`certilean` tries the counted route before the pass `Verdict.Last.applied`
(`Counted.certifyApplied`), and that route takes most of the bodies that the pass takes. So the tests
of the pass use the command here, which asks no other route.
-/

namespace CertiLeanTest.Closure

open Lean Elab Command CertiLean.Tactic.Certify

/-- `certilean_applied f` certifies `f`, a function of this module, by the pass
`Verdict.Last.applied` alone and checks the axioms of `f.certified.refines`. It fails when the pass
rejects `f`. -/
elab "certilean_applied " id:ident : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let verdict : DecisionM Certified := do
      let (_, recording) ← addRecorded (← recordDeclaration f) (f ++ `certified.record)
      let seen : Verdict.Last.Seen ← IO.mkRef [(.applied, Thunk.pure none)]
      certifyRecorded f recording (← constructorCounts f) (← optionParameter f) none
        (← noTotalReason? f) (.passes seen)
    if let .error rejection ← verdict.run then
      throwErrorAt id "{f}: {rejection.phase}: {rejection.reason}"
  elabCommand (← `(#assert_axioms $(mkCIdentFrom id (f ++ `certified.refines))))

end CertiLeanTest.Closure
