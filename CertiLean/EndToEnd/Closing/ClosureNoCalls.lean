/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureTailsHeader
import CertiLean.Simulation.Concrete.Jump.ShapedCallsRun

namespace CertiLean.EndToEnd.Closing
open Lean Lean.Compiler.LCNF CertiLean.Source.Ownership.Invariant

/-- A body without full calls can use any restart budget. Restrict the
source run to the empty call relation first. Closure applications use
a separate primitive and therefore remain available in this run. -/
theorem SelfTailCallsFrom.of_noCalls
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {globals : GlobalInfo} {declaration : Decl .impure} {body : Code .impure}
    {fits : CertiLean.Runtime.Heap → Prop}
    (checked : letsAll (fun d => !(d.value matches .fap ..)) body = true) :
    SelfTailCallsFrom applyClosure globals declaration body fits := by
  intro R _ _ _ _ _ _ _ _ _ execution
  have held : LetsHold (fun d => ∀ f args, d.value = .fap f args → False) body := by
    refine LetsHold.imp ?_ body (letsAll_sound body checked)
    intro d h f args eq
    simp [eq] at h
  have restricted := exec_restrict (S := fun _ => False) execution
    (fun _ _ found => nomatch found) held
  exact Source.exec_mono (rt := Source.withCall (CertiLean.Runtime.model
    ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
    fun name args s t v => R name args s t v ∧ False)
    (c := fun name args s t v => R name args s t v ∧ fits s.heap)
    (fun _ _ _ _ _ h => h.2.elim) restricted

end CertiLean.EndToEnd.Closing
