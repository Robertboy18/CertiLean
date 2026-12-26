/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Base.Kernel
import CertiLeanTest.Certify.Forged

/-!
# Tests for the auxiliary lemmas of `kernel_rfl` and `mkAuxLemmaSync`

* The file has a lemma `2 + 2 = 4` that depends on the axiom of the forgery tests. `kernel_rfl`
  proves the same statement without it, and the lemma is in Lean's table again afterwards.
* After `mkAuxLemmaSync` on a statement that the kernel rejects, no constant with this statement
  stays.
-/

namespace CertiLean.Tactic.AuxLemmaTests

open Lean Meta CertiLean.EndToEnd

/-- A number with a proof about it. -/
structure Sum where
  value : Nat
  eq : 2 + 2 = value

/-- Its proof is a lemma `2 + 2 = 4` of this file, by the forbidden axiom. -/
def four : Sum := ⟨4, False.elim ForgedTests.bogus⟩

theorem four_eq : 2 + 2 = 4 := by kernel_rfl

/-- info: 'CertiLean.Tactic.AuxLemmaTests.four_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms four_eq

/-- The auxiliary lemma that Lean finds for the statement of `four_eq`. -/
theorem four_lemma : 2 + 2 = 4 := by
  run_tac do
    let goal ← Elab.Tactic.getMainGoal
    goal.assign (mkConst (← mkAuxLemma [] (← goal.getType) (← mkEqRefl (mkNatLit 4))))

/-- info: 'CertiLean.Tactic.AuxLemmaTests.four_lemma' depends on axioms: [ForgedTests.bogus] -/
#guard_msgs in
#print axioms four_lemma

-- The kernel rejects `Eq.refl 1 : 1 = 2`. Lean keeps a rejected theorem as an axiom, but not here.
run_meta
  let type ← mkEq (mkNatLit 1) (mkNatLit 2)
  let rejected ← try discard <| mkAuxLemmaSync [] type (← mkEqRefl (mkNatLit 1)); pure false
    catch _ => pure true
  unless rejected do throwError "the kernel accepts 1 = 2"
  let left := (← getEnv).constants.map₂.toList.filter (·.2.type == type)
  unless left.isEmpty do throwError "still there: {left.map (·.1)}"

end CertiLean.Tactic.AuxLemmaTests
