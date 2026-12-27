/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import CertiLean.Tactic.Decide
import CertiLeanTest.Tactic.AxiomImport

/-! An imported dependency and a local declaration can have the same name. -/

open Lean CertiLean.Tactic.Axioms CertiLeanTest.Tactic

-- Keep the local declaration out of this module's exports.
run_cmd Lean.Elab.Command.liftCoreM do
  let saved ← getEnv
  let name := `CertiLeanTest.Tactic.AxiomCycles.extra
  try
    Lean.addDecl <| .defnDecl {
      name, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0, hints := .abbrev, safety := .safe }
    let roots := #[``AxiomImport.value, ``AxiomImport.eq]
    unless (← standardOnly #[name]) && !(← standardOnly roots) do
      throwError "local and imported dependencies were confused"
    let found ← offenders (roots.push name) defaultAllowed
    unless found == roots.map (·, #[name]) do throwError "unexpected dependencies {found}"
  finally
    setEnv saved

/--
error: certified_decide: the proposition depends on axioms outside [propext, Classical.choice, Quot.sound]:
  AxiomImport.value: [CertiLeanTest.Tactic.AxiomCycles.extra]
-/
#guard_msgs in
example : AxiomImport.value = AxiomImport.value := by certified_decide
