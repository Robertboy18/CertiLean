/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-! # Checking and reporting a verdict in one pass -/

namespace CertiLeanTest.Certify

open Lean Elab Command CertiLean.Tactic.Certify

private def reportVerdict (certified : Certified) : CommandElabM Unit := do
  let reason := if certified.total?.isSome then
      s!"a total over {(certified.totalScope?.map (·.runtime.text)).getD "?"}"
    else ((certified.totalReason?.getD "").splitOn "\n").headD ""
  logInfo m!"{certified.fragment}: {reason}"

/-- Keep the checked declarations and report their verdict in the same pass. -/
elab "certilean? " id:ident : command => do
  reportVerdict (← certifyCommand (← `(certilean $id)))

/-- Probe a declaration without keeping it, including expected rejections. -/
def verdictOf (f : Name) : CommandElabM Unit := do
  let saved ← getEnv
  let result ← liftTermElabM (certifyDeclaration f).run
  setEnv saved
  match result with
  | .ok certified => reportVerdict certified
  | .error rejection => logInfo m!"{rejection.phase}: {rejection.reason}"

end CertiLeanTest.Certify
