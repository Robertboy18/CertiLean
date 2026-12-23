/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The decision before the last passes

A declaration that the routes before the last passes (`Verdict.Last`) reject may be certified by one
of these passes. `certilean_before_passes f` pins the rejection of the routes before them, so a test
of a limit of an earlier route keeps its text when a pass certifies the declaration.
-/

namespace CertiLeanTest.Certify

open Lean Elab Command CertiLean.Tactic CertiLean.Tactic.Certify

/-- Decides the declaration `f` of the current module before the last passes (`Verdict.Last.Stage.old`)
and fails with its rejection, in the text that `certilean f` gives for a rejection. Nothing is
added. When that decision certifies `f`, it says so. -/
elab "certilean_before_passes " id:ident : command => do
  let f ← liftCoreM <| resolveConst id
  let saved ← getEnv
  let decided ← liftTermElabM <| ExceptT.run do
    let (_, _, certify) ← prepareDeclaration f
    certify (.old (← IO.mkRef []))
  setEnv saved
  match decided with
  | .ok certified => logInfo m!"certified before the last passes: {certified.fragment}"
  | .error rejection => throwError "certilean: {rejection.phase}: {rejection.reason}"

end CertiLeanTest.Certify
