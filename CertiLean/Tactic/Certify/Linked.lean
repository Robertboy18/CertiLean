/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Decide

/-! # Certifying a caller with recompiled imports

`certilean f with_imports` records the C file with the imported bodies that Lean can
recompile from stored mono declarations. It makes no claim about separately compiled
objects. Only the certificates survive the command, as in `certified_decide`. -/

namespace CertiLean.Tactic.Certify

open Lean Elab Command

elab "certilean " id:ident " with_imports" : command => do
  let f ← liftCoreM <| resolveConst id
  let saved ← getEnv
  if (saved.getModuleIdxFor? f).isSome || isExtern saved f then
    throwErrorAt id "certilean: with_imports requires a declaration of the current module"
  try
    let (linked, skipped) ← liftCoreM <| Decide.linkCallees (codeName saved f)
      (Decide.certified.linkLimit.get (← getOptions)) (closedTerms := true)
    if linked.isEmpty then
      let why := skipped.toList.map fun (g, reason) => m!"{g}: {reason}"
      throwErrorAt id "certilean: no imported body linked for {f}{indentD (MessageData.joinSep why Format.line)}"
    discard <| certifyCommand (← `(certilean $id))
    liftCoreM <| Decide.unlinkCallees linked
    logInfo m!"certilean: checked the C file with recompiled imports {linked.map (·.callee)}"
  catch err =>
    setEnv saved
    throw err

end CertiLean.Tactic.Certify
