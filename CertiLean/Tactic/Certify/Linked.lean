/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Certify
public import CertiLean.Tactic.Decide.Link

/-! # Certifying a caller with recompiled imports

`certilean f with_imports` records the C file with the imported bodies that Lean can
recompile from stored mono declarations. It makes no claim about separately compiled
objects. Only the certificates survive the command, as in `certified_decide`. -/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Command

elab "certilean " id:ident " with_imports" : command => do
  let f ← liftCoreM <| resolveConst id
  let saved ← getEnv
  let root := codeName saved f
  if isExtern saved f || isExtern saved root || (Compiler.getImplementedBy? saved root).isSome then
    throwErrorAt id "certilean: with_imports requires a non-extern compiled declaration"
  try
    let limit := Decide.certified.linkLimit.get (← getOptions)
    if (saved.getModuleIdxFor? root).isSome then
      discard <| certifyCommand (← `(certilean $id)) (some limit)
      return
    let linked ← liftCoreM <| Decide.linkRequired root limit
    discard <| certifyCommand (← `(certilean $id))
    liftCoreM <| Decide.unlinkCallees linked
    logInfo m!"certilean: checked the C file with recompiled imports {linked.map Decide.Linked.callee}"
  catch err =>
    setEnv saved
    throw err

end CertiLean.Tactic.Certify
