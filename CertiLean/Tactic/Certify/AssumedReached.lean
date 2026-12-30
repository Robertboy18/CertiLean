/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.Names

public import CertiLean.Base.Names
public import CertiLean.Tactic.Certify.Assumed

/-! # Inspecting the assumptions of a reached claim -/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Command

/-- After certification, `certilean_assumed f.certified.refines_reached` or
`certilean_assumed f.certified.typed_reached` states the named reached claim under
`ArgumentsRepresent` as the corresponding `_assumed` theorem and audits it.
The claim still ranges only over reached memories. -/
elab "certilean_assumed " claim:ident : command => do
  let source ← liftCoreM <| resolveConst claim
  let base := source.eraseMacroScopes
  let ns := base.getPrefix
  unless ns == ns.getPrefix ++ `certified &&
      [`refines_reached, `typed_reached].contains (base.replacePrefix ns .anonymous) do
    throwErrorAt claim "expected f.certified.refines_reached or f.certified.typed_reached"
  match ← liftTermElabM (Assumed.add? (source.appendAfter "_assumed") source) with
  | .ok (some _) => pure ()
  | .ok none => throwErrorAt claim "{source} has no supported argument premise"
  | .error reason => throwErrorAt claim "{reason}"

end CertiLean.Tactic.Certify
