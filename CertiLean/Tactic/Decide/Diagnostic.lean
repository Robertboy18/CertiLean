/- Released under Apache 2.0 license as described in the file LICENSE. -/

import Lean.Meta.WHNF

/-! # Explain a blocked decision when rendering a certification error -/

namespace CertiLean.Tactic.Decide
open Lean Meta

/-- Follow only the value required by the next elimination. An opaque
function mentioned in a discarded branch need not block reduction. -/
def blockedOn? (decision : Expr) : MetaM (Option Name) := withTransparency .all do
  let mut e := decision
  for _ in [:32] do
    let h ← whnf e
    if let .proj _ _ s := h.getAppFn then
      e := s
      continue
    let .const n us := h.getAppFn | return none
    match ← getConstInfo n with
    | .opaqueInfo _ => return some n
    | .recInfo r =>
      let some x := h.getAppArgs[r.getMajorIdx]? | return none
      e := x
    | .defnInfo d =>
      -- Smart unfolding can stop at a matcher. Expose its recursor.
      e := (d.value.instantiateLevelParams d.levelParams us).beta h.getAppArgs
    | _ => return none
  return none

/-- Preserve the exception kind and the original failure. The diagnostic
runs only while printing the error and cannot reject or accept a proof. -/
def withSourceHint (p inst : Expr) (err : Exception) : Exception := Id.run do
  let .error ref msg := err | return err
  if msg.hasTag (fun t => t == `CertiLean.refuted || t == `CertiLean.partialSource) then return err
  let hint := MessageData.ofLazyM (do
    -- This is a cap on pretty printing only, in raw heartbeats.
    let bound (c : Core.Context) := { c with maxHeartbeats :=
      if c.maxHeartbeats == 0 then 200000 else min c.maxHeartbeats 200000 }
    tryCatchRuntimeEx (withTheReader Core.Context bound do
      let some n ← blockedOn? (mkApp2 (mkConst ``Decidable.decide) p inst) | return .nil
      return m!"\nLean needs a source equation for the opaque function `{privateToUserName n}`.")
      fun _ => pure .nil) #[p, inst]
  return .error ref (msg.composePreservingKind hint)

end CertiLean.Tactic.Decide
