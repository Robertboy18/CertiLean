/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Base.Heartbeats
public import Lean.Compiler.Old
public import Lean.Elab.PreDefinition.WF.Eqns
public import Lean.Meta.Tactic.Delta

/-! # The constant that stops the evaluation of a decision

`stopOf` follows an evaluation of a closed term to the constant whose value it waits for, with the
reason why that constant has no value (`Blocker`). It is a diagnostic: no proof depends on it.
-/

public section

namespace CertiLean.Tactic.Decide
open Lean Meta
open CertiLean.EndToEnd

/-- Why an evaluation does not get the value of a constant. -/
inductive Blocker where
  /-- It is defined by well-founded recursion (`WellFounded.fix`), which does not reduce. -/
  | recursion
  /-- It is a partial definition, for which the kernel has no equation. -/
  | partialDefinition
  /-- It is the word size of the platform, of which Lean knows only that it is 32 or 64. -/
  | wordSize
  /-- It is another opaque constant. -/
  | opaqueConstant
  /-- It takes its value from the axiom `name`, as `Classical.propDecidable` does. -/
  | fromAxiom (name : Name)

/-- The constant with the reason, as in "stopped at `f`, a partial definition". -/
def Blocker.describe (why : Blocker) (constant : Name) : MessageData :=
  let name := m!"`{.ofConstName constant}`"
  match why with
  | .recursion => m!"{name}, which is defined by well-founded recursion"
  | .partialDefinition => m!"{name}, a partial definition"
  | .wordSize => m!"{name}, the word size of the platform (32 or 64)"
  | .opaqueConstant => m!"{name}, an opaque constant"
  | .fromAxiom a => m!"{name}, whose value comes from the axiom `{.ofConstName a}`"

/-- Where the evaluation of a closed term stops. -/
inductive Stop where
  /-- At a term that waits for no constant, such as a value. -/
  | done (term : Expr)
  /-- At a constant without a value. -/
  | blocked (constant : Name) (why : Blocker)
  /-- The search for the constant reached its limit. -/
  | unknown

/-- The function by well-founded recursion that unfolding the head of `e` reaches first, or else
that head. -/
private def recursiveHead (e : Expr) : MetaM Name := do
  let mut e := e
  for _ in [:64] do
    let .const n _ := e.getAppFn | break
    if (Elab.WF.eqnInfoExt.find? (← getEnv) n).isSome then return n
    let some next ← delta? e | break
    e ← whnfCore next
  return e.getAppFn.constName?.getD ``WellFounded.fix

/-- Where the evaluation of the closed term `e` by `whnf` stops. While the result waits for the
value of a subterm, evaluate that subterm: only the value that the next elimination needs counts,
not an opaque constant in a branch that is discarded. No further subterm is evaluated once the
search has made `limit` thousand allocations, those of the kernel included. -/
def stopOf (whnf : Expr → MetaM Expr) (limit : Nat) (e : Expr) : MetaM Stop :=
    withTransparency .all do
  let start ← allHeartbeats
  -- `waits` is the last term whose value was a projection or a recursor of another one.
  let mut waits := e
  let mut e := e
  while (← allHeartbeats) - start ≤ limit * 1000 do
    let h ← whnf e
    if let .proj _ _ s := h.getAppFn then
      waits := e
      e := s
      continue
    let .const n us := h.getAppFn | return .done h
    let args := h.getAppArgs
    match (← getEnv).find? n with
    | some (.recInfo r) =>
      let some x := args[r.getMajorIdx]? | return .done h
      waits := e
      e := x
    | some (.quotInfo { kind, .. }) =>
      let some x := args[match kind with | .lift => 5 | _ => 4]? | return .done h
      unless kind matches .lift | .ind do return .done h
      waits := e
      e := x
    | some (.defnInfo d) =>
      -- `Meta.whnf` can stop at a matcher. Expose its recursor.
      e := (d.value.instantiateLevelParams d.levelParams us).beta args
    | some (.opaqueInfo _) =>
      if n == ``System.Platform.getNumBits then
        return .blocked ``System.Platform.numBits .wordSize
      let isPartial := ((← getEnv).find? (Compiler.mkUnsafeRecName n)).any (·.isPartial)
      return .blocked n (if isPartial then .partialDefinition else .opaqueConstant)
    | some (.axiomInfo _) =>
      if (h.find? (·.isConstOf ``WellFounded.FixGraph)).isSome then
        return .blocked (← recursiveHead waits) .recursion
      let user := if e.getAppFn.isConstOf n then waits else e
      return .blocked (user.getAppFn.constName?.getD n) (.fromAxiom n)
    | _ => return .done h
  return .unknown

/-- `stopOf` with the kernel's evaluation, whose allocations do not count toward the limit of the
elaboration, as those of a check do not. `Kernel.whnf` has no limit of steps, so `e` must be a term
that the kernel has evaluated within one. `limit` bounds the search as in `stopOf`. -/
def kernelStop (limit : Nat) (e : Expr) : MetaM Stop := do
  let env ← getEnv
  let whnf (e : Expr) : MetaM Expr :=
    Prod.fst <$> withOwnHeartbeats (ofExceptKernelException (Kernel.whnf env {} e))
  stopOf whnf limit e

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
      let .blocked n why ← stopOf whnf 200 (mkApp2 (mkConst ``Decidable.decide) p inst)
        | return .nil
      unless why matches .partialDefinition | .wordSize | .opaqueConstant do return .nil
      return m!"\nLean needs a source equation for the opaque function `{.ofConstName n}`.")
      -- No record: this is a hint in the error of the caller, which goes without it.
      fun _ => pure .nil) #[p, inst]
  return .error ref (msg.composePreservingKind hint)

end CertiLean.Tactic.Decide
