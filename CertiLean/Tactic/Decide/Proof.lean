/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.AuxLemma
public meta import CertiLean.Base.Heartbeats
public meta import CertiLean.Tactic.Axioms
public meta import Lean

public import CertiLean.Base.AuxLemma
public import CertiLean.Base.Heartbeats
public import CertiLean.Tactic.Axioms
public import Lean.Elab.Tactic.ElabTerm

/-!
# The goal and the finished proof of `certified_decide`

`closeGoal` closes the goal of `certified_decide`. It accepts a closed decidable proposition
(`goalProposition`) and returns a proof only through `audited`, which reads the axioms of the
proposition before the search and those of the finished term after it. So the check does not depend
on what the route that found the proof has checked. The search for the proof sees neither the
auxiliary lemmas of the file (`withoutFileLemmas`) nor the local context of the goal, and it has
heartbeats of its own (`withOwnLimit`).
-/

public meta section

namespace CertiLean.Tactic.Decide

open Lean Meta Elab Tactic

/-- The proposition of a goal, which must be closed and may have universe parameters, or an
error. -/
def goalProposition (expectedType : Expr) : MetaM Expr := do
  let p ← instantiateMVars expectedType
  if p.hasFVar then
    throwError "certified_decide: the proposition has free variables:{indentExpr p}"
  if p.hasMVar then
    throwError "certified_decide: the proposition has metavariables:{indentExpr p}"
  return p

/-- `e` itself, when it is closed and no constant in it depends on an axiom outside `allowed`;
otherwise an error, about `e` as `what`, that names each such constant with its other axioms. The
kernel does not run again. -/
def audited (what : String) (e : Expr) (allowed : List Name := Axioms.defaultAllowed) :
    MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then throwError "certified_decide: the {what} is not closed"
  let roots := e.getUsedConstants
  if allowed == Axioms.defaultAllowed && (← Axioms.standardOnly roots) then return e
  let found ← Axioms.offenders roots allowed
  unless found.isEmpty do
    throwError "certified_decide: the {what} depends on axioms outside {allowed}:{indentD
      (MessageData.joinSep (found.toList.map fun (name, axioms) =>
        m!"{.ofConstName name}: {axioms.toList}") Format.line)}"
  return e

/-- `x` with heartbeats of its own: the limit is `maxHeartbeats` at this call, it counts from the
start of `x`, and what `x` spends does not count for the rest of the proof. So `set_option
maxHeartbeats n in` also works inside a proof, where Lean's own tactics keep the limit of the
command. -/
private def withOwnLimit (x : TermElabM α) : TermElabM α := do
  let limit := Core.getMaxHeartbeats (← getOptions)
  return (← EndToEnd.withOwnHeartbeats <| withCurrHeartbeats <|
    withTheReader Core.Context ({ · with maxHeartbeats := limit }) x).1

/-- Close the main goal `p` with the proof that `prove` finds for `p` and its `Decidable` instance.
Neither the instance nor the proof is searched in the local context of the goal: a closed
proposition needs nothing of it, and a local instance gives no closed proof. The proposition may
depend on `propext`, `Classical.choice` and `Quot.sound`, and the proof on these and on the axioms
that `prove` returns with it: none, except for `+native`, which returns the one of its own run. The
option `debug.skipKernelTC`, with which the kernel checks nothing, is an error. Inside a tactic that
lowers the transparency, such as the discharger of `simp`, `prove` still unfolds its own definitions. -/
def closeGoal (prove : Expr → Expr → TermElabM (Expr × List Name)) : TacticM Unit :=
  closeMainGoalUsing `certified_decide fun expectedType _ => do
    if debug.skipKernelTC.get (← getOptions) then
      throwError "certified_decide: Lean's kernel checks nothing while `debug.skipKernelTC` is set"
    let p ← audited "proposition" (← goalProposition expectedType)
    withLCtx {} {} <| withAtLeastTransparency .default do
      -- No record: the tactic fails with the error below.
      let inst ← try synthInstance (mkApp (mkConst ``Decidable) p) catch _ =>
        throwError "certified_decide: no Decidable instance for{indentExpr p}"
      let (proof, added) ← withOwnLimit <| withoutFileLemmas (prove p inst)
      audited "proof" proof (added ++ Axioms.defaultAllowed)

end CertiLean.Tactic.Decide
