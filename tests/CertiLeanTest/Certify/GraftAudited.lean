/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Decision

/-!
# Grafting the claims of a second decision

`graftAudited` adds the claims of a second decision to the environment of the first. Below, both
extend a common environment: the second decision's `ns.program` is `1` and its claim
`ns.refines_initial_cells` states `ns.program = 1`; the first decision's `ns.program` is `0`.

* The graft adds the claim of `ns.again.program`, a copy of the second decision's `ns.program`,
  and keeps the first's `ns.program`.
* When the first environment states `ns.again.program` otherwise, the graft fails: it gives `none`
  and the environment of the first decision, without the claim.
* When it fails there after it has added another claim and a constant that claim uses (the second
  decision's `ns.refines_reached`, which states `ns.extra = 3`, grafted first), it gives `none` and
  the environment of the first decision, without either of them.
* When the claim uses an axiom outside the standard three (one of the common environment, added
  here only for the duration of the test), the graft succeeds and the audit rejects the claim: it
  gives `none` and the environment of the first decision, without the claim.

In the decision (`certifyRecordedCostingWithMembers`) `none` keeps the first verdict as it is.
-/

namespace CertiLeanTest.Certify.GraftAudited

open Lean Elab CertiLean.Tactic.Certify

run_cmd Command.liftTermElabM do
  let saved ← getEnv
  let ns := `CertiLeanTest.Certify.GraftAudited.f.certified
  let nat := mkConst ``Nat
  let program := ns ++ `program
  let again := ns ++ `again ++ `program
  let claim := ns ++ `refines_initial_cells
  let number (name : Name) (value : Nat) : Declaration := .defnDecl
    { name, levelParams := [], type := nat, value := mkRawNatLit value, hints := .abbrev,
      safety := .safe, all := [name] }
  let equal (lhs : Expr) (rhs : Nat) : Expr :=
    mkApp3 (mkConst ``Eq [Level.one]) nat lhs (mkRawNatLit rhs)
  let theorem_ (type value : Expr) : Declaration := .thmDecl
    { name := claim, levelParams := [], type, value, all := [claim] }
  let valueOf (name : Name) : TermElabM (Option Expr) := do
    return ((← getEnv).find? name).bind (·.value?)
  let base ← getEnv
  addDecl (number program 1)
  addDecl (theorem_ (equal (mkConst program) 1)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) nat (mkRawNatLit 1)))
  let second ← getEnv
  setEnv base
  addDecl (number program 0)
  let first ← getEnv
  -- The graft of the claim, of `ns.again.program`.
  let some _ ← graftAudited second base ns [claim] | throwError "the graft failed"
  let some info := (← getEnv).find? claim | throwError "the claim is not grafted"
  unless info.type == equal (mkConst again) 1 do throwError "the claim is not of ns.again.program"
  unless (← valueOf again) == some (mkRawNatLit 1) && (← valueOf program) == some (mkRawNatLit 0) do
    throwError "the graft changed the first program"
  -- A taken `ns.again.program` keeps the first environment.
  setEnv first
  addDecl (number again 2)
  if (← graftAudited second base ns [claim]).isSome then
    throwError "a graft onto a name with another statement succeeded"
  if (← getEnv).contains claim then throwError "a failed graft kept the claim"
  unless (← valueOf again) == some (mkRawNatLit 2) && (← valueOf program) == some (mkRawNatLit 0) do
    throwError "a failed graft changed the first environment"
  -- A graft that fails after it has added a claim and a constant that claim uses keeps the first
  -- environment, without either.
  let taken ← getEnv
  let extra := ns ++ `extra
  let reached := ns ++ `refines_reached
  setEnv second
  addDecl (number extra 3)
  addDecl <| .thmDecl
    { name := reached, levelParams := [], type := equal (mkConst extra) 3,
      value := mkApp2 (mkConst ``Eq.refl [Level.one]) nat (mkRawNatLit 3), all := [reached] }
  let second ← getEnv
  setEnv taken
  -- The graft of `ns.refines_reached` alone adds `ns.extra`.
  let some _ ← graftAudited second base ns [reached]
    | throwError "the graft of the reached claim failed"
  unless (← getEnv).contains extra do throwError "the graft of the reached claim added no ns.extra"
  setEnv taken
  if (← graftAudited second base ns [reached, claim]).isSome then
    throwError "a graft onto a name with another statement succeeded"
  if [reached, extra, claim].any (← getEnv).contains then
    throwError "a failed graft kept a constant it added"
  unless (← valueOf again) == some (mkRawNatLit 2) && (← valueOf program) == some (mkRawNatLit 0) do
    throwError "a failed graft changed the first environment"
  -- A claim that the audit rejects keeps the first environment.
  setEnv base
  let unchecked := `CertiLeanTest.Certify.GraftAudited.unchecked
  addDecl (.axiomDecl
    { name := unchecked, levelParams := [], type := mkConst ``False, isUnsafe := false })
  let base ← getEnv
  addDecl (theorem_ (equal (mkRawNatLit 0) 1)
    (mkApp2 (mkConst ``False.elim [Level.zero]) (equal (mkRawNatLit 0) 1) (mkConst unchecked)))
  let second ← getEnv
  setEnv base
  if (← graftAudited second base ns [claim]).isSome then
    throwError "the audit admitted an axiom outside the standard three"
  if (← getEnv).contains claim then throwError "a rejected audit kept the claim"
  -- The graft alone succeeds, so the rejection is the audit's.
  discard <| graft second base claim (ns ++ `again ++ ·.replacePrefix ns .anonymous)
  unless (← getEnv).contains claim do throwError "the graft of the claim failed"
  -- The audit of a list finds the forbidden dependency wherever the offending theorem stands in it, and the
  -- axioms that its names have one by one.
  for names in [[``propext, claim, ``propext], [claim, ``propext, claim]] do
    let (_, used) ← CertiLean.Tactic.Axioms.audit names.toArray []
    let each ← names.flatMapM fun name => return (← CertiLean.Tactic.Axioms.of name).toList
    unless used.toList == each.eraseDups do throwError "the audit of the list differs from those of its names"
    if (← (auditedAxioms names).run).isOk then throwError "the audit accepted a forbidden dependency"
  if (← (auditedAxioms [``propext, ns ++ `absent]).run).isOk then
    throwError "the audit accepted a missing theorem"
  setEnv saved

end CertiLeanTest.Certify.GraftAudited
