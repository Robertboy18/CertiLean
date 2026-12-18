/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Kernel

namespace CertiLean.Tactic.Certify

open Lean CertiLean.EndToEnd

/-- The kernel's check of one theorem: heartbeats, in thousands, and milliseconds. -/
structure KernelCost where
  heartbeats : Nat := 0
  milliseconds : Nat := 0

/-- Add a noncomputable definition whose equation lemmas can be realized. -/
def addDefinition (name : Name) (type value : Expr) (doc : String) : CoreM Unit := do
  let env ← getEnv
  addDecl <| .defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight env value + 1), safety := .safe }
  modifyEnv (addNoncomputable · name)
  enableRealizationsForConst name
  addDocStringCore name doc

/-- Check the theorem synchronously. On failure restore the environment so `addDecl`'s
error recovery cannot leave a replacement constant behind. -/
def addTheorem (name : Name) (type value : Expr) (doc : String) : CoreM KernelCost := do
  let start ← IO.monoMsNow
  let env ← getEnv
  let levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let heartbeats ← try addDeclHeartbeats <| .thmDecl { name, levelParams, type, value }
    catch error =>
      setEnv env
      throw error
  let milliseconds := (← IO.monoMsNow) - start
  addDocStringCore name doc
  return { heartbeats, milliseconds }

/-- Elaborate `term` for the declaration `name` (against `expected` when given), synchronously and
without error recovery; an error is raised when the result keeps a metavariable. -/
def elabClosed (name : Name) (term : Term) (expected : Option Expr := none) :
    Elab.TermElabM Expr :=
  Elab.Term.withDeclName name <| withOptions (Elab.async.set · false) <|
    Elab.Term.withoutErrToSorry do
      let value ← Elab.Term.elabTermEnsuringType term expected
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      if value.hasMVar then throwError "unresolved metavariables in {name}"
      return value

/-- `addDefinition` of the elaborated `term` (`elabClosed`), at its inferred type. -/
def addElabDefinition (name : Name) (term : Term) (doc : String) : Elab.TermElabM Unit := do
  let value ← elabClosed name term
  addDefinition name (← Meta.inferType value) value doc

/-- `addTheorem` of the elaborated statement `type` and of `proof` elaborated against it. -/
def addElabTheorem (name : Name) (type proof : Term) (doc : String) :
    Elab.TermElabM KernelCost := do
  let type ← elabClosed name type
  addTheorem name type (← elabClosed name proof type) doc

end CertiLean.Tactic.Certify
