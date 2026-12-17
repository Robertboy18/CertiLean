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

end CertiLean.Tactic.Certify
