/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Decide

/-!
# A string literal that is too long

The name of the global of a string literal contains the literal, and the steps after the recording recur
once for each bit of a name. So certify rejects a recording with a literal of more than `Size.maxSymbol`
bytes (`Size.longSymbol?`), before it evaluates or quotes the lowered program. Without the limit the
literal of 300,000 bytes below ends Lean with a stack overflow, which no command can catch: in certify,
and in both routes of `certified_decide` through C.
-/

namespace CertiLeanTest.Certify.LongLiteral

open Lean Elab Term CertiLean.Tactic CertiLean.Tactic.Certify

/-- The string literal of `n` letters `a`. -/
elab "letters% " n:num : term => return mkStrLit ("".pushn 'a' n.getNat)

/-- Whether a string is the long literal. -/
def isLong (text : String) : Bool := text == letters% 300000

/-- A function with a literal at the limit. -/
def atLimit (text : String) : Bool := text == letters% 65536

/-- `text` contains `part`. -/
def contains (text part : String) : Bool := (text.splitOn part).length > 1

run_elab
  match ← (recordDeclaration ``isLong).run with
  | .ok _ => throwError "the long literal is recorded"
  | .error rejection =>
    unless rejection.phase == "R (record)" &&
        contains rejection.reason "has a string literal of 300000 bytes" do
      throwError "another reason: {rejection.phase}: {rejection.reason}"
  if let .error rejection ← (recordDeclaration ``atLimit).run then
    throwError "a literal at the limit is rejected: {rejection.reason}"

/-- An opaque definition: Lean cannot unfold it, so `certified_decide` goes on to C code. -/
opaque hidden (text : String) : Bool := text.isEmpty

/-- The error with which `tac` fails on `goal`. -/
def errorOf (tac : TSyntax `tactic) (goal : Term) : TermElabM String := do
  let mvar ← Meta.mkFreshExprMVar (← elabType goal)
  let error ← try
      discard <| Tactic.run mvar.mvarId! (Tactic.evalTactic tac)
      pure none
    catch error => some <$> error.toMessageData.toString
  let some text := error | throwError "the tactic proves the goal"
  return text

run_elab
  for tac in [← `(tactic| certified_decide), ← `(tactic| certified_decide (share := 0))] do
    let text ← errorOf tac (← `(hidden (letters% 300000) = false))
    unless contains text "has a string literal of 300000 bytes" do
      throwError "another reason: {text.replace (letters% 300000) "…"}"

end CertiLeanTest.Certify.LongLiteral
