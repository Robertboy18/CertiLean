/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Attempt

/-!
# What a dropped attempt leaves

`left run` logs a warning, runs `run`, an attempt of `logged`, which logs an error and adds the
definition `attempted`, and prints what `run` gave and whether the error, the definition and the
warning from before are there after it:

* an attempt that succeeds keeps both;
* one that throws, or reaches the limit of heartbeats, leaves neither (`attemptOr`, `attempt?`), and
  so does one whose value `keep` refuses;
* with `limits := false` the limit propagates;
* an interrupt propagates from each.

A type inferred in a dropped attempt does not stay in the cache of `MetaM` (`typed`), and a
metavariable assigned in it is unassigned again.
-/

namespace CertiLeanTest.Certify.Attempt

open Lean Elab Command Term CertiLean.Tactic.Certify

/-- Logs an error and adds the definition `attempted`. -/
def logged : TermElabM Unit := do
  logError "logged by the attempt"
  addDecl <| .defnDecl {
    name := `attempted, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0
    hints := .abbrev, safety := .safe }

/-- The outcome of `run` and what stays after it. The state is restored afterwards. -/
def left (run : TermElabM String) : TermElabM String := do
  let saved ← Term.saveState
  logWarning "logged before the attempt"
  let outcome ← run
  let messages := (← getThe Core.State).messages
  let texts ← messages.toList.mapM (·.data.toString)
  let text := s!"{outcome}: error {texts.contains "logged by the attempt"}, \
    definition {(← getEnv).contains `attempted}, warning {texts.contains "logged before the attempt"}"
  saved.restore
  return text

/-- An attempt that logs, adds and then reaches the limit of heartbeats. -/
def limited : TermElabM String := do
  logged
  Core.throwMaxHeartbeat `attempt `maxHeartbeats 1000
  return "past the limit"

/-- info: "kept: error true, definition true, warning true" -/
#guard_msgs in
#eval left (attemptOr (do logged; return "kept") fun _ => return "dropped")

/-- info: "dropped: error false, definition false, warning true" -/
#guard_msgs in
#eval left (attemptOr (do logged; throwError "no") fun _ => return "dropped")

/-- info: "dropped: error false, definition false, warning true" -/
#guard_msgs in
#eval left (attemptOr limited fun _ => return "dropped")

/-- info: "refused: error false, definition false, warning true" -/
#guard_msgs in
#eval left (attemptOr (do logged; return "refused") (fun _ => return "dropped") (keep := (· == "kept")))

/-- info: "none, noted: error false, definition false, warning true" -/
#guard_msgs in
#eval left do
  let noted ← IO.mkRef false
  let value? ← attempt? (do logged; throwError "no" : TermElabM Nat) fun _ => noted.set true
  return s!"{value?}{if ← noted.get then ", noted" else ""}"

/-- Whether a runtime exception leaves `run`. -/
def reachesLimit (run : TermElabM String) : TermElabM Bool :=
  tryCatchRuntimeEx (do discard run; return false) fun error => return error.isRuntime

/-- info: (false, true) -/
#guard_msgs in
#eval do
  let drop (limits : Bool) := attemptOr limited (fun _ => return "dropped") (limits := limits)
  return (← withoutModifyingState (reachesLimit (drop true)),
    ← withoutModifyingState (reachesLimit (drop false)))

/-- Whether an interrupt leaves `run`. -/
def interrupts (run : TermElabM String) : TermElabM Bool := do
  let core ← readThe Core.Context
  let state ← getThe Core.State
  let action : CoreM String := run.run' {} {} |>.run'
  match ← (action.run core state).toBaseIO with
  | .ok _ => return false
  | .error error => return error.isInterrupt

/-- info: [true, true, true] -/
#guard_msgs in
#eval do
  let interrupt : TermElabM String := throwInterruptException
  return [← interrupts (attemptOr interrupt fun _ => return "dropped"),
    ← interrupts (attemptOr interrupt (fun _ => return "dropped") (limits := false)),
    ← interrupts (do return s!"{← attempt? interrupt}")]

/-- Adds `attemptedFn`, the constant function of `value : type` on `Nat`, and the inferred type of
`attemptedFn 0`. -/
def typed (type value : Name) : TermElabM Expr := do
  let nat := Lean.mkConst ``Nat
  addDecl <| .defnDecl {
    name := `attemptedFn, levelParams := [], type := .forallE `n nat (Lean.mkConst type) .default
    value := .lam `n nat (Lean.mkConst value) .default, hints := .abbrev, safety := .safe }
  Meta.inferType (.app (Lean.mkConst `attemptedFn) (mkNatLit 0))

/-- info: (`Nat, `Bool, `Bool) -/
#guard_msgs in
#eval show TermElabM (Name × Name × Name) from withoutModifyingState do
  let first ← IO.mkRef Name.anonymous
  attemptOr (do first.set (← typed ``Nat ``Nat.zero).constName!; throwError "no")
    fun _ => return ()
  let refused ← attemptOr (keep := fun _ => false) (return (← typed ``Bool ``Bool.true).constName!)
    fun _ => return .anonymous
  let last := (← typed ``Bool ``Bool.false).constName!
  return (← first.get, refused, last)

/-- info: (false, true) -/
#guard_msgs in
#eval show TermElabM _ from do
  let goal ← Meta.mkFreshExprMVar (Lean.mkConst ``Nat)
  let assigned (drop : Bool) : TermElabM Bool := do
    attemptOr (do goal.mvarId!.assign (mkNatLit 0); if drop then throwError "no") fun _ => return ()
    goal.mvarId!.isAssigned
  return (← assigned true, ← assigned false)

end CertiLeanTest.Certify.Attempt
