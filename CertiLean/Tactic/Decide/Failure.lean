/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Decide.Diagnostic

public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Decide.Diagnostic

/-! # Why a route of `certified_decide` gives no proof

Each route returns a `Failure` instead of a message, so the tactic chooses the next route
and renders the reason without inspecting message text. `Failure.toMessageData` is the full reason
and `Failure.brief` one line of it.
-/

public meta section

namespace CertiLean.Tactic.Decide

open Lean
open CertiLean.Tactic.Certify

/-- Why a route of `certified_decide` gives no proof. -/
inductive Failure where
  /-- The proposition is false, as `how` says. No other route can prove it. -/
  | refuted (how : MessageData)
  /-- The goal has no literal of a fixed-width integer type, so its decision function is the
  constant `decide p`. -/
  | noLiterals
  /-- Replacing the literals by parameters is not type correct. -/
  | notAbstractable
  /-- The decision function or root does not compile. -/
  | compile (detail : MessageData)
  /-- `certify` rejects the function. -/
  | rejected (rejection : Rejection)
  /-- `certify` states no total correctness claim for the function. -/
  | noTotal (reason : String)
  /-- The total correctness claim is not about scalar call inputs and Clight outputs. -/
  | claimShape (claim : MessageData)
  /-- The function of a closed replay has parameters. -/
  | parameters (function : Name)
  /-- The pipeline evaluation or the linker failed for the interpreter's program. -/
  | link (detail : String)
  /-- No checked transition at round `round`, at a call of `external` when there is one. -/
  | stuck (round : Nat) (external : Option String)
  /-- The call did not return within `rounds` rounds. -/
  | fuel (rounds : Nat)
  /-- The call returned a value that encodes no Boolean. -/
  | nonBoolean
  /-- The route reached the heartbeat limit (option `maxHeartbeats`). -/
  | heartbeats
  /-- The kernel does not reduce the decision to `true`, and the search for the constant that stops
  it reached its limit of `limit` thousand allocations. -/
  | notTrue (limit : Nat)
  /-- The kernel's evaluation of the decision stops at `constant`. -/
  | blocked (constant : Name) (why : Blocker)
  /-- The kernel did not finish the evaluation of the decision within `limit` thousand steps. -/
  | steps (limit : Nat)
  /-- The route made more than `limit` thousand allocations, the unit of `maxHeartbeats`. -/
  | allocations (limit : Nat)
  /-- The recursion of the route is deeper than `limit`. -/
  | depth (limit : Nat)
  /-- The evaluation of the decision ends at `term`, which is not a Boolean value. -/
  | stopped (term : MessageData)
  /-- No rule of rewriting applies. `detail` is the last error. -/
  | noRule (detail : MessageData)
  /-- The rules of rewriting leave `goal`, which neither the direct check nor symbolic evaluation
  proves, for these reasons. -/
  | left (goal : Expr) (direct symbolic : Failure)
  /-- An error of the elaborator or the kernel. -/
  | error (detail : MessageData)

/-- Whether the route stopped at a limit that `maxHeartbeats` sets, so that it may give a proof with
more of it. -/
def Failure.limited : Failure → Bool
  | .steps _ | .allocations _ | .heartbeats => true
  | .left _ direct symbolic => direct.limited || symbolic.limited
  | _ => false

/-- One line per failure, about the decision function of the goal. -/
def Failure.toMessageData : Failure → MessageData
  | .refuted how => m!"the proposition is false: {how}"
  | .noLiterals => "the proposition has no fixed-width integer literal to make a parameter"
  | .notAbstractable => "making its literals parameters is not type correct"
  | .compile detail => m!"the decision function does not compile: {detail}"
  | .rejected r => m!"certify rejects the decision function: {r.phase}: {r.reason}"
  | .noTotal reason => m!"the decision function has no total correctness certificate: {reason}"
  | .claimShape claim => m!"the total correctness claim is not over scalar call inputs: {claim}"
  | .parameters f => m!"the replayed function {f} has parameters"
  | .link detail => m!"the Clight program could not be linked: {detail}"
  | .stuck round none => m!"replay has no checked transition at round {round}"
  | .stuck round (some f) =>
    m!"replay has no checked transition at round {round}, at the external call {f}"
  | .fuel rounds => m!"replay did not return within {rounds} rounds (option `rounds`)"
  | .nonBoolean => "the call returned a value that encodes no Boolean"
  | .heartbeats => "Lean reached the heartbeat limit (option `maxHeartbeats`)"
  | .notTrue limit => m!"the kernel does not reduce the decision to `true`, and the search for the \
    constant that stops it needs more than {limit} heartbeats (option `maxHeartbeats`)"
  | .blocked constant why => m!"stopped at {why.describe constant}"
  | .steps limit =>
    m!"the kernel did not finish within {limit} thousand steps (option `maxHeartbeats`)"
  | .allocations limit => m!"more than {limit} heartbeats (option `maxHeartbeats`)"
  | .depth limit => m!"the recursion is deeper than {limit}"
  | .stopped term => m!"stopped at `{term}`"
  | .noRule detail => m!"no rule applies{indentD detail}"
  | .left goal direct symbolic =>
    let direct := m!"direct check: {direct.toMessageData}"
    let symbolic := m!"symbolic evaluation: {symbolic.toMessageData}"
    m!"the rules leave `{goal}`{indentD direct}{indentD symbolic}"
  | .error detail => detail

instance : ToMessageData Failure := ⟨Failure.toMessageData⟩

/-- Throw this failure as an error of the tactic, with the tag `CertiLean.refuted` when it shows
that the proposition is false. -/
def Failure.throw (why : Failure) : CoreM α :=
  let message := m!"certified_decide: {why}"
  throwError if why matches .refuted _ then .tagged `CertiLean.refuted message else message

/-- `message` in one line of at most `most` characters, without the name of the tactic before it:
its first line without a colon at the end, or with `whole` all its lines. The text is computed when
it is shown, within a limit of heartbeats. -/
private def inLine (message : MessageData) (whole := false) (most := 300) : MessageData :=
    .ofLazyM do
  let bound (c : Core.Context) := { c with maxHeartbeats := 2000000 }
  tryCatchRuntimeEx (withTheReader Core.Context bound <| withCurrHeartbeats do
    let names := { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
    let lines := (← (← addMessageContext (.withNamingContext names message)).toString).splitOn "\n"
    let text := if whole then " ".intercalate (lines.map (·.trimAscii.toString))
      else ((lines.headD "").dropSuffix ":").toString
    let text := (text.dropPrefix "certified_decide: ").toString
    return m!"{if text.length ≤ most then text else (text.take (most - 1)).toString ++ "…"}")
    -- No record: the caller has the reason, and this only prints it.
    fun _ => return "(the reason is too large to print)"

/-- `Failure.toMessageData` in one line. -/
def Failure.brief : Failure → MessageData
  | .noRule _ => "no rule applies"
  | .left goal direct symbolic =>
    let goal := inLine m!"{goal}" (whole := true) (most := 100)
    m!"the rules leave `{goal}` (direct check: {direct.brief}; symbolic evaluation: \
      {symbolic.brief})"
  | why@(.stopped _) => inLine why.toMessageData true
  | why => inLine why.toMessageData

end CertiLean.Tactic.Decide
