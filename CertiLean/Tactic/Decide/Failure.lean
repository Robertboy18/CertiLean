/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Decision

/-! # Why a route of `certified_decide` gives no proof

Each route returns a `Failure` instead of a message, so the tactic chooses the next route
and renders the reason without inspecting message text.
-/

namespace CertiLean.Tactic.Decide

open Lean
open CertiLean.Tactic.Certify

/-- Why a route of `certified_decide` gives no proof. -/
inductive Failure where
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
  /-- The kernel does not reduce the decision to `true`: the proposition is false, or a definition
  that the kernel does not unfold blocks the evaluation. -/
  | notTrue
  /-- The kernel did not finish the evaluation of the decision within `limit` thousand steps. -/
  | steps (limit : Nat)
  /-- An error of the elaborator or the kernel. -/
  | error (detail : MessageData)

/-- One line per failure, about the decision function of the goal. -/
def Failure.toMessageData : Failure → MessageData
  | .noLiterals => "the proposition has no fixed-width integer literal to make a parameter"
  | .notAbstractable => "making its literals parameters is not type correct"
  | .compile detail => m!"the decision function does not compile: {detail}"
  | .rejected r => m!"certify rejects the decision function: {r.phase}: {r.reason}"
  | .noTotal reason => m!"the decision function has no level-3 certificate: {reason}"
  | .claimShape claim => m!"the level-3 claim is not over scalar call inputs: {claim}"
  | .parameters f => m!"the replayed function {f} has parameters"
  | .link detail => m!"the Clight program could not be linked: {detail}"
  | .stuck round none => m!"replay has no checked transition at round {round}"
  | .stuck round (some f) =>
    m!"replay has no checked transition at round {round}, at the external call {f}"
  | .fuel rounds => m!"replay did not return within {rounds} rounds (option `rounds`)"
  | .nonBoolean => "the call returned a value that encodes no Boolean"
  | .heartbeats => "Lean reached the heartbeat limit (option `maxHeartbeats`)"
  | .notTrue => "the kernel does not reduce the decision to `true`"
  | .steps limit => m!"the kernel did not finish within {limit} thousand steps (option `maxHeartbeats`)"
  | .error detail => detail

instance : ToMessageData Failure := ⟨Failure.toMessageData⟩

end CertiLean.Tactic.Decide
