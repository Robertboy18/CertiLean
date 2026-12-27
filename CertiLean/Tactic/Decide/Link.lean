/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Row
public import CertiLean.Tactic.Decide.Linker

/-! # Shared linking policy for closed decisions and `certilean f with_imports` -/

public section

namespace CertiLean.Tactic.Decide

open Lean

register_option certified.linkLimit : Nat := {
  defValue := 64
  descr := "maximum imported functions to try linking for a certification root"
}

/-- A boxing wrapper for an external needs a registered proof about that external. -/
private def hasHeader (f : Name) : CoreM Bool := do
  return (← Header.headerRows).any (·.function == f)

/-- Recompile one callee with the registered header proofs. -/
def linkCallee (g : Name) (source? : Option Environment := none) (closedTerms : Bool := false) :
    CoreM (Except String Linked) :=
  linkCalleeWith hasHeader g source? closedTerms

/-- Recompile reachable callees and report failures to the certification route. -/
def linkCallees (root : Name) (limit : Nat := 64) (source? : Option Environment := none)
    (closedTerms : Bool := false) : CoreM (Array Linked × Array (Name × String)) := do
  let links ← linkCalleesWith hasHeader root limit source? closedTerms
  return (links.linked, links.unlinked)

/-- Recompile reachable callees for a recording of at most `declarations` declarations. The recording has to leave the
initializers of closed terms out when the result says so (`Links.cut`). -/
def linkRecorded (root : Name) (limit : Nat) (source? : Option Environment) (closedTerms : Bool)
    (declarations : Nat) : CoreM Links :=
  linkCalleesWith hasHeader root limit source? closedTerms (some declarations)

/-- Recompute the section after each link so a new direct call to a function
whose address was taken earlier brings its body into the search. -/
def linkRecordedSection (select : BodySelection) (root : Name) (limit : Nat)
    (source? : Option Environment) (declarations : Nat) : CoreM Links :=
  linkSelectedWith (some select) hasHeader root limit source? true (some declarations)

/-- An explicit request for imports must link at least one body. -/
def linkRequired (root : Name) (limit : Nat) (source? : Option Environment := none) :
    CoreM (Array Linked) := do
  let (linked, skipped) ← linkCallees root limit source? (closedTerms := true)
  if linked.isEmpty then
    let why := skipped.toList.map fun (g, reason) => m!"{g}: {reason}"
    throwError "no imported body linked for {root}{indentD (MessageData.joinSep why Format.line)}"
  return linked

end CertiLean.Tactic.Decide
