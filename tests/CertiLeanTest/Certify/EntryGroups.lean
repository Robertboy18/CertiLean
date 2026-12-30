/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Info

/-!
# Grouped checks of module entries

The checked theorem is the same right-associated conjunction as before
grouping. An invalid member in the first, middle or last group must fail.
-/

namespace CertiLeanTest.Certify.EntryGroups

open Lean Meta Elab Command CertiLean.Tactic.Certify

private def hooks : CertiLean.Tactic.Certify.Module.Hooks where
  addDefinition n t v d := addDefinition n t v d
  addTheorem n t v d := return (← addTheorem n t v d).heartbeats

private def samples (badAt : Option Nat) : MetaM (Array CountedRoute.Fact) := do
  let mut facts := #[]
  for i in [:7] do
    let v := mkRawNatLit i
    let rhs := if some i == badAt then mkRawNatLit (i + 1) else v
    facts := facts.push (Name.num `CertiLeanTest.Certify.EntryGroups.part i, ← mkEq v rhs, ← mkEqRefl v, "An entry.")
  return facts

run_cmd liftTermElabM do
  let name := `CertiLeanTest.Certify.EntryGroups.demo.certified.entries
  for i in [0, 3, 6] do
    let snap ← Before.now
    let accepted ← try
        CountedRoute.addEntryGroups hooks name (← samples (some i)) 2
        pure true
      catch _ => pure false
    snap.restore
    if accepted then throwError "accepted the invalid member at {i}"
  CountedRoute.addEntryGroups hooks name (← samples none) 2
  for i in [:3] do
    let n := Name.num name i
    unless (← getEnv).contains n && certificateOwner? n == some `CertiLeanTest.Certify.EntryGroups.demo do
      throwError "unrecognized group {n}"
  for other in [name ++ `helper, name ++ `«1», .num (name ++ `helper) 0] do
    if (certificateOwner? other).isSome then throwError "claimed an unrelated helper {other}"

example : 0 = 0 ∧ 1 = 1 ∧ 2 = 2 ∧ 3 = 3 ∧ 4 = 4 ∧ 5 = 5 ∧ 6 = 6 :=
  demo.certified.entries

#assert_axioms demo.certified.entries

end CertiLeanTest.Certify.EntryGroups
