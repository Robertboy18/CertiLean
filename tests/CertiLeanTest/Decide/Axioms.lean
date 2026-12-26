/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Decide.ByRoute
import CertiLeanTest.Certify.Forged

/-!
# The axioms of the proofs of `certified_decide`

* One proof for each route, with the default options, `(share := 0)` and `+fast`, depends on at most
  `propext`, `Classical.choice` and `Quot.sound`.
* A lemma of the file with the statement of the goal, but with another axiom, does not replace the
  proof that `certified_decide` finds: by the kernel decision, by rewriting, or from C code.
* `Decide.closeGoal`, through which every mode closes its goal, rejects a proof with another axiom
  and names the constant and the axiom, also when a metavariable stands for the proof, and when the
  axiom is a theorem that the kernel has rejected. It admits an axiom that the mode adds, and no
  other one. It rejects a proposition with another axiom, and the option with which the kernel
  checks nothing.

`CertiLeanAsm.Witness.Native` tests the mode `+native`.
-/

namespace CertiLean.Tactic.DecideTests.Axioms

open Lean

/-- Ackermann's function. The kernel gets stuck on its termination by a lexicographic order. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

theorem direct : 10 < 2 ^ 5 := by by_route decide certified_decide

theorem direct_fast : 10 < 2 ^ 5 := by by_route decide certified_decide +fast

theorem symbolic_fast : ack 2 2 = 7 := by by_route symbolic certified_decide +fast

theorem rewriting_fast : 8 ∈ List.range 1000000 := by certified_decide +fast

theorem code_run : (7 : UInt64) + 1 = 8 := by by_route run certified_decide (share := 0)

theorem code_root : 10 < 2 ^ 5 := by by_route root certified_decide (share := 0)

theorem code_replay : [1, 2, 3].all (· < 5) = true := by
  by_route root certified_decide (share := 0)

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms direct direct_fast symbolic_fast rewriting_fast code_run code_root code_replay

/-- The bound of `three` is an auxiliary lemma `3 < 10` of this file that uses another axiom. -/
def three : Fin 10 := ⟨3, False.elim ForgedTests.bogus⟩

/-- The same for `7 < 1000000`, to which rewriting takes the goal `mem_fast`. -/
def seven : Fin 1000000 := ⟨7, False.elim ForgedTests.bogus⟩

theorem lt_fast : 3 < 10 := by by_route decide certified_decide +fast

theorem lt_default : 3 < 10 := by by_route decide certified_decide

theorem lt_code : 3 < 10 := by by_route root certified_decide (share := 0)

theorem mem_fast : 7 ∈ List.range 1000000 := by certified_decide +fast

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms lt_fast lt_default lt_code mem_fast

-- The table of the file is there again after the tactic: Lean's own `decide +kernel` finds the lemma.
theorem lt_lean : 3 < 10 := by decide +kernel

/-- info: 'CertiLean.Tactic.DecideTests.Axioms.lt_lean' depends on axioms: [ForgedTests.bogus] -/
#guard_msgs in
#print axioms lt_lean

/-- Close the goal with the constant `proof` as a mode of `certified_decide` that adds the axioms
`added` does. -/
elab "exit_with " proof:ident " adding " "[" added:ident,* "]" : tactic =>
  Decide.closeGoal fun _ _ => return (mkConst proof.getId, (added.getElems.map (·.getId)).toList)

/-- A false statement from the axiom of the forgery tests. -/
theorem forged : 2 = 3 := False.elim ForgedTests.bogus

example : (7 : UInt64) + 1 = 8 := by
  exit_with CertiLean.Tactic.DecideTests.Axioms.code_run adding []

/--
error: certified_decide: the proof depends on axioms outside [propext, Classical.choice, Quot.sound]:
  forged: [CertiLean.Tactic.ForgedTests.bogus]
-/
#guard_msgs in
example : 2 = 3 := by
  exit_with CertiLean.Tactic.DecideTests.Axioms.forged adding []

example : 2 = 3 := by
  exit_with CertiLean.Tactic.DecideTests.Axioms.forged adding [CertiLean.Tactic.ForgedTests.bogus]

/--
error: certified_decide: the proof depends on axioms outside [CertiLean.Tactic.DecideTests.Axioms.forged,
 propext,
 Classical.choice,
 Quot.sound]:
  forged: [CertiLean.Tactic.ForgedTests.bogus]
-/
#guard_msgs (whitespace := lax) in
example : 2 = 3 := by
  exit_with CertiLean.Tactic.DecideTests.Axioms.forged
    adding [CertiLean.Tactic.DecideTests.Axioms.forged]

/-- Close the goal with a metavariable that stands for `forged`. -/
elab "exit_by_metavariable" : tactic => Decide.closeGoal fun p _ => do
  let proof ← Meta.mkFreshExprMVar p
  proof.mvarId!.assign (mkConst ``forged)
  return (proof, [])

/--
error: certified_decide: the proof depends on axioms outside [propext, Classical.choice, Quot.sound]:
  forged: [CertiLean.Tactic.ForgedTests.bogus]
-/
#guard_msgs in
example : 2 = 3 := by exit_by_metavariable

/-- Close the goal with a theorem that the kernel rejects. Lean keeps its name, as an axiom. -/
elab "exit_rejected" : tactic => Decide.closeGoal fun p _ => do
  let name ← mkAuxDeclName
  try
    withOptions (Elab.async.set · false) <| addDecl <|
      .thmDecl { name, levelParams := [], type := p, value := mkConst ``True.intro }
  catch _ => pure ()
  return (mkConst name, [])

/-- error: certified_decide: the proof depends on axioms outside -/
#guard_msgs (substring := true) in
example : 2 = 3 := by exit_rejected

/-- A number from the axiom of the forgery tests. -/
def taken : Nat := False.elim ForgedTests.bogus

/--
error: certified_decide: the proposition depends on axioms outside [propext, Classical.choice, Quot.sound]:
  taken: [CertiLean.Tactic.ForgedTests.bogus]
-/
#guard_msgs in
example : taken = taken := by certified_decide

/-- error: certified_decide: Lean's kernel checks nothing while `debug.skipKernelTC` is set -/
#guard_msgs in
set_option debug.skipKernelTC true in
example : 10 < 2 ^ 5 := by certified_decide

end CertiLean.Tactic.DecideTests.Axioms
