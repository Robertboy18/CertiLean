/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-! # Caller graphs over cells computed under the LP64 width premise -/

namespace CertiLeanTest.Certify.WordGraph

open Lean CertiLean.EndToEnd CertiLeanCertify

/-- A comparison that requires a size word in the replay. -/
@[noinline] def before (x y : USize) : Nat := if x < y then 7 else 0

/-- A cache with no closure. -/
@[noinline] def answer : Nat := before 7 9

/-- Combine the initialized value with a caller argument. -/
def read (x : Nat) : Nat := x + answer

/-- A callback stored by the builder. -/
@[noinline] def successor (n : Nat) : Nat := n + 1

/-- Store the callback without executing it during initialization. -/
@[noinline, nospecialize] def choose (f : Nat → Nat) (x : UInt64) : Nat :=
  if x == 0 then f 3 else (x.toUSize &&& 7).toNat

/-- A cache with a closure in its initializer. -/
@[noinline] def cached : Nat := choose successor 258

/-- Use the value after the closure has been allocated. -/
def readBuilt (n : Nat) : Nat := n + cached

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean read

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean readBuilt

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms read.certified.refines_graph_lp64 readBuilt.certified.refines_graph_lp64

run_meta do
  let env ← getEnv
  for ns in [``read.certified.refines, ``readBuilt.certified.refines] do
    let target := ns.getPrefix ++ `refines_initial_cells_lp64
    let graph := ns.getPrefix ++ `refines_graph_lp64
    let claim := (← getConstInfo graph).type
    let added := #[ns, target, graph]
    unless reportedTheorem env ns added == ns &&
        (besideClaims ns.getPrefix ns ns added).contains ("graphLP64", graph) &&
        (claimReport env graph).1 == some #["System.Platform.numBits = 64"] &&
        (initializersRun env graph).isEmpty &&
        claim.getForallBody.getAppFn.constName?.any (initializedGraph · claim.getForallBody.getAppArgs) do
      throwError "expected an additional LP64 caller graph over the initialized values"
    let some form := claimForm? env claim | throwError "unrecognized initializer graph"
    unless form.covers .arrays && form.reached?.any (·.predicate == "HeapGraph") do
      throwError "missing caller graph"

    -- A different width and an unrelated proposition must both fail.
    let width ← Meta.mkEq (mkConst ``System.Platform.numBits) (mkRawNatLit 32)
    for other in [mkConst ``True, width] do
      let bad := claim.replace fun e =>
        if CertiLean.Tactic.Header.isPlatformPremise e then some other else none
      unless (claimForm? env bad).isNone do throwError "accepted another graph premise"

/-- The incoming callback must still run under the nested runtime. -/
@[noinline, nospecialize] def use (f : Nat → Nat) (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | _ :: _ => f cached

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean use

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms use.certified.refines_graph_lp64

run_meta do
  let graph := ``use.certified.refines_graph_lp64
  unless (claimReport (← getEnv) graph).1 ==
      some #[nestedClosuresPremise, "System.Platform.numBits = 64"] &&
      (← assumesRuns graph) do
    throwError "the width premise and callback obligation must both remain visible"

-- The direct header proof must not silently accept an evaluator which
-- supplies different primitives, even if all the reader fields coincide.
run_meta do
  let env ← getEnv
  for (ns, debts) in [(``read.certified.refines, #[]), (``readBuilt.certified.refines, #[]),
      (``use.certified.refines, #[nestedClosuresPremise])] do
    let graph := ns.getPrefix ++ `refines_word_graph
    let type := (← getConstInfo graph).type
    unless (claimReport env graph).1 == some debts && (initializersRun env graph).isEmpty do
      throwError "missing header proof or hidden callback on {ns}"
    let altered := type.replace fun e =>
      if e.isConstOf ``CellReplay.SizeWord.target then some (mkConst ``True) else none
    unless altered != type && (claimForm? env altered).isNone do
      throwError "accepted an unrelated evaluator"

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms read.certified.refines_word_graph readBuilt.certified.refines_word_graph
  use.certified.refines_word_graph

end CertiLeanTest.Certify.WordGraph
