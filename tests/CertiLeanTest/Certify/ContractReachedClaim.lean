/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ContractReached
import CertiLeanCertify.Claim

/-!
# The report class of the counted contract claims at reached memories

The report classifies `f.certified.refines_reached` when certify adds it
(`CertiLeanCertify.claimTheorem`). For a counted contract claim it is
`EndToEnd.CountedReachedRuns` at its runtime map `runtime`: no premise, at the scope of the counted
contract claim of `runtime` from every memory reached from the initial memory by emitted closure
placements, and `CountsReady entry` from any other memory. The pins: the single-function claims of
`least` and `bump` and the module claims of `leastPair` and `addMaxOf`; `leastOwned` has no such
theorem and keeps the class of its `refines`. Each is one example of the syntactic case of
`claimForm?`, which covers the statement of every program.
-/

namespace CertiLean.Tactic.ContractReachedClaimTests

open Lean

/--
info: CertiLean.Tactic.ContractCountedTests.least.certified.refines_reached: (some #[]) | EndToEnd.dispatcher with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLean.Tactic.ContractCountedTests.bump.certified.refines_reached: (some #[]) | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLean.Tactic.CountedCallerTests.leastPair.certified.refines_reached: (some #[]) | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLean.Tactic.CountedCallerTests.addMaxOf.certified.refines_reached: (some #[]) | EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLean.Tactic.ContractCountedTests.leastOwned.certified.refines: (some #[CoveredFact entry, CountsReady caller, 1 + (headroom + budget) < 2 ^ 31, MpzTied caller]) | generated-main data runtime with the assumed big-number contracts; in a model that permits every outcome of each number contract
-/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  for f in [`ContractCountedTests.least, `ContractCountedTests.bump,
      `CountedCallerTests.leastPair, `CountedCallerTests.addMaxOf,
      `ContractCountedTests.leastOwned] do
    let refines := `CertiLean.Tactic ++ f ++ `certified.refines
    IO.println s!"{CertiLeanCertify.claimTheorem env refines}: \
      {CertiLeanCertify.claimPremises env refines} | {CertiLeanCertify.claimScope env refines}"

end CertiLean.Tactic.ContractReachedClaimTests
