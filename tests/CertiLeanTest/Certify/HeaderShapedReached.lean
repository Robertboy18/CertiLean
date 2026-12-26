/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.ContractTail
import CertiLeanTest.Certify.HeaderOnceShapedModule
import CertiLeanTest.Certify.JoinContract

/-!
# The shaped header contract claims at reached memories

Certify adds `f.certified.refines_reached` (and `n_reached` at the principal claim `n` of the
route) at the shaped claims of the contract route at the inline-closure header: `H.reachedRuns`
(`EndToEnd/Closing/HeaderShapedReached.lean`), `EndToEnd.CountedReachedRuns` at the runtime map
of the ghost of the caller's world and heap, where the counts and the MPZ tie of the caller
condition are derived at every memory reached from the initial memory by emitted closure
placements and constructor objects, and the premise on the arguments is kept. The report reads
that claim (`CertiLeanCertify.claimTheorem`): its premise on the arguments, and its caller
condition at the entry from any other memory. The pins: `JoinContractTests.sat`
(`HeaderContractShapedCallRefines`), `bump` (`HeaderNatArithShapedCallRefines`), the wrappers
`pickW` and `satW` (the module forms), and `ContractTail.allLt5`, whose principal claim `typed` is
`HeaderContractTypedCallRefines`. At the shaped members of a module with once reads
(`HeaderContractOnceShapedModuleCallRefines`, under the binders of the stored values) the claim is
`EndToEnd.CountedStaticReachedRuns`, from the memories reached from an initial world with statics
(`ContractOnceShapedModuleCallRefinesOver.staticReachedRuns`), with the once cells warm at the
caller: the pin is `HeaderOnceShapedModule.fA`. Each is one example; the theorems hold for every
program, shape or type context, table of once cells, module, function and body.
-/

namespace CertiLeanTest.Certify.HeaderShapedReached

open Lean
open CertiLean.EndToEnd
open CertiLean.Tactic.JoinContractTests
open CertiLeanTest.Certify.ContractTail

/-- The claim of `sat` at the reached memories. -/
example := (sat.certified.refines_reached : CountedReachedRuns sat.certified.input.program _ _ _ id
  sat.certified.input.function sat.certified.input.declaration sat.certified.input.code _)

/-- The typed claim of `allLt5` at the reached memories. -/
example := (allLt5.certified.typed_reached : CountedReachedRuns allLt5.certified.input.program _ _ _ id
  allLt5.certified.input.function allLt5.certified.input.declaration allLt5.certified.input.code _)

/-- The claim of `fA` at the memories reached from an initial world with statics, at every stored
value of its once cells. -/
example :=
  (CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.refines_reached : ∀ value _typed,
  CountedStaticReachedRuns CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.program
    _ _ _ id
    (CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm
      CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.program.input ⟨_, value⟩)
    CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.function
    CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.declaration
    CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.code _)

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sat.certified.refines_reached bump.certified.refines_reached
  pickW.certified.refines_reached satW.certified.refines_reached allLt5.certified.typed_reached
  CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.refines_reached

/--
info: CertiLean.Tactic.JoinContractTests.sat.certified.refines_reached: (some #[ParametersShaped entry]) | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLean.Tactic.JoinContractTests.bump.certified.refines_reached: (some #[ParametersShaped entry]) | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLean.Tactic.JoinContractTests.pickW.certified.refines_reached: (some #[ParametersShaped entry]) | generated-main data runtime with the assumed big-number contracts and the Nat arithmetic contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLean.Tactic.JoinContractTests.satW.certified.refines_reached: (some #[ParametersShaped entry]) | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLeanTest.Certify.ContractTail.allLt5.certified.refines_reached: (some #[ParametersShaped entry]) | generated-main data runtime with the assumed big-number contracts, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.refines_reached: (some #[OnceStatics.Warm caller, ParametersShaped entry]) | generated-main data runtime with the assumed big-number contracts, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract
-/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  for f in [``sat, ``bump, ``pickW, ``satW, ``allLt5,
      ``CertiLeanTest.Certify.HeaderOnceShapedModule.fA] do
    let refines := f ++ `certified.refines
    IO.println s!"{CertiLeanCertify.claimTheorem env refines}: \
      {CertiLeanCertify.claimPremises env refines} | {CertiLeanCertify.claimScope env refines}"

end CertiLeanTest.Certify.HeaderShapedReached
