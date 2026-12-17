/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ContractCounted
import CertiLeanTest.Certify.CountedCaller

/-!
# Tests for the counted contract claims at reached memories

Certify adds, beside a counted contract claim `f.certified.refines`, the theorem
`f.certified.refines_reached`: `EndToEnd.CountedReachedRuns` at a runtime map, the run of the function
from every memory reached from the initial memory of the program by emitted closure placements
and constructor objects (`EndToEnd.ClosureEntryReached`), where the memory invariant is derived
under that restriction of the construction histories, at the runtime of the ghost of the caller's
world and heap. The first examples state it for `least` (the single-function claim
`EndToEnd.CountedContractCallRefines`) and `bump` (`EndToEnd.CountedNatArithCallRefines`) of
`CertiLeanTest.Certify.ContractCounted`, then for the module functions `leastPair`
(`EndToEnd.HeaderCountedContractModuleCallRefines`, a structure argument) and `addMaxOf`
(`EndToEnd.CountedNatArithModuleCallRefines`) of `CertiLeanTest.Certify.CountedCaller`. The last
check: these functions have the theorem, and `leastOwned`, certified with
`EndToEnd.CoveredContractCallRefines`, has none. These are examples; the theorem they apply holds
for every program (`EndToEnd.CountedReachedRuns.of_contract`).
-/

namespace CertiLean.Tactic.ContractReachedTests

open CertiLean.Tactic.ContractCountedTests

/-- `refines_reached` of `least` is the run from every reached memory at the contract runtime. -/
example :
    EndToEnd.CountedReachedRuns least.certified.program
      (EndToEnd.contractRuntime least.certified.program) EndToEnd.dispatcherIds
      (Source.Model.prims.closeCalls [least.certified.declaration]) id
      least.certified.function least.certified.declaration least.certified.code :=
  least.certified.refines_reached

/-- `refines_reached` of `bump` is the run from every reached memory at the runtime of the Nat
arithmetic. -/
example :
    EndToEnd.CountedReachedRuns bump.certified.program
      (EndToEnd.natArithRuntime bump.certified.program) EndToEnd.dispatcherIds
      (Source.Model.prims.closeCalls [bump.certified.declaration]) id
      bump.certified.function bump.certified.declaration bump.certified.code :=
  bump.certified.refines_reached

/-- `refines_reached` of the module function `leastPair`, whose argument is a structure, at the
runtime map, projection identifiers and module of its claim. -/
example :
    ∃ runtime projectionIds P,
      EndToEnd.CountedReachedRuns CountedCallerTests.leastPair.certified.program runtime
        projectionIds (Source.Model.prims.closeCalls P) id
        CountedCallerTests.leastPair.certified.function
        CountedCallerTests.leastPair.certified.declaration
        CountedCallerTests.leastPair.certified.code :=
  ⟨_, _, _, CountedCallerTests.leastPair.certified.refines_reached⟩

/-- `refines_reached` of the module function `addMaxOf`, at the runtime map, projection identifiers
and module of its claim. -/
example :
    ∃ runtime projectionIds P,
      EndToEnd.CountedReachedRuns CountedCallerTests.addMaxOf.certified.program runtime
        projectionIds (Source.Model.prims.closeCalls P) id
        CountedCallerTests.addMaxOf.certified.function
        CountedCallerTests.addMaxOf.certified.declaration CountedCallerTests.addMaxOf.certified.code :=
  ⟨_, _, _, CountedCallerTests.addMaxOf.certified.refines_reached⟩

/-- info: [true, true, true, true, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [`ContractCountedTests.least, `ContractCountedTests.bump, `CountedCallerTests.leastPair,
      `CountedCallerTests.addMaxOf, `ContractCountedTests.leastOwned].map fun f =>
    env.contains (`CertiLean.Tactic ++ f ++ `certified.refines_reached)

end CertiLean.Tactic.ContractReachedTests
