/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ContractModule
import CertiLeanTest.Certify.DropsScalar

/-!
# Tests for the claims of the modules with checked drops at reached memories

Certify adds, beside the claim `f.certified.refines` of a module with checked drops whose function
has an object parameter, the theorem `f.certified.refines_reached`: `EndToEnd.CountedReachedRuns` at
the runtime map of the headed ghost of the caller's world and heap, the run of the function from
every memory reached from the initial memory of the program by emitted closure placements and
constructor objects (`EndToEnd.ClosureEntryReached`), where the memory invariant is derived under
that restriction of the construction histories, with the premise `countedBigArguments` of the claim
on its arguments, or with no premise on them when the body drops and passes to a call of the
module no parameter (`EndToEnd.bigArgumentsFree`, `EndToEnd.CountedReachedRuns.of_free`). The
example states it for `sumTo` of `CertiLeanTest.Certify.ContractModule`
(`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines`), whose body drops and passes no
parameter, so with no premise on its arguments. The last check: `sumTo` has the theorem, and `ordinalOf` of `CertiLeanTest.Certify.DropsScalar`,
whose parameter is a scalar and whose claim holds from the initial memory with no premise, has
none. This is an example; the theorem it applies holds for every program
(`EndToEnd.CountedReachedRuns.of_drops`, `EndToEnd.CountedReachedRuns.of_free`).
-/

namespace CertiLean.Tactic.DropsReachedTests

open CertiLean.Tactic.ContractModuleTests

/-- `refines_reached` of `sumTo` is the run from every reached memory in the model of its module,
from the arguments of its parameters that are not void, with no premise on them. -/
example :
    ∃ runtime,
      EndToEnd.CountedReachedRuns sumTo.certified.program runtime EndToEnd.dispatcherIds
        (Source.Model.prims.closeCalls
          (List.map EndToEnd.Closing.Input.declaration [sumTo.certified.input]))
        (CompCert.V318.Concrete.Runtime.nonvoidEntries sumTo.certified.declaration.params.toList)
        sumTo.certified.function sumTo.certified.declaration sumTo.certified.code :=
  ⟨_, sumTo.certified.refines_reached⟩

/-- info: [true, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [`ContractModuleTests.sumTo, `DropsScalarTests.ordinalOf].map fun f =>
    env.contains (`CertiLean.Tactic ++ f ++ `certified.refines_reached)

end CertiLean.Tactic.DropsReachedTests
