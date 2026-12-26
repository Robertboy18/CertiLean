/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted.Initial
import CertiLean.EndToEnd.Closing.Counted.ReachedInitial
import CertiLeanTest.Certify.ContractModule.SelfCalls

/-!
# A claim at reached memories from the initial memory

`EndToEnd.CountedReachedRuns.initialRuns` gives every claim at reached memories
(`EndToEnd.CountedReachedRuns`) from the initial memory of the program, with the reached fact
proved (`EndToEnd.ClosureEntryReached.initial`). The theorem is one proof for every program and
family of runs; `sumTo`, certified on the contract module route with checked drops, whose claim
`sumTo.certified.refines_reached` is such a family, is one example: its run from the initial memory
of its program, at the initial world of its closing input (`Closing.Input.emptyInitialWorld`).
-/

namespace CertiLeanTest.Certify.CountedReachedInitial

open CertiLean
open CertiLean.EndToEnd
open CertiLean.Tactic.ContractModuleTests

/-- The claim of `sumTo` at reached memories, from the initial memory of its program. -/
theorem sumTo_initialRuns :
    type_of% (sumTo.certified.refines_reached.initialRuns
      (Closing.Input.emptyInitialWorld sumTo.certified.input)) :=
  sumTo.certified.refines_reached.initialRuns (Closing.Input.emptyInitialWorld sumTo.certified.input)

/-- It is the run from the initial memory in the model of the module of `sumTo`, from the
arguments of its parameters that are not void, with no premise on the memory. -/
example :
    ∃ runtime,
      CountedReachedInitialRuns sumTo.certified.program runtime dispatcherIds
        (Source.Model.prims.closeCalls
          (List.map Closing.Input.declaration [sumTo.certified.input]))
        (CompCert.V318.Concrete.Runtime.nonvoidEntries sumTo.certified.declaration.params.toList)
        sumTo.certified.function sumTo.certified.declaration sumTo.certified.code :=
  ⟨_, sumTo_initialRuns⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sumTo_initialRuns

end CertiLeanTest.Certify.CountedReachedInitial
