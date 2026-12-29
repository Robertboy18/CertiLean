/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.Counted

/-!
# Tests for the counted claims at reached memories

Certify adds, beside the counted claim `f.certified.refines` of a function with an object parameter,
the theorem `f.certified.refines_reached`: `EndToEnd.CountedReachedRuns` at the constant runtime map
of the dispatcher, from the arguments of the parameters that are not void: the run of the function
from every memory reached from the initial memory of the program by emitted closure placements
and constructor objects (`EndToEnd.ClosureEntryReached`), where the memory invariant is derived
under that restriction of the construction histories. The first examples state it for
`tripleSelf` (the single-function claim) and `callThenInc` (the module
claim) of `CertiLeanTest.Certify.Counted`. The next two show that the premise of the run is met:
the initial memory of the program of `tripleSelf` is reached, and so is the memory after the
emitted `lean_alloc_ctor` and `lean_ctor_set` of a one-field constructor object from it. The last
check: the three counted functions with an object parameter have the theorem, and `sideScalar`,
which certify does not take alone, has none. These are examples; the theorems they apply hold for
every program (`EndToEnd.CountedReachedRun.of_countedRun` and the `reachedRuns` corollaries).
-/

namespace CertiLean.Tactic.CountedReachedTests

open CertiLean.Tactic.CountedTests
open CertiLean.CompCert.V318.Concrete

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.instInhabited

#assert_axioms Fin.instInhabited.certified.refines Fin.instInhabited.certified.total

example : EndToEnd.CountedReachedRuns Fin.instInhabited.certified.program
    (fun _ _ => EndToEnd.dispatcher Fin.instInhabited.certified.program) EndToEnd.dispatcherIds
    (Source.Model.prims.closeCalls [Fin.instInhabited.certified.declaration])
    (Runtime.nonvoidEntries Fin.instInhabited.certified.declaration.params.toList)
    Fin.instInhabited.certified.function Fin.instInhabited.certified.declaration
    Fin.instInhabited.certified.code :=
  EndToEnd.ModuleCallRefinesAt.reachedRuns Fin.instInhabited.certified.refines

/-- `refines_reached` of `tripleSelf` is the run from every reached memory, in the model of the
counted claim `refines`. -/
example :
    EndToEnd.CountedReachedRuns tripleSelf.certified.program
      (fun _ _ => EndToEnd.dispatcher tripleSelf.certified.program) EndToEnd.dispatcherIds
      ((Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls [tripleSelf.certified.declaration])).withApplyClosure
        Source.Model.prims.applyClosure)
      (Runtime.nonvoidEntries tripleSelf.certified.declaration.params.toList)
      tripleSelf.certified.function tripleSelf.certified.declaration tripleSelf.certified.code :=
  tripleSelf.certified.refines_reached

/-- `refines_reached` of `callThenInc` is the run from every reached memory, in the model of its
module claim, over the declarations of `callThenInc` and its callee `sideScalar`. -/
example :
    EndToEnd.CountedReachedRuns callThenInc.certified.program
      (fun _ _ => EndToEnd.dispatcher callThenInc.certified.program) EndToEnd.dispatcherIds
      (Source.Model.prims.closeCallsAt
        (GlobalInfo.ofDecls
          ([callThenInc.certified.input,
              callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
            EndToEnd.Closing.Input.declaration))
        ([callThenInc.certified.input,
            callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
          EndToEnd.Closing.Input.declaration))
      (Runtime.nonvoidEntries callThenInc.certified.declaration.params.toList)
      callThenInc.certified.function callThenInc.certified.declaration callThenInc.certified.code :=
  callThenInc.certified.refines_reached

/-- The premise of `refines_reached` is met at the initial memory of the program of
`tripleSelf`: that memory, with the world of no statics of its closing input, is reached
(`ClosureEntryReached.initial`), at every code map. -/
example (code : Lean.Name → Value) :
    ∃ memory, Global.initialMemory tripleSelf.certified.program.input = some memory ∧
      ∃ allocation state,
        EndToEnd.ClosureEntryReached tripleSelf.certified.program code allocation state memory := by
  obtain ⟨memory, initialized, _, allocation, _, world⟩ :=
    EndToEnd.Closing.Input.emptyInitialWorld tripleSelf.certified.input
  exact ⟨memory, initialized, allocation, _, .initial initialized world⟩

/-- The constructor case of `ClosureEntryReached` is met: from the initial memory of the program
of `tripleSelf`, the memory of the emitted `lean_alloc_ctor(1, 1, 0)` and the store of the
tagged word of `3` in its field is reached, with the source state of the new object `some 3`
in the extended world, at every code map. -/
example (code : Lean.Name → Value) :
    ∃ (allocation : Runtime.BlockAllocation) (state : CertiLean.Runtime.State)
      (memory allocatedMemory : Memory.State),
      Global.initialMemory tripleSelf.certified.program.input = some memory ∧
      Runtime.ConstructorAllocationMemory memory allocatedMemory 1 1 0 0 ∧
      EndToEnd.ClosureEntryReached tripleSelf.certified.program code allocation.extend
        (state.allocateConstructor ⟨`Option.some, 1, 1, 0, 0⟩ [.tagged 3]).1
        (Runtime.storeObjectFields memory.nextBlock 0 [.long (Runtime.taggedWord 3)]
          allocatedMemory) := by
  obtain ⟨memory, initialized, _, allocation, _, world⟩ :=
    EndToEnd.Closing.Input.emptyInitialWorld tripleSelf.certified.input
  obtain ⟨allocatedMemory, allocated⟩ :=
    Runtime.ConstructorAllocationMemory.exists_transition memory 1 1 0 0
  refine ⟨allocation, _, memory, allocatedMemory, initialized, allocated,
    .construct (.initial initialized world)
      (by simp [CertiLean.CtorReady, CertiLean.RuntimeLimits.lean64]) rfl rfl ?_
      (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject])
      allocated⟩
  intro index sourceValue targetValue field target
  cases index with
  | zero =>
      cases field; cases target
      exact ⟨.tagged 3 (by decide), trivial⟩
  | succ => simp at field

/-- info: [true, true, true, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [`runExcept, `tripleSelf, `callThenInc, `sideScalar].map fun f =>
    env.contains (`CertiLean.Tactic.CountedTests ++ f ++ `certified.refines_reached)

end CertiLean.Tactic.CountedReachedTests
