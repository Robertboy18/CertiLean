/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.StaticInitial
import CertiLeanTest.Certify.FilledCells
import CertiLeanTest.Certify.FilledConstants
import CertiLeanTest.Certify.BuiltArrays
import CertiLean.Tactic.Certify.Held.Statics
import CertiLean.Tactic.Certify.Built.ScalarArrays

/-! # Held memories at static objects, filled cells and wide scalar arrays -/

namespace CertiLeanTest.Certify.Held

open Lean CertiLean.EndToEnd CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

open StaticInitial in
/-- The initial memory of a module with a static closure, strings, arrays and constructors. -/
theorem statics : ∃ codes reserved allocation memory,
    HeapHeld .all codes True reserved allocation kinds.certified.static_plan.state memory ∧
    kinds.certified.static_plan.Built kinds.certified.input.program
      kinds.certified.input.programCertificate.surfaceUnit.items codes reserved allocation
      kinds.certified.static_plan.state memory := by
  obtain ⟨_, _, built⟩ := (kinds.certified.refines_initial_statics _ (.least _ _ _) _
    (codePointers_codePointerMap _ _ fun _ => .undefined)).1
  exact ⟨_, _, _, _, built.heapHeld .all True, built⟩

open FilledCells in
example := fun base runtime => (insert.certified.refines_built_cells base runtime :
  StaticFilledRuns _ _ _ _ insert.certified.initializer_plan _ _ insert.certified.once_units _ _ _ _
    (AfterCells.builtMemory _ _ _ _ _))

-- Instantiate the function claim with the tables and heap supplied by the initializers.
open FilledCells.insert in
example := fun value reserved world state memory
    (start : AfterCells.builtMemory (.filled false) certified.program [certified.input]
      certified.module_statics certified.cells value reserved world state memory) codes
    arguments caller entry result final =>
  BuiltRuns.afterCells (arguments := arguments) (state := caller) (entryState := entry)
    (result := result) (bodyState := final) (certified.refines_built _ (.least _ _ _) value start.1 codes)
    (Closing.tablesWarm_transport _ _ _ _ _)
    ((start.2 codes).restrictTo (by constructor <;> decide))

open StaticInitial in
/-- A wide scalar array with spare capacity next to the static objects. -/
theorem wide : ∃ codes reserved, ∃ (allocation : BlockAllocation) (memory later : Concrete.Memory.State),
    memory.PreservesExistingBlocks later ∧
    HeapHeld .all codes True reserved allocation.extend
      (kinds.certified.static_plan.state.allocate ⟨⟨.singleThreaded 1, 248, 8⟩,
        .scalarArray 8 1 2 [0, 1, 2, 3, 4, 5, 6, 7]⟩).1 later ∧
    later.load .int8Unsigned memory.nextBlock 31 = some (.int 7) := by
  obtain ⟨codes, reserved, allocation, memory, held, built⟩ := statics
  obtain ⟨later, kept, placed, -, read⟩ := held.exists_scalarArrayWithContents
    (bytes := [0, 1, 2, 3, 4, 5, 6, 7]) (elementBytes := 8) (size := 1) (capacity := 2)
    (by decide) rfl (by decide) (by decide)
  have bits : later.load .float64 memory.nextBlock 24 = some (.float 0x0706050403020100) :=
    Concrete.Memory.State.floatOfBytes read 0 (by decide)
  exact ⟨_, _, _, _, _, kept, placed, read 7 7 rfl⟩

-- A direct assignment followed by a once cell, and both kinds of static start.
run_meta do
  for reader in [``FilledConstants.withOnce, ``FilledConstants.withStatic,
      ``FilledConstants.withStaticOnce] do
    let info ← getConstInfo (reader ++ `certified.refines_built_cells)
    let body := CertiLean.Tactic.Certify.Answers.opened info.type
    unless body.getAppArgs.back?.any (·.isAppOf ``AfterCells.builtMemory) do
      throwError "missing held initializer result for {reader}"

open CertiLeanCertify in
run_meta do
  let env ← getEnv
  let placed := "StaticValues.PlacedAt caller"
  let pointed := "CodePointers program context codes"
  for (name, expected) in [
      (``BuiltArrays.headAt.certified.refines_built, #[]),
      (``FilledCells.insert.certified.refines_built, #["OnceStatics.Warm caller"]),
      (``StaticInitial.adders.certified.refines_built, #[placed, pointed]),
      (``StaticInitial.applied.certified.refines_built, #[placed, pointed, nestedClosuresPremise])] do
    let some form := claimForm? env (← getConstInfo name).type | throwError "unclassified {name}"
    unless form.premises == expected do throwError "wrong premises for {name}"
    unless (claimReport env name).1 == some expected do throwError "wrong report for {name}"
    unless form.covers .arrays && form.reached?.isNone do throwError "wrong domain for {name}"

#assert_axioms statics wide AfterCells.held_fromTie FilledCellRuns.builtMemory BuiltRuns.afterCells
  StaticFilledRuns.builtMemory BuiltMemory.restrictTo FilledCells.insert.certified.refines_built_cells
  StaticPlan.Built.heapHeld HeapHeld.exists_scalarArrayWithContents

end CertiLeanTest.Certify.Held
