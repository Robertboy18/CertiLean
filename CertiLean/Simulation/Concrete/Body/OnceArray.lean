/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.OnceMark
import CertiLean.Runtime.Contract.ArrayEmpty
import CertiLean.Runtime.Concrete.Alloc

/-! # Boundary of the constructor-only persistence walk

A freshly allocated array cannot use the constructor rule, even when empty.
This is a limitation of the current target relation. Lean's runtime handles
arrays separately. The obstruction also applies to counted array children
on the worklist of a larger object.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Claim (ArrayFields arrayAllocationMemory_exists)

/-- A counted array has neither a zero count nor a constructor tag. -/
theorem noMarkOfArrayFields {input : Clight.ProgramInput} {memory marked : Memory.State}
    {block : Block} {rest : List Value} {rc : UInt32} {size capacity : Nat} (fields : ArrayFields memory block size capacity)
    (count : memory.load .int32 block 0 = some (.int rc)) (nonzero : rc ≠ 0) :
    ¬ MarkPersistentMemoryRun input (.pointer block Offset.zero :: rest) memory [] marked := by
  intro run
  obtain ⟨carrier, header⟩ := fields.1
  cases run with
  | tail step _ =>
    cases step with
    | persistent zero =>
      rw [count] at zero
      exact nonzero (Value.int.inj (Option.some.inj zero))
    | mark _ _ _ loaded tag _ _ _ =>
      rw [header] at loaded
      rw [← Value.int.inj (Option.some.inj loaded), extractBitfield_setHeaderTagOther
          _ _ _ (by decide)] at tag
      exact (by decide : ¬ (UInt32.ofNat LeanHeader.constants.arrayTag).toNat < 244) tag

/-- Every successful empty array allocation is a fresh counted array, for any capacity. -/
theorem Contract.ArrayEmptyAllocates.noMark {input : Clight.ProgramInput}
    {memory finalMemory marked : Memory.State} {arguments : List Value} {result : Value}
    (alloc : Contract.ArrayEmptyAllocates arguments memory result finalMemory) :
    ¬ MarkPersistentMemoryRun input [result] finalMemory [] marked := by
  obtain ⟨capacity, _, _, fits, allocated, rfl⟩ := alloc
  obtain ⟨_, allocEq, fields, count, _, _⟩ := arrayAllocationMemory_exists memory fits
  rw [allocated] at allocEq
  cases allocEq
  exact noMarkOfArrayFields fields count (by decide)

end CertiLean.CompCert.V318.Concrete.Runtime
