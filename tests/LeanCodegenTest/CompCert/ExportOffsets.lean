/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExportOffsets

/-!
# The offset condition of the Rocq export

`Clight.ProgramInput.OffsetsInRange` is the Lean statement of the bridge's `program_in_range`,
which `RocqExport.program?_offsetsInRange` proves of every exported program, and
`Clight.ProgramInput.offsetsInRange` decides it. These examples check the boundary values: the
offsets `0` and `2^64 - 1` are in range, the offsets `-1` and `2^64` are not, and a function
definition has no initializer.
-/

namespace LeanCodegenTest.CompCert.ExportOffsets

open LeanCodegen.CompCert.V318

/-- A program whose only definition is a variable initialized with `&x + offset`. -/
def withOffset (offset : Int) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(.one, .variable
      { info := .void, initializers := [.int32 0, .addressOf .one offset], readonly := true,
        volatile := false })]
  publicNames := []
  main := .one

/-- A program whose only definition is a function. -/
def functionOnly : Clight.ProgramInput where
  compositeTypes := []
  definitions := [(.one, .function (.external .malloc [] .void Clight.defaultCallingConvention))]
  publicNames := []
  main := .one

example : (withOffset 0).offsetsInRange = true := by decide
example : (withOffset (2 ^ 64 - 1)).offsetsInRange = true := by decide
example : (withOffset (2 ^ 64)).offsetsInRange = false := by decide
example : (withOffset (-1)).offsetsInRange = false := by decide
example : functionOnly.offsetsInRange = true := by decide

example : (withOffset 16).OffsetsInRange :=
  (Clight.ProgramInput.offsetsInRange_eq_true_iff _).mp (by decide)

example : ¬ (withOffset (2 ^ 64)).OffsetsInRange := fun inRange =>
  absurd ((Clight.ProgramInput.offsetsInRange_eq_true_iff _).mpr inRange) (by decide)

/-!
The statements of the retired `InitData.offsetInRange_int8`, `_int16`, `_int32`, `_int64` and
`_space`, which the `simp` lemma `InitData.offsetInRange_of_ne_addressOf` proves.
-/

example (bits : UInt32) : (Clight.InitData.int8 bits).OffsetInRange := by simp
example (bits : UInt32) : (Clight.InitData.int16 bits).OffsetInRange := by simp
example (bits : UInt32) : (Clight.InitData.int32 bits).OffsetInRange := by simp
example (bits : UInt64) : (Clight.InitData.int64 bits).OffsetInRange := by simp
example (bytes : Int) : (Clight.InitData.space bytes).OffsetInRange := by simp

end LeanCodegenTest.CompCert.ExportOffsets
