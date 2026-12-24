import Std

/-! Independent proofs for the Comparator challenge. These only use Lean's
standard library. The solutions import CertiLean and never import this file. -/

open Std.Iterators Std.PRange

/-- Unsigned range iteration stops on wraparound to zero. -/
private theorem stepUnsigned (x : USize) :
    UpwardEnumerable.succ? x = if x + 1 = 0 then none else some (x + 1) := by rfl

/-- Signed range iteration stops on wraparound to the most negative word. -/
private theorem stepSigned (x : ISize) :
    UpwardEnumerable.succ? x = if x + 1 = ISize.minValue then none else some (x + 1) := by rfl

/-- Check word comparisons and conversions at both possible platform widths. -/
local macro "checkWord" : tactic => `(tactic| (
  simp only [USize.lt_iff_toBitVec_lt, USize.le_iff_toBitVec_le,
    ISize.lt_iff_toBitVec_slt, ISize.le_iff_toBitVec_sle,
    ← USize.toBitVec_inj, USize.toBitVec_neg, USize.toBitVec_ofNat, USize.toBitVec_add,
    ← ISize.toBitVec_inj, ISize.toBitVec_add, ISize.toBitVec_neg, ISize.toBitVec_ofNat,
    ISize.toBitVec_minValue, ISize.toBitVec_maxValue, ← Int8.toBitVec_inj,
    ← Int16.toBitVec_inj, ← Int32.toBitVec_inj, ← Int64.toBitVec_inj,
    Int8.toBitVec_toISize, Int16.toBitVec_toISize, Int32.toBitVec_toISize, Int64.toBitVec_toISize,
    ISize.toBitVec_toInt8, ISize.toBitVec_toInt16, ISize.toBitVec_toInt32, ISize.toBitVec_toInt64]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide +kernel))

/-- Follow the standard range iterator one step at a time. Each branch
condition must hold at both widths, including the final overflow test. -/
local macro "checkRange" : tactic => `(tactic| (
  repeat'
    first
    | simp only [Std.Rii.size, Std.Rxi.HasSize.size, Least?.least?, ISize.toInt_minValue]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide +kernel
    | rw [Std.Rio.toList_eq_match_rco]
      simp only [Least?.least?]
    | first
      | rw [Std.Rci.toList_eq_toList_roi, Std.Roi.toList_eq_match_rci]
      | rw [Std.Rco.toList_eq_ite_rco]
      | rw [Std.Rcc.toList_eq_ite_roc]
      | rw [Std.Roc.toList_eq_match_rcc]
      simp (disch := first | checkWord | fail) only
        [stepSigned, stepUnsigned, ↓ ite_eq_left, ↓ ite_eq_right, List.cons.injEq]
      try constructor
    | exact True.intro
    | rfl
    | checkWord))

/-- Prefer short reductions and closed library equations. Enumerate the
range only when it cannot be reduced directly. -/
local macro "reference_proof" : tactic => `(tactic| (
  first
  | (simp; done)
  | (rw [Std.Rii.length_toList]; decide +kernel)
  | decide +kernel
  | (cbv; done)
  | checkWord
  | checkRange))
