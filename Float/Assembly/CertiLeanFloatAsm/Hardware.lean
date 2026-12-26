/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloatAsm.Operators
import CertiLeanHardware.Clight
import CertiLeanHardware.Compare
import CertiLeanHardware.Convert

/-!
# CompCert4Lean scalar operations and scalar SSE

For raw operands of either width, the four arithmetic operations, sign flip,
six comparisons and changes of precision agree with lean-hardware-float.
The comparison results and every bit of each result word are covered.
The value proofs leave the status flags unobserved.
-/

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.HardwareFloat (hardwareFormat)
open CompCert4Lean.Lib
open CertiLean.CompCert.V318
open CertiLean.Values (comparison)
open X86Float

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Bit-for-bit equality of the two target models in the default SSE environment. -/
  structure MatchesSSE (x y : Floats.nativeFloat) : Prop where
    /-- Addition keeps the selected NaN payload. -/
    add : (Floats.NativeFloat.add x y).bits =
      (Spec.add (hardwareFormat .nativeFormat) .nearestEven x.bits y.bits).1
    /-- Subtraction preserves operand order in NaN selection. -/
    sub : (Floats.NativeFloat.sub x y).bits =
      (Spec.sub (hardwareFormat .nativeFormat) .nearestEven x.bits y.bits).1
    /-- Multiplication includes invalid zero times infinity. -/
    mul : (Floats.NativeFloat.mul x y).bits =
      (Spec.mul (hardwareFormat .nativeFormat) .nearestEven x.bits y.bits).1
    /-- Division includes zero denominators and infinity divided by infinity. -/
    div : (Floats.NativeFloat.div x y).bits =
      (Spec.div (hardwareFormat .nativeFormat) .nearestEven x.bits y.bits).1
    /-- Sign flip preserves the fraction on all operands. -/
    neg : (Floats.NativeFloat.neg x).bits = IEEEFloat.Spec.neg .nativeFormat x.bits
    /-- All six comparisons agree, including on unordered inputs. -/
    cmp (c : Concrete.Scalar.Comparison) :
      Floats.NativeFloat.cmp (comparison c) x y = SSE.test (f := .nativeFormat) c x.bits y.bits

  /-- A bit-preserving translation carries the exact FloatLib equations to SSE. -/
  theorem Equations.toSSE {tr : StoredWord → Floats.nativeFloat} {x y : ConfiguredBinary}
      (h : Equations tr x y) (keep : ∀ w, (tr w).bits = w.toBitVec) :
      MatchesSSE (tr (bits x)) (tr (bits y)) where
    add := by rw [h.add, sse_add, keep, keep, keep]; rfl
    sub := by rw [h.sub, sse_sub, keep, keep, keep]; rfl
    mul := by rw [h.mul, sse_mul, keep, keep, keep]; rfl
    div := by rw [h.div, sse_div, keep, keep, keep]; rfl
    neg := by rw [h.neg, keep, keep]; exact (sse_neg _).symm
    cmp c := by rw [h.cmp, keep, keep]; exact (sse_test _ _ _).symm
}

/-- Every pair of CompCert4Lean singles agrees with scalar SSE. -/
theorem Binary32.matches_sse (x y : Floats.float32) : Binary32.MatchesSSE x y := by
  have h := (Binary32.compCert (ofBits32 (UInt32.ofBitVec x.bits))
    (ofBits32 (UInt32.ofBitVec y.bits))).toSSE (fun w => by rw [single_eq])
  rw [single_eq, single_eq] at h
  exact h

/-- Every pair of CompCert4Lean doubles agrees with scalar SSE. -/
theorem Binary64.matches_sse (x y : Floats.float) : Binary64.MatchesSSE x y := by
  have h := (Binary64.compCert (ofBits64 (UInt64.ofBitVec x.bits))
    (ofBits64 (UInt64.ofBitVec y.bits))).toSSE (fun w => by rw [float_eq])
  rw [float_eq, float_eq] at h
  exact h

/-- The two models widen every single-precision word identically, including signaling NaNs. -/
theorem widen_matches_sse (x : Floats.float32) :
    (Floats.Float.of_single x).bits =
      (Spec.convert .binary32 .binary64 .nearestEven x.bits).1 := by
  have h := compCert_widen (ofBits32 (UInt32.ofBitVec x.bits))
  rw [single_eq, float_eq] at h
  exact (congrArg Floats.float.bits h).trans (sse_widen (ofBits32 (UInt32.ofBitVec x.bits))).symm

/-- The two models agree at every binary64 input, including every rounding tie. -/
theorem narrow_matches_sse (x : Floats.float) :
    (Floats.Float.to_single x).bits =
      (Spec.convert .binary64 .binary32 .nearestEven x.bits).1 := by
  have h := compCert_narrow (ofBits64 (UInt64.ofBitVec x.bits))
  rw [float_eq, single_eq] at h
  exact (congrArg Floats.float32.bits h).trans (sse_narrow (ofBits64 (UInt64.ofBitVec x.bits))).symm

end CertiLean.IEEE
