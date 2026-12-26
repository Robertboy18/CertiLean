/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloatAsm.Operators
import CertiLeanAsm.IEEE.ToInt
import CertiLeanHardware.Integer

/-!
# Integer conversions in CompCert4Lean and scalar SSE

Each result follows from the translation of the Clight cast and the common
FloatLib word theorem. A conversion to an integer returns `none` for an invalid
operand or an out-of-range result. The two normalization certificates are
theorems in the pinned CompCert4Lean dependency.
-/

namespace CertiLean.IEEE

open CertiLean.CompCert.V318
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open CompCert4Lean.Lib
open CompCert4Lean.Cfrontend.Cop
open CertiLean.Translate (float single signedness int32 int64)
open CompCert4Lean.Flocq.IEEE754
open X86Float

attribute [local instance] Binary.binary32_normalize_certificate_proof
  Binary.binary64_normalize_certificate_proof

/-- Truncate a binary32 word to a signed or unsigned 32-bit integer when defined. -/
theorem single_to_int (g : Clight.Signedness) (x : Floats.float32) :
    cast_single_int (signedness g) x =
      (SSE.castWord UInt32 g (f := .binary32) x.bits).map int32 := by
  have h := singleToInt g (UInt32.ofBitVec x.bits)
  rw [single_eq] at h
  exact h.symm.trans (congrArg (Option.map int32) (Binary32.sse_to_word UInt32 g
    (ofBits32 (UInt32.ofBitVec x.bits))))

/-- Round any 32-bit integer to binary32 with the indicated signedness. -/
theorem int_to_single (g : Clight.Signedness) (w : UInt32) :
    (cast_int_single (signedness g) (int32 w)).bits =
      (Spec.ofInt .binary32 .nearestEven (integer g w)).1 := by
  rw [← intToSingle, single_eq]
  exact Binary32.sse_of_word g w

/-- Truncate a binary32 word to a signed or unsigned 64-bit integer when defined. -/
theorem single_to_long (g : Clight.Signedness) (x : Floats.float32) :
    cast_single_long (signedness g) x =
      (SSE.castWord UInt64 g (f := .binary32) x.bits).map int64 := by
  have h := singleToLong g (UInt32.ofBitVec x.bits)
  rw [single_eq] at h
  exact h.symm.trans (congrArg (Option.map int64) (Binary32.sse_to_word UInt64 g
    (ofBits32 (UInt32.ofBitVec x.bits))))

/-- Round any 64-bit integer to binary32 with the indicated signedness. -/
theorem long_to_single (g : Clight.Signedness) (w : UInt64) :
    (cast_long_single (signedness g) (int64 w)).bits =
      (Spec.ofInt .binary32 .nearestEven (integer g w)).1 := by
  rw [← longToSingle, single_eq]
  exact Binary32.sse_of_word g w

/-- Truncate a binary64 word to a signed or unsigned 32-bit integer when defined. -/
theorem float_to_int (g : Clight.Signedness) (x : Floats.float) :
    cast_float_int (signedness g) x =
      (SSE.castWord UInt32 g (f := .binary64) x.bits).map int32 := by
  have h := floatToInt g (UInt64.ofBitVec x.bits)
  rw [float_eq] at h
  exact h.symm.trans (congrArg (Option.map int32) (Binary64.sse_to_word UInt32 g
    (ofBits64 (UInt64.ofBitVec x.bits))))

/-- Round any 32-bit integer to binary64 with the indicated signedness. -/
theorem int_to_float (g : Clight.Signedness) (w : UInt32) :
    (cast_int_float (signedness g) (int32 w)).bits =
      (Spec.ofInt .binary64 .nearestEven (integer g w)).1 := by
  rw [← intToFloat, float_eq]
  exact Binary64.sse_of_word g w

/-- Truncate a binary64 word to a signed or unsigned 64-bit integer when defined. -/
theorem float_to_long (g : Clight.Signedness) (x : Floats.float) :
    cast_float_long (signedness g) x =
      (SSE.castWord UInt64 g (f := .binary64) x.bits).map int64 := by
  have h := floatToLong g (UInt64.ofBitVec x.bits)
  rw [float_eq] at h
  exact h.symm.trans (congrArg (Option.map int64) (Binary64.sse_to_word UInt64 g
    (ofBits64 (UInt64.ofBitVec x.bits))))

/-- Round any 64-bit integer to binary64 with the indicated signedness. -/
theorem long_to_float (g : Clight.Signedness) (w : UInt64) :
    (cast_long_float (signedness g) (int64 w)).bits =
      (Spec.ofInt .binary64 .nearestEven (integer g w)).1 := by
  rw [← longToFloat, float_eq]
  exact Binary64.sse_of_word g w

end CertiLean.IEEE
