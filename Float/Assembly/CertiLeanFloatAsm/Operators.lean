/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloat.Cross
import CertiLeanAsm.IEEE.Compare
import CertiLeanAsm.IEEE.Round

/-!
# FloatLib operations at the CompCert4Lean boundary

The `compCert` theorems give the arithmetic and comparison equations for every pair
of input words. The target uses its own floating-point operations. We obtain the
equations from CertiLean's translation proofs and the exact FloatLib word rules.
-/

namespace CertiLean.IEEE
open FloatLib.Floats
open CertiLean.CompCert.V318
open CompCert4Lean.Lib
open CertiLean.Translate (float single)
open CertiLean.Values (comparison)

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- The results of CompCert4Lean's operators on the translated operands. -/
  structure Equations (tr : StoredWord → Floats.nativeFloat) (x y : ConfiguredBinary) : Prop where
    /-- Addition with target NaN selection. -/
    add : Floats.NativeFloat.add (tr (bits x)) (tr (bits y)) = tr (resultBits x y (x + y))
    /-- Subtraction with target NaN selection. -/
    sub : Floats.NativeFloat.sub (tr (bits x)) (tr (bits y)) = tr (resultBits x y (x - y))
    /-- Multiplication with target NaN selection. -/
    mul : Floats.NativeFloat.mul (tr (bits x)) (tr (bits y)) = tr (resultBits x y (x * y))
    /-- Division with target NaN selection. -/
    div : Floats.NativeFloat.div (tr (bits x)) (tr (bits y)) = tr (resultBits x y (x / y))
    /-- Negation flips the sign without changing the payload. -/
    neg : Floats.NativeFloat.neg (tr (bits x)) = tr (bits (-x))
    /-- The six comparisons include the unordered case. -/
    cmp (c : Concrete.Scalar.Comparison) : Floats.NativeFloat.cmp (comparison c) (tr (bits x)) (tr (bits y)) =
      test c x y
}

namespace Binary32

/-- Translation preserves all the 32-bit equations at once, without a finiteness condition. -/
theorem compCert (x y : Binary32) : Equations single x y where
  add := (singleAdd _ _).symm.trans (congrArg single (add_bits x y))
  sub := (singleSub _ _).symm.trans (congrArg single (sub_bits x y))
  mul := (singleMul _ _).symm.trans (congrArg single (mul_bits x y))
  div := (singleDiv _ _).symm.trans (congrArg single (div_bits x y))
  neg := (singleNeg _).symm.trans (congrArg single (neg_bits x))
  cmp c := (singleCompare c _ _).trans (test_bits c x y)

end Binary32

namespace Binary64

/-- Translation preserves all the 64-bit equations at once, without a finiteness condition. -/
theorem compCert (x y : Binary64) : Equations float x y where
  add := (floatAdd _ _).symm.trans (congrArg float (add_bits x y))
  sub := (floatSub _ _).symm.trans (congrArg float (sub_bits x y))
  mul := (floatMul _ _).symm.trans (congrArg float (mul_bits x y))
  div := (floatDiv _ _).symm.trans (congrArg float (div_bits x y))
  neg := (floatNeg _).symm.trans (congrArg float (neg_bits x))
  cmp c := (floatCompare c _ _).trans (test_bits c x y)

end Binary64

/-- CompCert4Lean widens the entire single word according to the FloatLib and x86 rule. -/
theorem compCert_widen (x : Binary32) :
    Floats.Float.of_single (single (Binary32.bits x)) = float (widen x) :=
  (ofSingle _).symm.trans (congrArg float (widen_bits x))

/-- The reverse conversion includes overflow and every possible NaN payload. -/
theorem compCert_narrow (x : Binary64) :
    Floats.Float.to_single (float (Binary64.bits x)) = single (narrow x) :=
  (toSingle _).symm.trans (congrArg single (narrow_bits x))

end CertiLean.IEEE
