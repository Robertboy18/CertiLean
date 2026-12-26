/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Rows.Float
import CertiLean.Tactic.Axioms
import CertiLean.Contract.Rows.FloatSingle

section

/-!
# Tests for the `double` functions of `lean.h`

* Every theorem of `Tactic.Header.Float` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`), on concrete arguments with the result evaluated by `decide`:
  `lean_float_add` on `1.0` and `2.0` returns `3.0`, `lean_float_div` on `1.0` and `0.0`
  returns `+Inf`, `lean_float_div` on `0.0` and `0.0` returns the x86-64 default NaN,
  `lean_float_decLt` on `1.0` and `2.0` returns `1`, `lean_uint32_to_float` on `3` returns `3.0`.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.Float

#assert_axioms prefix CertiLean.Tactic.Header.Float

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (FloatHeaderClight.add .one (.bit0 .one))
    [.float 0x3FF0000000000000, .float 0x4000000000000000] (.float 0x4008000000000000) := by
  have h : FloatFormat.add (0x3FF0000000000000 : Binary64.Word) 0x4000000000000000 =
      0x4008000000000000 := by decide
  exact h ▸ computes_add (by decide) _ _

example : Computes program runtime (FloatHeaderClight.div .one (.bit0 .one))
    [.float 0x3FF0000000000000, .float 0] (.float 0x7FF0000000000000) := by
  have h : FloatFormat.div (0x3FF0000000000000 : Binary64.Word) 0 = 0x7FF0000000000000 := by decide
  exact h ▸ computes_div (by decide) _ _

example : Computes program runtime (FloatHeaderClight.div .one (.bit0 .one))
    [.float 0, .float 0] (.float Binary64.defaultNaN) := by
  have h : FloatFormat.div (0 : Binary64.Word) 0 = Binary64.defaultNaN := by decide
  exact h ▸ computes_div (by decide) _ _

example : Computes program runtime (FloatHeaderClight.decLt .one (.bit0 .one))
    [.float 0x3FF0000000000000, .float 0x4000000000000000] (.int 1) := by
  have h : FloatFormat.less (0x3FF0000000000000 : Binary64.Word) 0x4000000000000000 =
      true := by decide
  have := computes_decLt (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide) 0x3FF0000000000000 0x4000000000000000
  rw [h] at this
  exact this

example : Computes program runtime (FloatHeaderClight.ofUInt32 .one) [.int 3]
    (.float 0x4008000000000000) := by
  have h : FloatFormat.ofWord .unsigned (3 : UInt32) =
      (0x4008000000000000 : Binary64.Word) := by decide
  exact h ▸ computes_ofUInt32 _

end

section

/-!
# Tests for the exact conversion of a `float` to `double`

* Every theorem of `Tactic.Header.FloatSingle` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* Every premise of the theorems holds on concrete values: `3.75f` (bits `0x40700000`, unpacked
  `15728640 * 2 ^ -22`) and `-300f` (bits `0xC3960000`, unpacked `-(9830400 * 2 ^ -15)`) are finite
  and not NaN, and the `double` bounds `128.` and `-129.` have the integral values `128` and `129`.
* On them the theorems give the comparisons that `lean_float32_to_int8` and
  `lean_float32_to_uint8` make: `3.75f < 128.` holds, `-129. < -300f` fails, and `0. <= -300f`
  fails; each agrees with the comparison evaluated directly by `decide`. `0. <= 0f` holds, and
  `-0f` and `+Inf` convert to `-0.` and `+Inf`. The signaling NaN `0x7F800001` and its `double`
  are NaNs, and `0. <= a` fails on it.
* For every `float` `w`, `w < 128.` and `-129. < w` in `double` are the comparisons in `binary32`
  of `w` with the canonical `binary32` floats `2 ^ 23 * 2 ^ -16` and `-(8454144 * 2 ^ -16)`; on
  `3.75f` and `-300f` they evaluate as above.
* The bound `-(2 ^ 31 + 1).` of `lean_float32_to_int32` has no `binary32` float of its value; its
  integral value still decides `-(2 ^ 31 + 1). < -(2 ^ 31)f` (holds) and
  `-(2 ^ 31 + 1). < -(2 ^ 31 + 2 ^ 8)f` (fails).
* A wrong integral value of a bound is rejected: `128.` does not have the integral value `127`.
* The transfers `toInt_ofSingle`, `floatToIntInRange_ofSingle` and `notEqual_ofSingle` (instances
  of `map_ofSingle`) on concrete `float`s: the truncation of `-300f` is `-300` (`toInt` sends only
  the infinities to its bounds), the range check of `3.75f` returns `3`, and `a != a` holds on the `double` of the
  signaling NaN `0x7F800001` and fails on that of `3.75f`, each also evaluated by `decide`.
-/

open Float.Model Float.Model.UnpackedFloat
open CertiLean.CompCert.V318.Concrete
open CertiLean.Tactic.Header.FloatOrder
open CertiLean.Tactic.Header.FloatSingle

#assert_axioms prefix CertiLean.Tactic.Header.FloatSingle

theorem threeQuarters_unpack :
    (Binary32.model 0x40700000).unpack = .finite .positive 15728640 (-22) (by decide) := rfl

theorem minusThreeHundred_unpack :
    (Binary32.model 0xC3960000).unpack = .finite .negative 9830400 (-15) (by decide) := rfl

theorem bound128_unpack :
    (Binary64.model 0x4060000000000000).unpack = .finite .positive (2 ^ 52) (-45) (by decide) := rfl

theorem boundMinus129_unpack :
    (Binary64.model 0xC060200000000000).unpack =
      .finite .negative (2 ^ 52 + 2 ^ 45) (-45) (by decide) := rfl

/-- The conversion of `3.75f` is the `double` `3.75`. -/
example : (Binary64.model (Binary64.ofSingle 0x40700000)).unpack =
    .finite .positive (15728640 <<< 29) (-51) (by decide) :=
  model_ofSingle (by decide) threeQuarters_unpack

example : Binary64.ofSingle 0x40700000 = 0x400E000000000000 := by decide

/-- `3.75f < 128.` -/
example : FloatFormat.less (Binary64.ofSingle 0x40700000) 0x4060000000000000 = true :=
  (less_ofSingle_iff (by decide) threeQuarters_unpack bound128_unpack (N := 128)
    (by decide +kernel)).mpr (by decide)

example : FloatFormat.less (Binary64.ofSingle 0x40700000) 0x4060000000000000 = true := by decide

/-- `-129. < -300f` fails. -/
example : FloatFormat.less 0xC060200000000000 (Binary64.ofSingle 0xC3960000) = false :=
  Bool.eq_false_iff.mpr fun h =>
    absurd ((neg_less_ofSingle_iff (by decide) minusThreeHundred_unpack boundMinus129_unpack
      (N := 129) (by decide +kernel)).mp h) (by decide)

example : FloatFormat.less 0xC060200000000000 (Binary64.ofSingle 0xC3960000) = false := by decide

/-- `128.` is the canonical `binary32` float `2 ^ 23 * 2 ^ -16`, and `-129.` is
`-(8454144 * 2 ^ -16)`. -/
theorem canonical128 : Canonical .binary32 (2 ^ 23) (-16) :=
  ⟨by decide, by decide, fun _ => by decide⟩

theorem value128 : scaled .binary64 (2 ^ 52) (-45) = scaled .binary64 (2 ^ 23) (-16) := by
  decide +kernel

theorem canonicalMinus129 : Canonical .binary32 8454144 (-16) :=
  ⟨by decide, by decide, fun _ => by decide⟩

theorem valueMinus129 :
    scaled .binary64 (2 ^ 52 + 2 ^ 45) (-45) = scaled .binary64 8454144 (-16) := by
  decide +kernel

/-- For every `float` `w`, `w < 128.` in `double` is `w < 128f` in `binary32`, and
`-129. < w` in `double` is `-129f < w` in `binary32`. -/
example (w : Word32.Word) : FloatFormat.less (Binary64.ofSingle w) 0x4060000000000000 =
    (Binary32.model w).unpack.lt (.finite .positive (2 ^ 23) (-16) (by decide)) :=
  less_ofSingle w bound128_unpack canonical128 value128

example (w : Word32.Word) : FloatFormat.less 0xC060200000000000 (Binary64.ofSingle w) =
    (UnpackedFloat.finite .negative 8454144 (-16) (by decide)).lt (Binary32.model w).unpack :=
  less_bound_ofSingle w boundMinus129_unpack canonicalMinus129 valueMinus129

/-- On `3.75f` and `-300f` these give `3.75f < 128.` and the failure of `-129. < -300f`. -/
example : FloatFormat.less (Binary64.ofSingle 0x40700000) 0x4060000000000000 = true :=
  (less_ofSingle (h' := by decide) _ bound128_unpack canonical128 value128).trans
    (by rw [threeQuarters_unpack]; decide)

example : FloatFormat.less 0xC060200000000000 (Binary64.ofSingle 0xC3960000) = false :=
  (less_bound_ofSingle (h' := by decide) _ boundMinus129_unpack canonicalMinus129
    valueMinus129).trans (by rw [minusThreeHundred_unpack]; decide)

/-- The comparison of `binary32` exponents `-16` and above carries over to `binary64`. -/
example : scaled .binary64 3 (-16) = scaled .binary32 3 (-16) *
    2 ^ (Format.binary32.minExponent - Format.binary64.minExponent).toNat :=
  scaled_binary64 (by decide)

example : compare (3 * 2 ^ 5) (4 * 2 ^ 5) = compare 3 4 := compare_mul_two_pow 3 4 5

/-- The bound `-(2 ^ 31 + 1).` of `lean_float32_to_int32` has no `binary32` float of its value,
but it has the integral value `-(2 ^ 31 + 1)`: `-(2 ^ 31 + 1). < -(2 ^ 31)f` holds and
`-(2 ^ 31 + 1). < -(2 ^ 31 + 2 ^ 8)f` fails (the next `float` below). -/
theorem boundMinus2147483649_unpack :
    (Binary64.model 0xC1E0000000200000).unpack =
      .finite .negative ((2 ^ 31 + 1) * 2 ^ 21) (-21) (by decide) := rfl

theorem valueMinus2147483649 :
    scaled .binary64 ((2 ^ 31 + 1) * 2 ^ 21) (-21) =
      2147483649 * 2 ^ (-Format.binary64.minExponent).toNat := by
  decide +kernel

example : FloatFormat.less 0xC1E0000000200000 (Binary64.ofSingle 0xCF000000) = true :=
  (neg_less_ofSingle_iff (by decide) (rfl : (Binary32.model 0xCF000000).unpack =
    .finite .negative 8388608 8 (by decide)) boundMinus2147483649_unpack
    valueMinus2147483649).mpr (by decide)

example : FloatFormat.less 0xC1E0000000200000 (Binary64.ofSingle 0xCF000001) = false :=
  Bool.eq_false_iff.mpr fun h =>
    absurd ((neg_less_ofSingle_iff (by decide) (rfl : (Binary32.model 0xCF000001).unpack =
      .finite .negative 8388609 8 (by decide)) boundMinus2147483649_unpack
      valueMinus2147483649).mp h) (by decide)

/-- `0. <= -300f` fails and `0. <= 0f` holds. -/
example : FloatFormat.lessEqual 0 (Binary64.ofSingle 0xC3960000) = false :=
  (lessEqual_zero_ofSingle _).trans (by rw [minusThreeHundred_unpack]; rfl)

example : FloatFormat.lessEqual 0 (Binary64.ofSingle 0) = true :=
  (lessEqual_zero_ofSingle _).trans rfl

/-- The signaling NaN `0x7F800001` is in the NaN mask: it unpacks to a NaN, its `double` is a
NaN, and `0. <= a` fails on it. -/
example : (Binary32.model 0x7F800001).unpack = .notANumber := model_nan32 (by decide)

example : (Binary64.model (Binary64.ofSingle 0x7F800001)).unpack = .notANumber :=
  model_ofSingle_nan (by decide)

example : FloatFormat.lessEqual 0 (Binary64.ofSingle 0x7F800001) = false :=
  (lessEqual_zero_ofSingle _).trans (by rw [model_nan32 (by decide)]; rfl)

example : (Binary64.model (0 ||| Binary64.exponentMask ||| 0 ||| Binary64.quietMask)).unpack =
    .notANumber :=
  model_nan64 0 0

/-- The `double` of `-0f` is `-0.`, and the `double` of `+Inf` (bits `0x7F800000`) is `+Inf`. -/
example : (Binary64.model (Binary64.ofSingle 0x80000000)).unpack = .zero .negative :=
  model_ofSingle_zero (by decide) rfl

example : (Binary64.model (Binary64.ofSingle 0x7F800000)).unpack = .infinity .positive :=
  model_ofSingle_infinity (by decide) rfl

/-- The bound `128.` has the integral value `128`, not `127`. -/
example : scaled .binary64 (2 ^ 52) (-45) ≠ 127 * 2 ^ (-Format.binary64.minExponent).toNat := by
  decide +kernel

/-- The truncation of the `double` of `-300f` (`toInt`, with the values `-128` and `127` of the
infinities) is that of `-300f`, `-300`. -/
example : (Binary64.model (Binary64.ofSingle 0xC3960000)).unpack.toInt (-128) 127 = -300 :=
  (toInt_ofSingle _ _ _).trans (by decide)

example : (Binary64.model (Binary64.ofSingle 0xC3960000)).unpack.toInt (-128) 127 = -300 := by
  decide

/-- The range check `[0, 2 ^ 32 - 1]` of the `double` of `3.75f` is that of `3.75f`, `3`. -/
example : floatToIntInRange 0 (2 ^ 32 - 1) (Binary64.model (Binary64.ofSingle 0x40700000)).unpack =
    some 3 :=
  (floatToIntInRange_ofSingle _ _ _).trans (by decide)

/-- `a != a` holds on the `double` of the signaling NaN `0x7F800001`, and fails on that of
`3.75f`. -/
example : FloatFormat.notEqual (Binary64.ofSingle 0x7F800001) (Binary64.ofSingle 0x7F800001) =
    true ∧
    FloatFormat.notEqual (Binary64.ofSingle 0x40700000) (Binary64.ofSingle 0x40700000) = false :=
  ⟨(notEqual_ofSingle _).trans (by decide), (notEqual_ofSingle _).trans (by decide)⟩

end
