/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import AArch64Float.Spec
public import CertiLeanFloat.Clight
import AArch64Float.Theory.Compare
import IEEEFloat.Core.LeanFloatCompare

/-!
# AArch64 comparison and negation in the Clight model

`FCMP` puts a four-way comparison into the NZCV condition flags. We read those bits
for all six C comparisons. In particular the unordered code `0011` makes every ordered
predicate false. The Boolean results ignore floating-point exception flags.
The three header comparisons and `FNEG` also have total-correctness theorems.
-/

@[expose] public section

namespace CertiLean.IEEE

open AArch64Float
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Source.Claim
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary

namespace AArch64

/-- Decode the EQ, NE, MI, LS, GT and GE conditions after a floating-point comparison. -/
def condition (c : Concrete.Scalar.Comparison) (nzcv : BitVec 4) : Bool :=
  let n := nzcv.getLsbD 3
  let z := nzcv.getLsbD 2
  let carry := nzcv.getLsbD 1
  let v := nzcv.getLsbD 0
  match c with
  | .equal => z
  | .notEqual => !z
  | .less => n
  | .lessEqual => !carry || z
  | .greater => !z && (n == v)
  | .greaterEqual => n == v

/-- A single `FCMP` supplies the condition flags for each of the C predicates. -/
def test {f : IEEEFloat.Format} (env : Env) (c : Concrete.Scalar.Comparison)
    (a b : IEEEFloat.Bits f) : Bool :=
  condition c (Spec.fcmp f env a b).1

/-- Decoding the flags implements the IEEE predicates even when an operand is a NaN. -/
theorem test_eq {f : IEEEFloat.Format} [f.IsWF] (env : Env) (c : Concrete.Scalar.Comparison)
    (a b : IEEEFloat.Bits f) :
    test env c a b = match c with
      | .equal => (Spec.eq f env a b).1
      | .notEqual => !(Spec.eq f env a b).1
      | .less => (Spec.lt f env a b).1
      | .lessEqual => (Spec.le f env a b).1
      | .greater => (Spec.lt f env b a).1
      | .greaterEqual => (Spec.le f env b a).1 := by
  rw [test, fcmp_eq]
  cases c <;>
    simp only [eq_eq, lt_eq, le_eq, IEEEFloat.Spec.cmp_swap (unpacked env a)] <;>
    cases IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) <;> rfl

end AArch64

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- With gradual underflow, all six predicates give the FloatLib answer on raw words. -/
  theorem aarch64_test (c : Concrete.Scalar.Comparison) (x y : ConfiguredBinary) :
      AArch64.test (f := .nativeFormat) .default c (bits x).toBitVec (bits y).toBitVec =
        test c x y := by
    have eq := IEEEFloat.Core.ofNativeBits_beq (P := aarch64Policy .default) rfl
    have lt := IEEEFloat.Core.ofNativeBits_lt (P := aarch64Policy .default) rfl
    have le := IEEEFloat.Core.ofNativeBits_le (P := aarch64Policy .default) rfl
    refine (AArch64.test_eq (f := .nativeFormat) .default c
      (bits x).toBitVec (bits y).toBitVec).trans ?_
    cases c with
    | equal => exact (eq _ _).trans (decode_beq x y)
    | notEqual =>
      exact congrArg (!·) ((eq (bits x).toBitVec (bits y).toBitVec).trans (decode_beq x y))
    | less => exact (lt _ _).trans (decode_lt x y)
    | lessEqual => exact (le _ _).trans (decode_le x y)
    | greater => exact (lt _ _).trans (decode_lt y x)
    | greaterEqual => exact (le _ _).trans (decode_le y x)

  /-- The Clight operator agrees with the default AArch64 comparison at every bit pattern. -/
  theorem aarch64_compare (c : Concrete.Scalar.Comparison) (x y : StoredWord) :
      Concrete.Scalar.compareFloat c x y =
        AArch64.test (f := .nativeFormat) .default c x.toBitVec y.toBitVec :=
    (test_bits c (ofNativeBits x) (ofNativeBits y)).trans
      (aarch64_test c (ofNativeBits x) (ofNativeBits y)).symm

  /-- Negation flips only the sign. In particular it preserves a signaling NaN payload. -/
  theorem aarch64_neg (x : ConfiguredBinary) :
      Spec.fneg .nativeFormat (bits x).toBitVec = (bits (-x)).toBitVec :=
    congrArg StoredWord.toBitVec (neg_bits x)

  variable {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident}

  /-- Every execution of the equality body returns the Z bit of `FCMP`. -/
  theorem total_aarch64_beq (h : first ≠ second) :
      Comparison program runtime (NativeFloatHeaderClight.beq first second)
        (fun x y => AArch64.test (f := .nativeFormat) .default .equal
          (bits x).toBitVec (bits y).toBitVec) := by
    simp only [aarch64_test]
    exact total_beq h

  /-- Every execution of the strict comparison returns the N bit of `FCMP`. -/
  theorem total_aarch64_lt (h : first ≠ second) :
      Comparison program runtime (NativeFloatHeaderClight.decLt first second)
        (fun x y => AArch64.test (f := .nativeFormat) .default .less
          (bits x).toBitVec (bits y).toBitVec) := by
    simp only [aarch64_test]
    exact total_lt h

  /-- The non-strict comparison body returns the LS condition after `FCMP`. -/
  theorem total_aarch64_le (h : first ≠ second) :
      Comparison program runtime (NativeFloatHeaderClight.decLe first second)
        (fun x y => AArch64.test (f := .nativeFormat) .default .lessEqual
          (bits x).toBitVec (bits y).toBitVec) := by
    simp only [aarch64_test]
    exact total_le h

  /-- Every execution of the negation body returns the exact `FNEG` word. -/
  theorem total_aarch64_neg :
      TotalCorrect (clightSystem program runtime (NativeFloatHeaderClight.negate first))
        (clightCallInputs program runtime (fun x => [value (bits x)]))
        (clightOutputs program runtime value value_injective)
        (fun x => StoredWord.ofBitVec (Spec.fneg .nativeFormat (bits x).toBitVec)) := by
    simp only [aarch64_neg]
    exact total_neg
}

end CertiLean.IEEE
