/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import AArch64Float.Spec
public import CertiLeanFloat.Claims
public import CertiLeanFloat.Export
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof
import FloatLibHardware.Architectures

/-!
# AArch64 arithmetic through the floating-point bit API

The Clight model and the default AArch64 environment both round to nearest, ties to even,
and keep subnormal inputs and results. Their NaN payload rules differ. For every pair of
raw input words we compare the results after `toBits` canonicalizes NaNs. Thus every bit
of every other result matters, including the sign of zero. No claim concerns exception flags.
-/

@[expose] public section

namespace CertiLean.IEEE

open AArch64Float
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Source.Claim
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.HardwareFloat

/-- A floating-point operation returning a word and exception flags. -/
abbrev AArch64.BinaryOp (f : IEEEFloat.Format) :=
  IEEEFloat.Bits f → IEEEFloat.Bits f → IEEEFloat.Bits f × IEEEFloat.Flags

/-- AArch64 prefers the signaling NaN. Clight quiets the first NaN in operand order. -/
theorem AArch64.nan_priority :
    (Spec.fadd .binary32 .default 0x7fc00001 0x7f800002).1 = 0x7fc00002 ∧
      Concrete.FloatFormat.add (0x7fc00001 : UInt32) 0x7f800002 = 0x7fc00001 := by
  decide

/-- Invalid division with no NaN operand produces default NaNs of opposite sign. -/
theorem AArch64.invalid_quotient :
    (Spec.fdiv .binary64 .default 0 0).1 = 0x7ff8000000000000 ∧
      Concrete.FloatFormat.div (0 : UInt64) 0 = 0xfff8000000000000 := by
  decide

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Equal canonical words imply raw bit equality unless both outputs are NaNs. -/
  theorem canonical_eq_iff (x y : StoredWord) :
      Concrete.FloatFormat.canonical x = Concrete.FloatFormat.canonical y ↔
        x = y ∨ (Concrete.FloatFormat.isNaN x = true ∧ Concrete.FloatFormat.isNaN y = true) := by
    constructor
    · intro h
      have e : decode (ofNativeBits x) = decode (ofNativeBits y) :=
        (export_iff x (ofNativeBits y)).mp (h.trans (canonical_bits (ofNativeBits y)))
      cases hy : isNaN (ofNativeBits y) with
      | false => exact .inl (congrArg bits (eq_of_decode_eq e hy))
      | true =>
        have hx : isNaN (ofNativeBits x) = true := by
          rw [← decode_isNaN, e, decode_isNaN, hy]
        exact .inr ⟨(nan_bits (ofNativeBits x)).trans hx, (nan_bits (ofNativeBits y)).trans hy⟩
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · rw [Concrete.FloatFormat.canonical, Concrete.FloatFormat.canonical, hx, hy]
        rfl

  /-- Default AArch64 arithmetic preserves gradual underflow and rounds to nearest-even. -/
  private theorem aarch64_ops :
      OperationsAgree .beforeRounding true .nearest (aarch64Operations .nativeFormat .default) :=
    aarch64_agrees (fmt := .nativeFormat) (env := .default) (by decide) (by decide) rfl rfl rfl

  /-- FloatLib's agreement gives exactly the word observed through Lean's bit API. -/
  private theorem canonical_of_agrees
      {r : IEEEFloat.Bits (hardwareFormat .nativeFormat) × IEEEFloat.Flags}
      {op : Model.IEEERoundingMode → Model.IEEEOutcome .nativeFormat}
      (a : Agrees .beforeRounding .nearest r op) (z : ConfiguredBinary)
      (hz : (op .nearest).value = toModel z) :
      Concrete.FloatFormat.canonical (StoredWord.ofBitVec r.1) = canonical z := by
    let w := StoredWord.ofBitVec r.1
    have hn : Concrete.FloatFormat.isNaN w = isNaN z := by
      calc
        _ = isNaN (ofNativeBits w) := nan_bits (ofNativeBits w)
        _ = r.1.isNaN := (isNaN_toHardware (fmt := .nativeFormat) (by decide)
          (toModel (ofNativeBits w))).symm
        _ = _ := a.isNaN.trans (congrArg Model.isNaN hz)
    rw [← canonical_bits, Concrete.FloatFormat.canonical, Concrete.FloatFormat.canonical,
      hn, nan_bits]
    cases h : isNaN z with
    | true => rfl
    | false =>
      have hw := a.word (by rw [hz]; exact h)
      rw [hz] at hw
      rw [hw]
      rfl

  /-- Read the raw result of an AArch64 operation on the original operand words. -/
  def aarch64Bits (op : AArch64.BinaryOp .nativeFormat) (x y : ConfiguredBinary) : StoredWord :=
    StoredWord.ofBitVec (op (bits x).toBitVec (bits y).toBitVec).1

  /-- The Clight sum and `FADD` give the same bits after NaN canonicalization. -/
  theorem aarch64_add (x y : ConfiguredBinary) :
      Concrete.FloatFormat.canonical (Concrete.FloatFormat.add (bits x) (bits y)) =
        Concrete.FloatFormat.canonical (aarch64Bits (Spec.fadd .nativeFormat .default) x y) := by
    refine ((export_iff _ (x + y)).mpr ?_).trans
      (canonical_of_agrees (aarch64_ops.add (toModel x) (toModel y)) (x + y) ?_).symm
    · rw [Concrete.ConfiguredBinary.model_add, model_bits, model_bits, decode_add]
    · rw [Model.value_add, toModel_hAdd]
      rfl

  /-- The Clight difference and `FSUB` give the same bits after NaN canonicalization. -/
  theorem aarch64_sub (x y : ConfiguredBinary) :
      Concrete.FloatFormat.canonical (Concrete.FloatFormat.sub (bits x) (bits y)) =
        Concrete.FloatFormat.canonical (aarch64Bits (Spec.fsub .nativeFormat .default) x y) := by
    refine ((export_iff _ (x - y)).mpr ?_).trans
      (canonical_of_agrees (aarch64_ops.sub (toModel x) (toModel y)) (x - y) ?_).symm
    · rw [Concrete.ConfiguredBinary.model_sub, model_bits, model_bits, decode_sub]
    · rw [Model.value_sub, toModel_hSub]
      rfl

  /-- The Clight product and `FMUL` give the same bits after NaN canonicalization. -/
  theorem aarch64_mul (x y : ConfiguredBinary) :
      Concrete.FloatFormat.canonical (Concrete.FloatFormat.mul (bits x) (bits y)) =
        Concrete.FloatFormat.canonical (aarch64Bits (Spec.fmul .nativeFormat .default) x y) := by
    refine ((export_iff _ (x * y)).mpr ?_).trans
      (canonical_of_agrees (aarch64_ops.mul (toModel x) (toModel y)) (x * y) ?_).symm
    · rw [Concrete.ConfiguredBinary.model_mul, model_bits, model_bits, decode_mul]
    · rw [Model.value_mul, toModel_hMul]
      rfl

  /-- The Clight quotient and `FDIV` give the same bits after NaN canonicalization. -/
  theorem aarch64_div (x y : ConfiguredBinary) :
      Concrete.FloatFormat.canonical (Concrete.FloatFormat.div (bits x) (bits y)) =
        Concrete.FloatFormat.canonical (aarch64Bits (Spec.fdiv .nativeFormat .default) x y) := by
    refine ((export_iff _ (x / y)).mpr ?_).trans
      (canonical_of_agrees (aarch64_ops.div (toModel x) (toModel y)) (x / y) ?_).symm
    · rw [Concrete.ConfiguredBinary.model_div, model_bits, model_bits, decode_div]
    · rw [Model.value_div, toModel_hDiv]
      rfl

  /-- The observable `FSQRT` word agrees with FloatLib, including negative zero. -/
  theorem aarch64_sqrt (x : ConfiguredBinary) :
      Concrete.FloatFormat.canonical (StoredWord.ofBitVec
        (Spec.fsqrt .nativeFormat .default (bits x).toBitVec).1) = canonical (sqrt x) := by
    apply canonical_of_agrees (aarch64_ops.sqrt (toModel x))
    rw [Model.value_sqrt, toModel_sqrt]
    rfl

  /-- The observable `FMADD` word agrees with a single rounded FloatLib operation. -/
  theorem aarch64_fma (x y z : ConfiguredBinary) :
      Concrete.FloatFormat.canonical (StoredWord.ofBitVec (Spec.fmadd .nativeFormat .default
        (bits x).toBitVec (bits y).toBitVec (bits z).toBitVec).1) = canonical (fma x y z) := by
    have a := aarch64_ops.fma (toModel x) (toModel y) (toModel z)
    apply canonical_of_agrees (a.agrees (.inl rfl))
    rw [Model.value_fma, toModel_fma]
    rfl

  /-- Every Clight execution terminates. Observing the returned word through `toBits`
  gives the AArch64 result through the same API. Neither input is canonicalized. -/
  def AArch64Correct (p : Concrete.CheckedProgram) (r : Concrete.Runtime.Interface)
      (fn : Clight.Function) (op : AArch64.BinaryOp .nativeFormat) : Prop :=
    TotalCorrect (clightSystem p r fn) (clightCallInputs p r operands)
      (encodeOutputs (clightOutputs p r value value_injective) Concrete.FloatFormat.canonical)
      (fun a => Concrete.FloatFormat.canonical (aarch64Bits op a.1 a.2))

  variable {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident}

  /-- Retain the original execution and apply the word equality only to its result. -/
  private theorem aarch64_of {fn : Clight.Function}
      {f : ConfiguredBinary → ConfiguredBinary → ConfiguredBinary}
      {op : AArch64.BinaryOp .nativeFormat} (body : Arithmetic program runtime fn f)
      (rule : ∀ x y, Concrete.FloatFormat.canonical (resultBits x y (f x y)) =
        Concrete.FloatFormat.canonical (aarch64Bits op x y)) :
      AArch64Correct program runtime fn op :=
    ⟨fun a x h y run => ⟨_, body.1 a x h y run, rule a.1 a.2⟩, body.2⟩

  /-- The header addition terminates with the observable result of `FADD`. -/
  theorem total_aarch64_add (h : first ≠ second) :
      AArch64Correct program runtime (NativeFloatHeaderClight.add first second)
        (Spec.fadd .nativeFormat .default) :=
    aarch64_of (total_add h) fun x y => by rw [← add_bits, aarch64_add]

  /-- The header subtraction terminates with the observable result of `FSUB`. -/
  theorem total_aarch64_sub (h : first ≠ second) :
      AArch64Correct program runtime (NativeFloatHeaderClight.sub first second)
        (Spec.fsub .nativeFormat .default) :=
    aarch64_of (total_sub h) fun x y => by rw [← sub_bits, aarch64_sub]

  /-- The header multiplication terminates with the observable result of `FMUL`. -/
  theorem total_aarch64_mul (h : first ≠ second) :
      AArch64Correct program runtime (NativeFloatHeaderClight.mul first second)
        (Spec.fmul .nativeFormat .default) :=
    aarch64_of (total_mul h) fun x y => by rw [← mul_bits, aarch64_mul]

  /-- The header division terminates with the observable result of `FDIV`. -/
  theorem total_aarch64_div (h : first ≠ second) :
      AArch64Correct program runtime (NativeFloatHeaderClight.div first second)
        (Spec.fdiv .nativeFormat .default) :=
    aarch64_of (total_div h) fun x y => by rw [← div_bits, aarch64_div]
}

end CertiLean.IEEE
