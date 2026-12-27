/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Clight
public import CertiLeanHardware.Exact

/-!
# The Clight bodies and x86 SSE give identical words

These are total-correctness theorems for the four binary operations of each width.
Their specifications are the model of scalar SSE with round-to-nearest-even, masked
exceptions, gradual underflow and no input flushing. The result includes the sign
of zero and every bit of a NaN. Clight observes only the value.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.HardwareFloat
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Source.Claim
open X86Float

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- The C result rule implements SSE's payload choice, including invalid operations. -/
  theorem resultBits_sse (x y z : ConfiguredBinary) :
      (resultBits x y z).toBitVec = SSE.binary (toModel x) (toModel y) (toModel z) := by
    unfold resultBits SSE.binary
    change (if isNaN x then _ else _ : StoredWord).toBitVec =
      if isNaN x then _ else if isNaN y then _ else if isNaN z then _ else _
    cases isNaN x with
    | true => rfl
    | false =>
      cases isNaN y with
      | true => rfl
      | false => cases isNaN z <;> rfl

  /-- Scalar SSE in the same format as the input words. -/
  abbrev SSEOp :=
    let b := IEEEFloat.Bits (hardwareFormat .nativeFormat)
    b → b → b × IEEEFloat.Flags

  /-- Read the result of an SSE operation as a C scalar. -/
  def sseBits (op : SSEOp) (x y : ConfiguredBinary) : StoredWord :=
    StoredWord.ofBitVec (op (bits x).toBitVec (bits y).toBitVec).1

  /-- Recover the entire word when an SSE operation agrees with FloatLib's arithmetic
  and x86's NaN rule. The inputs are the original C arguments, with no normalization. -/
  private theorem exact_sse (x y z : ConfiguredBinary) (op : SSEOp)
      (h : (op (toHardware (toModel x)) (toHardware (toModel y))).1 =
        SSE.binary (toModel x) (toModel y) (toModel z)) :
      resultBits x y z = sseBits op x y :=
    StoredWord.toBitVec_inj.mp ((resultBits_sse x y z).trans h.symm)

  /-- The FloatLib sum with the C payload rule is the exact SSE result. -/
  theorem sse_add (x y : ConfiguredBinary) :
      resultBits x y (x + y) =
        sseBits (Spec.add (hardwareFormat .nativeFormat) .nearestEven) x y := by
    apply exact_sse
    rw [toModel_hAdd]
    exact SSE.add (fmt := .nativeFormat) (m := .nearest) (rm := .nearestEven)
      (by decide) (by decide) rfl _ _

  /-- The FloatLib difference with the C payload rule is the exact SSE result. -/
  theorem sse_sub (x y : ConfiguredBinary) :
      resultBits x y (x - y) =
        sseBits (Spec.sub (hardwareFormat .nativeFormat) .nearestEven) x y := by
    apply exact_sse
    rw [toModel_hSub]
    exact SSE.sub (fmt := .nativeFormat) (m := .nearest) (rm := .nearestEven)
      (by decide) (by decide) rfl _ _

  /-- The FloatLib product with the C payload rule is the exact SSE result. -/
  theorem sse_mul (x y : ConfiguredBinary) :
      resultBits x y (x * y) =
        sseBits (Spec.mul (hardwareFormat .nativeFormat) .nearestEven) x y := by
    apply exact_sse
    rw [toModel_hMul]
    exact SSE.mul (fmt := .nativeFormat) (m := .nearest) (rm := .nearestEven)
      (by decide) (by decide) rfl _ _

  /-- The FloatLib quotient with the C payload rule is the exact SSE result. -/
  theorem sse_div (x y : ConfiguredBinary) :
      resultBits x y (x / y) =
        sseBits (Spec.div (hardwareFormat .nativeFormat) .nearestEven) x y := by
    apply exact_sse
    rw [toModel_hDiv]
    exact SSE.div (fmt := .nativeFormat) (m := .nearest) (rm := .nearestEven)
      (by decide) (by decide) rfl _ _

  /-- The same call inputs and all-executions judgment, with SSE as the specification. -/
  def SSECorrect (p : Concrete.CheckedProgram) (r : Concrete.Runtime.Interface)
      (fn : Clight.Function) (op : SSEOp) : Prop :=
    TotalCorrect (clightSystem p r fn) (clightCallInputs p r operands)
      (clightOutputs p r value value_injective) (fun a => sseBits op a.1 a.2)

  variable {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident}

  /-- Replacement of the specified word leaves the program and termination unchanged. -/
  private theorem sse_of {fn : Clight.Function} {f : ConfiguredBinary → ConfiguredBinary → ConfiguredBinary}
      {op : SSEOp} (body : Arithmetic program runtime fn f)
      (rule : ∀ x y, resultBits x y (f x y) = sseBits op x y) :
      SSECorrect program runtime fn op := by
    unfold Arithmetic at body
    simp only [rule] at body
    exact body

  /-- The addition body terminates with exactly the word specified by SSE. -/
  theorem total_sse_add (h : first ≠ second) :
      SSECorrect program runtime (NativeFloatHeaderClight.add first second)
        (Spec.add (hardwareFormat .nativeFormat) .nearestEven) :=
    sse_of (total_add h) sse_add

  /-- The subtraction body terminates with exactly the word specified by SSE. -/
  theorem total_sse_sub (h : first ≠ second) :
      SSECorrect program runtime (NativeFloatHeaderClight.sub first second)
        (Spec.sub (hardwareFormat .nativeFormat) .nearestEven) :=
    sse_of (total_sub h) sse_sub

  /-- The multiplication body terminates with exactly the word specified by SSE. -/
  theorem total_sse_mul (h : first ≠ second) :
      SSECorrect program runtime (NativeFloatHeaderClight.mul first second)
        (Spec.mul (hardwareFormat .nativeFormat) .nearestEven) :=
    sse_of (total_mul h) sse_mul

  /-- The division body terminates with exactly the word specified by SSE. -/
  theorem total_sse_div (h : first ≠ second) :
      SSECorrect program runtime (NativeFloatHeaderClight.div first second)
        (Spec.div (hardwareFormat .nativeFormat) .nearestEven) :=
    sse_of (total_div h) sse_div
}

end CertiLean.IEEE
