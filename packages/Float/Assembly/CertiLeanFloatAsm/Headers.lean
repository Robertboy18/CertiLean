/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloatAsm.Standalone
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

/-!
# From the floating-point functions of lean.h to an x86-64 exit word

The two-argument entries accept arbitrary FloatLib words. Comparison results always
fit in the exit register. For arithmetic, the entry converts the output to a C
signed integer, so it needs the exact range check on that result. The theorems
apply to every successful compilation of the constructed program
(`CertiLeanFloatAsm.Compiled` has one).
-/

namespace CertiLean.IEEE

open CompCert.V318 CompCert.V318.Concrete EndToEnd Source.Claim EmitC
open EmitC.EntryPointClight
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange (Model)

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Pass the interchange words as scalar parameters without canonicalizing NaNs. -/
  def args (a : ConfiguredBinary × ConfiguredBinary) : List Runtime.Scalar :=
    [.nativeFloatBits (bits a.1), .nativeFloatBits (bits a.2)]

  /-- A total function with a floating-point result yields its checked integer exit code. -/
  theorem standalone {A : Type} {fn : Clight.Function}
      {enc : A → List Runtime.Scalar} {spec : A → StoredWord} {w : UInt32}
      (body : ∀ r, TotalCorrect (clightSystem (Standalone.program fn) r fn)
        (clightCallInputs (Standalone.program fn) r (fun a => (enc a).map scalarValue))
        (clightOutputs (Standalone.program fn) r value value_injective) spec)
      (a : A) (types : fn.parameters.map Prod.snd = (enc a).map scalarCType)
      (tested : returnsFloat fn.returnType = true)
      (defined : exitWord? (toModel (ofNativeBits (spec a))) = some w) :
      Exits (Standalone.call fn (enc a)) w :=
    Standalone.total (enc := enc) (res := Runtime.Scalar.nativeFloatBits)
      (inj := value_injective) (test := returnsFloat) body a types tested
      (fun f h => (wordCheck_iff f h (ofNativeBits (spec a)) w).mpr defined)

  /-- The four arithmetic bodies paired with their FloatLib functions. -/
  inductive ArithmeticHeader : Clight.Function →
      (ConfiguredBinary → ConfiguredBinary → ConfiguredBinary) → Prop where
    | add {i j} (h : i ≠ j) : ArithmeticHeader (NativeFloatHeaderClight.add i j) (· + ·)
    | sub {i j} (h : i ≠ j) : ArithmeticHeader (NativeFloatHeaderClight.sub i j) (· - ·)
    | mul {i j} (h : i ≠ j) : ArithmeticHeader (NativeFloatHeaderClight.mul i j) (· * ·)
    | div {i j} (h : i ≠ j) : ArithmeticHeader (NativeFloatHeaderClight.div i j) (· / ·)

  /-- The payload rule cannot alter a numerical result. A NaN input would force a NaN output. -/
  theorem ArithmeticHeader.number {fn f} (header : ArithmeticHeader fn f)
      (x y : ConfiguredBinary) (hz : isNaN (f x y) = false) :
      resultBits x y (f x y) = bits (f x y) := by
    have inputs : ¬ (isNaN x = true ∨ isNaN y = true) := by
      intro h
      change Model.isNaN (toModel x) = true ∨ Model.isNaN (toModel y) = true at h
      have bad : Model.isNaN (toModel (f x y)) = true := by
        cases header with
        | add =>
          rw [toModel_hAdd]
          exact Model.isNaN_add_of_isNaN h
        | sub =>
          rw [toModel_hSub]
          exact Model.isNaN_sub_of_isNaN h
        | mul =>
          rw [toModel_hMul]
          exact Model.isNaN_mul_of_isNaN h
        | div =>
          rw [toModel_hDiv]
          exact Model.isNaN_div_of_isNaN h
      exact Bool.noConfusion (hz.symm.trans bad)
    rw [resultBits, ite_eq_right (not_or.mp inputs).1, ite_eq_right (not_or.mp inputs).2, hz]
    rfl

  /-- Arithmetic exits with the truncation of the exact result when the C cast is defined. -/
  theorem arithmetic_exits {fn f} (header : ArithmeticHeader fn f) (x y : ConfiguredBinary)
      {w : UInt32}
      (defined : exitWord? (toModel (f x y)) = some w) :
      Exits (Standalone.call fn (args (x, y))) w := by
    refine standalone (enc := args) (spec := fun a => resultBits a.1 a.2 (f a.1 a.2))
      ?_ (x, y) ?_ ?_ ?_
    · intro r
      cases header with
      | add h => exact total_add h
      | sub h => exact total_sub h
      | mul h => exact total_mul h
      | div h => exact total_div h
    · cases header <;> rfl
    · cases header <;> rfl
    · have finite : (toModel (f x y)).isFinite = true := by
        by_contra h
        simp [exitWord?, checkedTrunc, h] at defined
      rw [header.number x y (Model.isNaN_eq_false_of_isFinite_eq_true _ finite)]
      exact defined

  /-- The three comparison bodies paired with the corresponding IEEE predicates. -/
  inductive ComparisonHeader : Clight.Function →
      (ConfiguredBinary → ConfiguredBinary → Bool) → Prop where
    | beq {i j} (h : i ≠ j) : ComparisonHeader (NativeFloatHeaderClight.beq i j) (· == ·)
    | lt {i j} (h : i ≠ j) :
        ComparisonHeader (NativeFloatHeaderClight.decLt i j) (fun x y => decide (x < y))
    | le {i j} (h : i ≠ j) :
        ComparisonHeader (NativeFloatHeaderClight.decLe i j) (fun x y => decide (x ≤ y))

  /-- Comparison entries exit with zero or one, including on unordered pairs. -/
  theorem comparison_exits {fn f} (header : ComparisonHeader fn f) (x y : ConfiguredBinary) :
      Exits (Standalone.call fn (args (x, y))) (f x y).toUInt8.toUInt32 := by
    refine Standalone.total (enc := args) (res := fun b : Bool => .uint8 b.toUInt8)
      (inj := boolValue_injective) (spec := fun a => f a.1 a.2) (test := Computes.isInt)
      ?_ (x, y) ?_ ?_ (fun _ h => Computes.wordCheck_of_isInt h rfl)
    · intro r
      cases header with
      | beq h => exact total_beq h
      | lt h => exact total_lt h
      | le h => exact total_le h
    · cases header <;> rfl
    · cases header <;> rfl

  /-- Negation uses a bitwise sign flip before the entry casts the result. -/
  theorem neg_exits (i : Clight.Ident) (x : ConfiguredBinary) {w : UInt32}
      (defined : exitWord? (toModel (-x)) = some w) :
      Exits (Standalone.call (NativeFloatHeaderClight.negate i) [.nativeFloatBits (bits x)]) w :=
    standalone (enc := fun a => [.nativeFloatBits (bits a)]) (spec := fun a => bits (-a))
      (fun _ => total_neg) x rfl rfl defined
}

/-- The double-precision return of a widening conversion gives its checked exit code. -/
theorem widen_exits (i : Clight.Ident) (x : Binary32) {w : UInt32}
    (defined : exitWord? (toModel (ofBits64 (widen x))) = some w) :
    Exits (Standalone.call (FloatHeaderClight.ofFloat32 i) [.float32Bits (Binary32.bits x)]) w :=
  Binary64.standalone (enc := fun a => [.float32Bits (Binary32.bits a)]) (spec := widen)
    (fun _ => total_widen) x rfl rfl defined

/-- For narrowing, the entry truncates after rounding to single precision. -/
theorem narrow_exits (i : Clight.Ident) (x : Binary64) {w : UInt32}
    (defined : exitWord? (toModel (ofBits32 (narrow x))) = some w) :
    Exits (Standalone.call (FloatHeaderClight.toFloat32 i) [.floatBits (Binary64.bits x)]) w :=
  Binary32.standalone (enc := fun a => [.floatBits (Binary64.bits a)]) (spec := narrow)
    (fun _ => total_narrow) x rfl rfl defined

end CertiLean.IEEE
