/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Words
public import CertiLean.Simulation.Concrete.Call.Rows

/-!
# The floating-point bodies of `lean.h` compute FloatLib operations

Each claim quantifies over the whole Clight program, the runtime, every pair of
binary32 or binary64 words, every initial memory and every call continuation.
`TotalCorrect` includes termination of every execution. Arithmetic returns the exact
word with the pinned x86-64 NaN rule. Comparisons return the zero-extended Boolean.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Source.Claim
open CertiLean.CompCert.V318.Concrete (CheckedProgram FloatFormat)
open CertiLean.CompCert.V318.Concrete.Runtime.Header (rowValue)
open CertiLean.Runtime.Header.Inline (Computes)

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Preserve all bits when passing a word as a Clight scalar. -/
  def value (x : StoredWord) : Concrete.Value := rowValue .nativeFloat x

  /-- Even the two encodings of zero yield distinct Clight scalars. -/
  theorem value_injective (x y : StoredWord) (h : value x = value y) : x = y := by
    unfold value rowValue at h
    injection h

  /-- Calls with two raw operands, including all noncanonical NaNs. -/
  def operands (p : ConfiguredBinary × ConfiguredBinary) : List Concrete.Value :=
    [value (bits p.1), value (bits p.2)]

  variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident}

  /-- Total correctness with the exact return word of the target architecture. -/
  def Arithmetic (p : CheckedProgram) (r : Concrete.Runtime.Interface) (fn : Clight.Function)
      (op : ConfiguredBinary → ConfiguredBinary → ConfiguredBinary) : Prop :=
    TotalCorrect (clightSystem p r fn) (clightCallInputs p r operands)
      (clightOutputs p r value value_injective) (fun a => resultBits a.1 a.2 (op a.1 a.2))

  /-- An exact word equation transports the existing proof of the Clight body. -/
  private theorem arithmetic_of {fn : Clight.Function}
      (c : StoredWord → StoredWord → StoredWord) (free : fn.body.callFree = true)
      (body : ∀ a b, Computes program runtime fn [value a, value b] (value (c a b)))
      {op : ConfiguredBinary → ConfiguredBinary → ConfiguredBinary}
      (law : ∀ x y, c (bits x) (bits y) = resultBits x y (op x y)) :
      Arithmetic program runtime fn op := by
    apply Tactic.Header.totalCorrect_of_computes value_injective free
    intro a
    rw [← law]
    exact body _ _

  /-- Every call of the addition body returns the FloatLib addition word with x86 NaNs. -/
  theorem total_add (h : first ≠ second) :
      Arithmetic program runtime (NativeFloatHeaderClight.add first second) (· + ·) :=
    arithmetic_of FloatFormat.add rfl (Tactic.Header.NativeFloat.computes_add h) add_bits

  /-- Every call of the subtraction body returns the FloatLib subtraction word with x86 NaNs. -/
  theorem total_sub (h : first ≠ second) :
      Arithmetic program runtime (NativeFloatHeaderClight.sub first second) (· - ·) :=
    arithmetic_of FloatFormat.sub rfl (Tactic.Header.NativeFloat.computes_sub h) sub_bits

  /-- Every call of the multiplication body returns the FloatLib multiplication word with x86 NaNs. -/
  theorem total_mul (h : first ≠ second) :
      Arithmetic program runtime (NativeFloatHeaderClight.mul first second) (· * ·) :=
    arithmetic_of FloatFormat.mul rfl (Tactic.Header.NativeFloat.computes_mul h) mul_bits

  /-- Every call of the division body returns the FloatLib division word with x86 NaNs. -/
  theorem total_div (h : first ≠ second) :
      Arithmetic program runtime (NativeFloatHeaderClight.div first second) (· / ·) :=
    arithmetic_of FloatFormat.div rfl (Tactic.Header.NativeFloat.computes_div h) div_bits

  /-- Every call of the negation body returns the bitwise sign flip, with the payload intact. -/
  theorem total_neg :
      TotalCorrect (clightSystem program runtime (NativeFloatHeaderClight.negate first))
        (clightCallInputs program runtime (fun x => [value (bits x)]))
        (clightOutputs program runtime value value_injective) (fun x => bits (-x)) := by
    apply Tactic.Header.totalCorrect_of_computes value_injective rfl
    intro x
    rw [← neg_bits]
    exact Tactic.Header.NativeFloat.computes_negate _

  /-- Total correctness for the Boolean result as a zero-extended byte. -/
  def Comparison (p : CheckedProgram) (r : Concrete.Runtime.Interface) (fn : Clight.Function)
      (op : ConfiguredBinary → ConfiguredBinary → Bool) : Prop :=
    TotalCorrect (clightSystem p r fn) (clightCallInputs p r operands)
      (clightOutputs p r (fun b : Bool => .int b.toUInt8.toUInt32) boolValue_injective)
      (fun a => op a.1 a.2)

  /-- Combine the call proof with the IEEE decision returned on the same words. -/
  private theorem comparison_of {fn : Clight.Function}
      (c : StoredWord → StoredWord → Bool) (free : fn.body.callFree = true)
      (body : ∀ a b, Computes program runtime fn [value a, value b]
        (.int (c a b).toUInt8.toUInt32))
      {op : ConfiguredBinary → ConfiguredBinary → Bool}
      (law : ∀ x y, c (bits x) (bits y) = op x y) :
      Comparison program runtime fn op := by
    apply Tactic.Header.totalCorrect_of_computes boolValue_injective free
    intro a
    rw [← law]
    exact body _ _

  /-- Equality treats the two zeros as equal and every NaN as unordered. -/
  theorem total_beq (h : first ≠ second) :
      Comparison program runtime (NativeFloatHeaderClight.beq first second)
        (· == ·) :=
    comparison_of FloatFormat.equal rfl (Tactic.Header.NativeFloat.computes_beq h) equal_bits

  /-- The strict comparison returns the FloatLib ordering decision. -/
  theorem total_lt (h : first ≠ second) :
      Comparison program runtime (NativeFloatHeaderClight.decLt first second)
        (fun x y => decide (x < y)) :=
    comparison_of FloatFormat.less rfl (Tactic.Header.NativeFloat.computes_decLt h) less_bits

  /-- The non-strict comparison returns the FloatLib ordering decision. -/
  theorem total_le (h : first ≠ second) :
      Comparison program runtime (NativeFloatHeaderClight.decLe first second)
        (fun x y => decide (x ≤ y)) :=
    comparison_of FloatFormat.lessEqual rfl (Tactic.Header.NativeFloat.computes_decLe h) lessEqual_bits
}

end CertiLean.IEEE
