/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Exit
public import CertiLeanHardware.Exact
public import X86Float.LeanFloat

/-!
# Truncation and integer conversion in scalar SSE

The x86 specification uses an optional integer for the range check. This keeps
an invalid conversion distinct from a valid minimum signed integer even though
the instruction can produce the same integer bits for both.
-/

@[expose] public section

namespace CertiLean.IEEE

open CertiLean.CompCert.V318
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.HardwareFloat
open X86Float

/-- A finite encoding passes the same truncation and range test in the two models. -/
private theorem truncation {f : IEEEFloat.Format} [f.IsWF] (w : IEEEFloat.Bits f) (l u : Int) :
    IEEEFloat.Spec.toInt? f l u w =
      if w.isFinite then
        let n := (Float.Model.UnpackedFloat.unpack f.toCore w).toInt l u
        if l ≤ n ∧ n ≤ u then some n else none
      else none := by
  unfold IEEEFloat.Spec.toInt? IEEEFloat.Bits.isFinite
  rw [IEEEFloat.Core.toInt_unpack]
  cases IEEEFloat.decode w <;> rfl

/-- The optional machine word specified by x86 truncation for a C integer type. -/
def SSE.castWord (W : Type) {n : Nat} [Concrete.FixedWord W n] (g : Clight.Signedness)
    {f : IEEEFloat.Format} (w : IEEEFloat.Bits f) : Option W :=
  (IEEEFloat.Spec.toInt? f (bounds n g).1 (bounds n g).2 w).map Concrete.FixedWord.repr

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Truncating to any inclusive integer range succeeds with exactly the FloatLib answer. -/
  theorem sse_to_int (x : ConfiguredBinary) (lo hi : Int) :
      IEEEFloat.Spec.toInt? .nativeFormat lo hi (bits x).toBitVec =
        checkedTrunc (toModel x) lo hi := by
    have hu : (decode x).unpack =
        Float.Model.UnpackedFloat.unpack IEEEFloat.Format.nativeFormat.toCore (bits x).toBitVec :=
      Concrete.ConfiguredBinary.unpack_ofBits _
    have hf : IEEEFloat.Bits.isFinite (f := .nativeFormat) (bits x).toBitVec =
        (toModel x).isFinite := isFinite_toHardware (fmt := .nativeFormat) (by decide) (toModel x)
    rw [checkedTrunc, ← decode_truncate, hu, ← hf]
    exact truncation (f := .nativeFormat) _ _ _

  /-- Conversion of an unbounded integer rounds once, with ties to even. -/
  theorem sse_of_int (n : Int) :
      (Spec.ofInt .nativeFormat .nearestEven n).1 = (bits (ofRat (n : Rat))).toBitVec := by
    rw [← encode_int]
    exact IEEEFloat.Core.ofInt_eq (f := .nativeFormat) (P := x86Policy) rfl n
  /-- A cast to any signed or unsigned Clight integer agrees with the optional x86 result. -/
  theorem sse_to_word (W : Type) {n : Nat} [Concrete.FixedWord W n] (g : Clight.Signedness)
      (x : ConfiguredBinary) :
      Concrete.FloatFormat.toWord W g (bits x) =
        SSE.castWord W g (f := .nativeFormat) (bits x).toBitVec :=
    (to_word W g x).trans (congrArg (Option.map Concrete.FixedWord.repr)
      (sse_to_int x (bounds n g).1 (bounds n g).2)).symm

  /-- Casting a machine word has identical bits in Clight, FloatLib and scalar SSE. -/
  theorem sse_of_word {W : Type} {n : Nat} [Concrete.FixedWord W n] (g : Clight.Signedness) (w : W) :
      (Concrete.FloatFormat.ofWord g w : StoredWord).toBitVec =
        (Spec.ofInt .nativeFormat .nearestEven (integer g w)).1 := by
    rw [of_word, sse_of_int]
}

end CertiLean.IEEE
