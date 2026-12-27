/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Numbers
public import CertiLeanFloat.Words

/-!
# Conversions between floating-point and integer words

The direct C cast to an integer truncates toward zero and requires the result to
fit. It has no result on NaN,
infinity or overflow. `checkedTrunc` describes the exact domain and the integer
there in FloatLib's vocabulary. In the other direction the integer word is
read with the specified signedness and rounded to nearest with ties to even.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange (Model FloatFormat)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete (FixedWord floatToIntInRange)

/-- Return the truncated integer exactly when the C conversion is defined. -/
def checkedTrunc {fmt : FloatFormat} (x : Model fmt) (lo hi : Int) : Option Int :=
  if x.isFinite then
    let n := truncate x lo hi
    if lo ≤ n ∧ n ≤ hi then some n else none
  else none

/-- Inclusive bounds of an integer type, using the signedness of the cast. -/
def bounds (width : Nat) : Clight.Signedness → Int × Nat
  | .signed => (-(2 ^ (width - 1)), 2 ^ (width - 1) - 1)
  | .unsigned => (0, 2 ^ width - 1)

/-- Read the value of an integer operand before rounding. -/
def integer {W : Type} {width : Nat} [FixedWord W width] (g : Clight.Signedness) (b : W) : Int :=
  match g with
  | .signed => FixedWord.signed b
  | .unsigned => FixedWord.unsigned b

/-- The signed C entry point returns a 32-bit word. -/
def exitWord? {fmt : FloatFormat} (x : Model fmt) : Option UInt32 :=
  (checkedTrunc x (-(2^31)) (2^31 - 1)).map FixedWord.repr

/-- All unpacked values split into the finite range test and the two rejected classes. -/
private theorem range_eq (x : Float.Model.UnpackedFloat) (lo hi : Int) :
    floatToIntInRange lo hi x =
      if x.isFinite then
        let n := x.toInt lo hi
        if lo ≤ n ∧ n ≤ hi then some n else none
      else none := by
  cases x <;> rfl

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- The raw Clight range test agrees with FloatLib for any inclusive bounds. -/
  theorem check_trunc (x : ConfiguredBinary) (lo hi : Int) :
      floatToIntInRange lo hi (decode x).unpack = checkedTrunc (toModel x) lo hi := by
    rw [range_eq, decode_truncate, checkedTrunc]
    exact congrArg (fun f : Bool => if f then
        let n := truncate (toModel x) lo hi
        if lo ≤ n ∧ n ≤ hi then some n else none
      else none) (decode_isFinite x)

  /-- C casts to machine words are truncation and a range test, for either signedness. -/
  theorem to_word (W : Type) {width : Nat} [FixedWord W width] (g : Clight.Signedness)
      (x : ConfiguredBinary) :
      Concrete.FloatFormat.toWord W g (bits x) =
        (checkedTrunc (toModel x) (bounds width g).1 (bounds width g).2).map FixedWord.repr := by
    cases g <;> exact congrArg (Option.map FixedWord.repr) (check_trunc x _ _)

  /-- Any integer operand is rounded directly, without an intermediate floating-point format. -/
  theorem of_word {W : Type} {width : Nat} [FixedWord W width] (g : Clight.Signedness) (b : W) :
      (Concrete.FloatFormat.ofWord g b : StoredWord) = bits (ofRat (integer g b : Rat)) := by
    cases g with
    | signed =>
      rw [integer, ← encode_int]
      rfl
    | unsigned =>
      rw [integer, Int.cast_natCast, ← encode_nat]
      rfl

  /-- The exact partial cast of a C result at an `int` entry point. -/
  theorem to_exit (x : ConfiguredBinary) :
      Concrete.FloatFormat.toWord UInt32 .signed (bits x) = exitWord? (toModel x) :=
    to_word UInt32 .signed x
}

end CertiLean.IEEE
