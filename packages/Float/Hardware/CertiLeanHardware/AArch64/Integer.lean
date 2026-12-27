/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import AArch64Float.Spec
public import CertiLeanFloat.Exit
import AArch64Float.Theory.ToInt
import IEEEFloat.Core.ToInt

/-!
# AArch64 integer conversions

The default `SCVTF` and `UCVTF` round the exact integer once, with ties to even.
`FCVTZS` and `FCVTZU` truncate toward zero and saturate on invalid inputs. The direct
Clight cast has a smaller domain. It gives a result exactly when the truncated integer
is in range and the source is finite. On that domain the two results agree bit for bit.
-/

@[expose] public section

namespace CertiLean.IEEE

open AArch64Float
open CertiLean.CompCert.V318
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary

namespace AArch64

/-- Read the source register as the integer type of the Clight operand. -/
def ofWord (f : IEEEFloat.Format) (g : Clight.Signedness) {n : Nat} (w : BitVec n) :
    IEEEFloat.Bits f × IEEEFloat.Flags :=
  match g with
  | .signed => Spec.scvtf f .default w
  | .unsigned => Spec.ucvtf f .default w

/-- Truncate to a signed or unsigned register of the requested width. -/
def toWord (f : IEEEFloat.Format) (n : Nat) (g : Clight.Signedness) (x : IEEEFloat.Bits f) :
    BitVec n × IEEEFloat.Flags :=
  match g with
  | .signed => Spec.fcvtzs f .default n x
  | .unsigned => Spec.fcvtzu f .default n x

end AArch64

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- The C integer cast and the default AArch64 conversion produce identical words. -/
  theorem aarch64_of_word {W : Type} {n : Nat} [Concrete.FixedWord W n]
      (g : Clight.Signedness) (w : W) :
      (Concrete.FloatFormat.ofWord g w : StoredWord).toBitVec =
        (AArch64.ofWord .nativeFormat g (Concrete.FixedWord.toBits w)).1 := by
    rw [of_word, ← encode_int]
    cases g <;> exact (IEEEFloat.Core.ofInt_eq (f := .nativeFormat)
      (P := aarch64Policy .default) rfl _).symm

  /-- On every input, including infinities and NaNs, AArch64 truncates and clamps
  exactly as in the FloatLib description of Lean's saturating wrappers. -/
  theorem aarch64_to_int {n : Nat} (hn : 0 < n) (g : Clight.Signedness) (x : ConfiguredBinary) :
      (AArch64.toWord .nativeFormat n g (bits x).toBitVec).1 =
        BitVec.ofInt n (max (bounds n g).1 (min (bounds n g).2
          (truncate (toModel x) (bounds n g).1 (bounds n g).2))) := by
    have hu : (decode x).unpack =
        Float.Model.UnpackedFloat.unpack IEEEFloat.Format.nativeFormat.toCore (bits x).toBitVec :=
      Concrete.ConfiguredBinary.unpack_ofBits _
    have sat := IEEEFloat.Core.toInt_sat (f := .nativeFormat)
      (P := aarch64Policy .default) rfl (fun _ _ _ => rfl) (w := n)
    rw [← decode_truncate, hu]
    cases g with
    | signed =>
      rw [show ((bounds n .signed).2 : Int) = fixedHi true n by
        simp [bounds, fixedHi, Int.natCast_sub Nat.one_le_two_pow]]
      exact sat true hn _
    | unsigned =>
      rw [show ((bounds n .unsigned).2 : Int) = fixedHi false n by
        simp [bounds, fixedHi, Int.natCast_sub Nat.one_le_two_pow]]
      exact sat false hn _

  /-- The C cast returns the AArch64 word precisely on its defined domain. Outside
  that domain C rejects the cast, even though the AArch64 operation still gives a word. -/
  theorem aarch64_to_word (W : Type) {n : Nat} [Concrete.FixedWord W n]
      (hn : 0 < n) (g : Clight.Signedness) (x : ConfiguredBinary) :
      Concrete.FloatFormat.toWord W g (bits x) =
        if (checkedTrunc (toModel x) (bounds n g).1 (bounds n g).2).isSome then
          some (Concrete.FixedWord.ofBits (AArch64.toWord .nativeFormat n g (bits x).toBitVec).1)
        else none := by
    rw [to_word, aarch64_to_int hn, checkedTrunc]
    split
    · dsimp only
      split
      · rename_i h
        rw [min_eq_right h.2, max_eq_right h.1]
        rfl
      · rfl
    · rfl
}

end CertiLean.IEEE
