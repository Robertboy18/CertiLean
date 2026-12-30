/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.FloatExtremum
public import CertiLean.Contract.Rows.Inline.FloatTest
import all Init.Data.Float.Float32

/-!
# The portable IEEE extrema on raw words

For each format the sign mask reads exactly the sign of a signed zero.
The order tests are those of the model, and the CompCert addition used
for a NaN result reads back as the model sum. This also covers the
noncanonical NaN inputs that have no corresponding valid model word.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Extremum

open CertiLean.CompCert.V318 Concrete
open Float.Model Float.Model.UnpackedFloat

abbrev Width := Floats.Format

def signMask : (f : Width) → f.Bits
  | .double => 0x8000000000000000
  | .single => 0x80000000

/-- The observations on the actual argument words. -/
def tests : (f : Width) → f.Bits → f.Bits → Tests
  | .double, a, b =>
    ⟨FloatFormat.isNaN a, FloatFormat.isNaN b, FloatFormat.equal a b,
      decide (a &&& signMask .double ≠ 0), FloatFormat.less a b, FloatFormat.greater a b⟩
  | .single, a, b =>
    ⟨FloatFormat.isNaN a, FloatFormat.isNaN b, FloatFormat.equal a b,
      decide (a &&& signMask .single ≠ 0), FloatFormat.less a b, FloatFormat.greater a b⟩

def add : (f : Width) → f.Bits → f.Bits → f.Bits
  | .double, a, b => FloatFormat.add a b
  | .single, a, b => FloatFormat.add a b

def result (f : Width) (op : Mode) (a b : f.Bits) : f.Bits :=
  choose op (tests f a b) a b (add f a b)

/-- The Lean function corresponding to each pair of mode flags. -/
def Mode.double (op : Mode) : Float → Float → Float :=
  match op.high, op.number with
  | false, false => Float.minimum
  | false, true => Float.minimumNumber
  | true, false => Float.maximum
  | true, true => Float.maximumNumber

def Mode.single (op : Mode) : Float32 → Float32 → Float32 :=
  match op.high, op.number with
  | false, false => Float32.minimum
  | false, true => Float32.minimumNumber
  | true, false => Float32.maximum
  | true, true => Float32.maximumNumber

private theorem sign_of_zero {spec : Format} {w : BitVec spec.numBits} {s : Sign}
    (zero : UnpackedFloat.unpack spec w = .zero s) :
    decide (unpackSign w ≠ 0#1) = decide (s = .negative) := by
  unfold UnpackedFloat.unpack at zero
  simp only at zero
  split at zero
  · split at zero <;> contradiction
  split at zero
  · split at zero
    · injection zero with eq
      subst s
      unfold Sign.ofBitVec
      split <;> simp_all
    · contradiction
  · contradiction

private theorem sign64 (w : UInt64) (s : Sign) (zero : (Float.Model.ofBits w).unpack = .zero s) :
    decide (w &&& signMask .double ≠ 0) = decide (s = .negative) := by
  rw [Binary64.unpack_ofBits] at zero
  have mask : w &&& signMask .double = 0 ↔
      unpackSign (spec := .binary64) w.toBitVec = 0#1 := by
    rw [← UInt64.toBitVec_inj, UInt64.toBitVec_and]
    exact LeanFloat.and_mask_eq_zero_iff (p := 63) (k := 1) (by decide) (by decide)
  simpa only [ne_eq, mask] using (sign_of_zero zero)

private theorem sign32 (w : UInt32) (s : Sign) (zero : (Float32.Model.ofBits w).unpack = .zero s) :
    decide (w &&& signMask .single ≠ 0) = decide (s = .negative) := by
  rw [Binary32.unpack_ofBits] at zero
  have mask : w &&& signMask .single = 0 ↔
      unpackSign (spec := .binary32) w.toBitVec = 0#1 := by
    rw [← UInt32.toBitVec_inj, UInt32.toBitVec_and]
    exact LeanFloat.and_mask_eq_zero_iff (p := 31) (k := 1) (by decide) (by decide)
  simpa only [ne_eq, mask] using (sign_of_zero zero)

/-- Transport the choice through packing, using the addition result only
on the branch which propagates a NaN. -/
private theorem choice_pack {A : Type} (op : Mode) (spec : Format)
    (pack : UnpackedFloat → A) (a b : UnpackedFloat) (negative : Bool)
    (sign : ∀ s, a = .zero s → negative = decide (s = .negative))
    {x y sum : A} (left : pack a = x) (right : pack b = y)
    (addition : sum = pack (UnpackedFloat.add spec a b)) :
    choose op (Tests.ofValues a b negative) x y sum = pack (op.apply a b) := by
  rw [← choose_eq op spec a b negative sign, map_choose pack, left, right, addition]

theorem read_double (op : Mode) (a b : UInt64) :
    Float.ofBits (result .double op a b) = op.double (Float.ofBits a) (Float.ofBits b) := by
  have seen : tests .double a b =
      Tests.ofValues (Float.Model.ofBits a).unpack (Float.Model.ofBits b).unpack
        (decide (a &&& signMask .double ≠ 0)) := by
    simp only [tests, ← Binary64.isNaN_ofBits]
    rfl
  have choice : Float.Model.ofBits (result .double op a b) =
      Float.Model.pack (op.apply (Float.Model.ofBits a).unpack (Float.Model.ofBits b).unpack) := by
    rw [result, map_choose Float.Model.ofBits, seen]
    exact choice_pack op .binary64 _ _ _ _ (sign64 a)
      (LeanFloat.model_ofBits_toBits _) (LeanFloat.model_ofBits_toBits _) (Binary64.model_add a b)
  obtain ⟨high, number⟩ := op
  cases high <;> cases number <;> exact congrArg Float.ofModel choice

theorem read_single (op : Mode) (a b : UInt32) :
    Float32.ofBits (result .single op a b) = op.single (Float32.ofBits a) (Float32.ofBits b) := by
  have seen : tests .single a b =
      Tests.ofValues (Float32.Model.ofBits a).unpack (Float32.Model.ofBits b).unpack
        (decide (a &&& signMask .single ≠ 0)) := by
    simp only [tests, ← Binary32.isNaN_ofBits]
    rfl
  have choice : Float32.Model.ofBits (result .single op a b) =
      Float32.Model.pack (op.apply (Float32.Model.ofBits a).unpack
        (Float32.Model.ofBits b).unpack) := by
    rw [result, map_choose Float32.Model.ofBits, seen]
    exact choice_pack op .binary32 _ _ _ _ (sign32 a)
      (LeanFloat32.model_ofBits_toBits _) (LeanFloat32.model_ofBits_toBits _)
      (Binary32.model_add a b)
  obtain ⟨high, number⟩ := op
  cases high <;> cases number <;> exact congrArg Float32.ofModel choice

end CertiLean.Tactic.Header.Inline.Extremum
