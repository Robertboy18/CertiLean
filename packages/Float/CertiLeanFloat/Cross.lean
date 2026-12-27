/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Casts
public import CertiLean.Contract.Rows.FloatSingle
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Value.CoreProof

/-!
# Widening and narrowing in the C headers

Both directions convert finite inputs by exact dyadic decoding followed by one
nearest-even rounding. Infinities keep their sign. For NaNs we prove equality after
decoding and retain the exact payload transformation performed by Clight. The two
opaque Lean primitives are outside these statements.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open CertiLean.CompCert.V318 CertiLean.Runtime.Header.Inline
open Float.Model (UnpackedFloat)

/-- Change only the precision of a finite significand. -/
def reround (dst : Float.Model.Format) : UnpackedFloat → UnpackedFloat
  | .finite sign m e _ => .round dst sign m e
  | u => u

/-- The finite path of a cast uses the exact source dyadic, including the sign of zero. -/
private theorem round_finite {s d : FloatFormat} (hs : s.isIEEE = true)
    (hd : d.isIEEE = true) (x : Model s) (h : x.isFinite = true) :
    Model.roundDyadic d (x.finiteDyadic h) =
      Model.ofModel d (reround d.toModel x.toModel) := by
  have hv := (Model.isFinite_toModel hs x).trans h
  have hex := Model.toDyadic?_ieee_eq_model s hs x
  rw [Model.roundDyadic, ite_eq_left hd]
  cases u : x.toModel with
  | notANumber | infinity => rw [u] at hv; contradiction
  | zero sign =>
    rw [u, Model.unpackedToDyadic?] at hex
    rw [Model.finiteDyadic_eq_of_toDyadic h hex, Model.ieeeRoundDyadic, Model.round_exact_zero]
    cases sign <;> rfl
  | finite sign m e hm =>
    rw [u, Model.unpackedToDyadic?] at hex
    rw [Model.finiteDyadic_eq_of_toDyadic h hex, Model.ieeeRoundDyadic]
    cases sign <;> rfl

/-- For distinct exponent widths the conversion never uses a same-grid shortcut. -/
theorem cast_round {s d : FloatFormat} (hs : s.isIEEE = true) (hd : d.isIEEE = true)
    (hne : s.expWidth ≠ d.expWidth) (x : Model s) :
    Model.canonicalizeModel (Model.cast s d x) =
      Model.ofModel d (reround d.toModel x.toModel) := by
  have hn := Model.isNaN_cast hd x
  cases hx : x.isNaN with
  | true =>
    rw [Model.toModel_of_isNaN hs x hx]
    change Model.ofModel d (Model.toModel (Model.cast s d x)) = _
    rw [Model.toModel_of_isNaN hd _ (hn.trans hx)]
    rfl
  | false =>
    rw [Model.canonicalizeModel_eq_self _ (Model.isModelCanonical_of_isNaN_eq_false hd (hn.trans hx))]
    change Model.Internal.Nearest.cast s d x = _
    rw [Model.Internal.Nearest.cast, dite_eq_right (by simp [hx])]
    split
    · rename_i inf
      rw [Model.nativeOverflow_eq_signedInf_of_isIEEE d hd, Model.toModel_of_isInfinite hs x inf,
        Model.negInf_eq_ofModel_infinity, Model.posInf_eq_ofModel_infinity]
      cases x.signBit <;> rfl
    · have hsd : s ≠ d := fun e => hne (congrArg FloatFormat.expWidth e)
      simp only [dite_eq_right hsd]
      exact round_finite hs hd x _

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- FloatLib's nearest-even cast to this precision. -/
  def castFrom {s : FloatFormat} (x : Model s) : ConfiguredBinary :=
    ofModel (Model.cast s .nativeFormat x)

  /-- Converting back out of storage preserves every bit of the cast. -/
  theorem toModel_castFrom {s : FloatFormat} (x : Model s) :
      toModel (castFrom x) = Model.cast s .nativeFormat x := by
    exact toModel_ofModel (format := .nativeFormat) _

  /-- An IEEE cast produces a NaN precisely for a NaN source. -/
  theorem isNaN_castFrom {s : FloatFormat} (x : Model s) :
      isNaN (castFrom x) = x.isNaN :=
    (congrArg (@Model.isNaN .nativeFormat) (toModel_castFrom x)).trans
      (Model.isNaN_cast (by decide) x)

  /-- Repacking the exact source dyadic agrees with the configured cast. -/
  theorem decode_castFrom {s : FloatFormat} (hs : s.isIEEE = true)
      (hne : s.expWidth ≠ FloatFormat.nativeFormat.expWidth) (x : Model s) :
      decode (castFrom x) = NativeFloat.Model.pack (reround FloatFormat.nativeFormat.toModel x.toModel) :=
    Model.ofNativeFloatModel_injective (by
      change Model.ofNativeFloatModel (toModel (castFrom x)).toNativeFloatModel = _
      rw [toModel_castFrom, Model.ofNativeFloatModel_toNativeFloatModel,
        cast_round hs (by decide) hne, Model.ofNativeFloatModel_pack])

  /-- Select a target NaN only when converting a NaN. -/
  def castBits {s : FloatFormat} (x : Model s) (nan : StoredWord) : StoredWord :=
    if x.isNaN then nan else bits (castFrom x)

  /-- The numerical branch is precisely the word obtained by rounding once. -/
  theorem castBits_of_number {s : FloatFormat} (hs : s.isIEEE = true)
      (hne : s.expWidth ≠ FloatFormat.nativeFormat.expWidth) (x : Model s)
      (hx : x.isNaN = false) (nan : StoredWord) :
      castBits x nan =
        (NativeFloat.Model.pack (reround FloatFormat.nativeFormat.toModel x.toModel)).toBits := by
    have hn : isNaN (castFrom x) = false := by
      rw [isNaN_castFrom, hx]
    rw [castBits, hx, ← decode_castFrom hs hne x, bits_decode hn]
    rfl

  /-- Every NaN policy that outputs a NaN yields this same logical cast. -/
  theorem decode_castBits {s : FloatFormat} (x : Model s) (nan : StoredWord)
      (hn : x.isNaN = true → Concrete.FloatFormat.isNaN nan = true) :
      decode (ofNativeBits (castBits x nan)) = decode (castFrom x) := by
    unfold castBits
    split
    · rename_i hx
      have hn' : isNaN (castFrom x) = true := by
        rw [isNaN_castFrom, hx]
      apply (decode_eq_iff _ _).mpr
      have hv : isNaN (ofNativeBits nan) = true :=
        (nan_bits (ofNativeBits nan)).symm.trans (hn hx)
      rw [Model.toModel_of_isNaN (by decide) _ hv, Model.toModel_of_isNaN (by decide) _ hn']
    · rw [ofBits_bits]
  /-- All exponent bits and the quiet bit are set, regardless of the remaining payload. -/
  theorem masked_nan (sign payload : StoredWord) :
      Concrete.FloatFormat.isNaN
        (sign ||| Concrete.ConfiguredBinary.exponentMask ||| payload |||
          Concrete.ConfiguredBinary.quietMask) = true := by
    apply decide_eq_true
    refine ⟨(Concrete.ConfiguredBinary.exponent_iff _).mpr ?_, ?_⟩
    · simp only [UnpackedFloat.unpackExponent, StoredWord.toBitVec_or, BitVec.extractLsb'_or]
      rw [show BitVec.extractLsb' Float.Model.Format.nativeFormat.mantissaBitsWithoutImplicit
          Float.Model.Format.nativeFormat.exponentBits
          Concrete.ConfiguredBinary.exponentMask.toBitVec = BitVec.allOnes _ by decide,
        BitVec.or_allOnes, BitVec.allOnes_or, BitVec.allOnes_or, BitVec.neg_one_eq_allOnes]
    · exact fun h => Concrete.ConfiguredBinary.mantissa_quietNaN _
        ((Concrete.ConfiguredBinary.fraction_iff _).mp h)
}

/-- In widening, the double fraction has 29 more bits. Keep sign and payload and quiet the NaN. -/
def widenNaN (w : UInt32) : UInt64 :=
  let sign := UInt64.ofBitVec (w.toBitVec.extractLsb 31 31 |>.zeroExtend 64) <<< 63
  let payload := UInt64.ofNat (w &&& Concrete.Binary32.fractionMask).toNat <<< 29
  sign ||| Concrete.Binary64.exponentMask ||| payload ||| Concrete.Binary64.quietMask

/-- In narrowing, drop the 29 low bits of the double payload and keep the quiet bit set. -/
def narrowNaN (w : UInt64) : UInt32 :=
  let sign := UInt32.ofBitVec (w.toBitVec.extractLsb 63 63 |>.zeroExtend 32) <<< 31
  let payload := UInt32.ofNat
    ((w &&& Concrete.Binary64.fractionMask ||| Concrete.Binary64.quietMask) >>> 29).toNat
  sign ||| Concrete.Binary32.exponentMask ||| payload ||| Concrete.Binary32.quietMask

/-- Exact widening word, with CompCert's x86 NaN rule. -/
def widen (x : Binary32) : UInt64 := Binary64.castBits (toModel x) (widenNaN (Binary32.bits x))

/-- Nearest-even narrowing word, with CompCert's x86 NaN rule. -/
def narrow (x : Binary64) : UInt32 := Binary32.castBits (toModel x) (narrowNaN (Binary64.bits x))

/-- The x86 conversion to double has this word for every input. -/
theorem widen_bits (x : Binary32) : Concrete.Binary64.ofSingle (Binary32.bits x) = widen x := by
  rw [Concrete.Binary64.ofSingle, Binary32.nan_bits, widen]
  cases h : isNaN x with
  | true => rw [Binary64.castBits, show (toModel x).isNaN = true from h]; rfl
  | false =>
    rw [Binary64.castBits_of_number (by decide) (by decide) _ h, Binary32.model_bits,
      Binary32.unpack_decode]
    cases (toModel x).toModel <;> rfl

/-- The x86 conversion to single has this word for every input. -/
theorem narrow_bits (x : Binary64) : Concrete.Binary64.toSingle (Binary64.bits x) = narrow x := by
  rw [Concrete.Binary64.toSingle, Binary64.nan_bits, narrow]
  cases h : isNaN x with
  | true => rw [Binary32.castBits, show (toModel x).isNaN = true from h]; rfl
  | false =>
    rw [Binary32.castBits_of_number (by decide) (by decide) _ h, Binary64.model_bits,
      Binary64.unpack_decode]
    cases (toModel x).toModel <;> rfl

/-- Widening agrees with FloatLib on the logical result, even for signaling NaNs. -/
theorem decode_widen (x : Binary32) :
    Binary64.decode (ofBits64 (widen x)) = Binary64.decode (Binary64.castFrom (toModel x)) :=
  Binary64.decode_castBits _ _ (fun _ => Binary64.masked_nan _ _)

/-- Narrowing agrees after decoding, including overflow, subnormals and the two zeros. -/
theorem decode_narrow (x : Binary64) :
    Binary32.decode (ofBits32 (narrow x)) = Binary32.decode (Binary32.castFrom (toModel x)) :=
  Binary32.decode_castBits _ _ (fun _ => Binary32.masked_nan _ _)

open CertiLean.EmitC CertiLean.Source.Claim

variable {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first : Clight.Ident}

/-- Every execution of the conversion to double returns the specified word. -/
theorem total_widen :
    TotalCorrect (clightSystem program runtime (FloatHeaderClight.ofFloat32 first))
      (clightCallInputs program runtime (fun x => [Binary32.value (Binary32.bits x)]))
      (clightOutputs program runtime Binary64.value Binary64.value_injective) widen := by
  apply Tactic.Header.totalCorrect_of_computes Binary64.value_injective rfl
  intro x
  rw [← widen_bits]
  exact Tactic.Header.Float.computes_ofFloat32 _

/-- Every execution of the conversion to single returns the specified word. -/
theorem total_narrow :
    TotalCorrect (clightSystem program runtime (FloatHeaderClight.toFloat32 first))
      (clightCallInputs program runtime (fun x => [Binary64.value (Binary64.bits x)]))
      (clightOutputs program runtime Binary32.value Binary32.value_injective) narrow := by
  apply Tactic.Header.totalCorrect_of_computes Binary32.value_injective rfl
  intro x
  rw [← narrow_bits]
  exact Tactic.Header.Float.computes_toFloat32 _

end CertiLean.IEEE
