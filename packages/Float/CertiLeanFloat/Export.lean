/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Clight
public import CertiLeanFloat.Numbers
public import CertiLean.Contract.Scalar.Export
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Value.CoreProof

/-!
# The scalar exports as FloatLib functions

`export_call_iff` characterizes every permitted return and the final memory on
every input. The exported runtime functions use Lean's canonical NaN, including
the conversions to and from bits. This theorem uses the existing runtime
contract for the compiled C++ exports.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete (Value)
open CertiLean.CompCert.V318.Concrete.Runtime.Header (rowValue rowValues)
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.Source (RowKind)
open CertiLean.Source.Model (ScalarOp)

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Keep every non-NaN word and replace each NaN with the canonical model NaN. -/
  def canonical (x : ConfiguredBinary) : StoredWord :=
    bits (ofModel (Model.canonicalizeModel (toModel x)))

  /-- The original word survives a round trip exactly up to canonicalization. -/
  theorem encode_decode (x : ConfiguredBinary) : bits (encode (decode x)) = canonical x := by
    have he : encode (decode x) = ofModel (Model.canonicalizeModel (toModel x)) := by
      apply Configured.Family.toModel_injective
      exact (Model.ofNativeFloatModel_toNativeFloatModel (toModel x)).trans
        (toModel_ofModel (format := .nativeFormat) _).symm
    exact congrArg bits he

  /-- The C++ runtime contract canonicalizes exactly the words FloatLib does. -/
  theorem canonical_bits (x : ConfiguredBinary) :
      Concrete.FloatFormat.canonical (bits x) = canonical x :=
    (Concrete.ConfiguredBinary.toBits_ofBits (bits x)).symm.trans (encode_decode x)

  /-- Importing through the runtime bit API has the same logical value as a raw load. -/
  theorem import_word (x : ConfiguredBinary) :
      Concrete.ConfiguredBinary.model (canonical x) = decode x := by
    rw [← encode_decode, model_bits, decode_encode]

  /-- Reading an output through `toBits` identifies exactly the words with the same Lean
  value. In particular it preserves the sign of zero but hides the payload of a NaN. -/
  theorem export_iff (w : StoredWord) (z : ConfiguredBinary) :
      Concrete.FloatFormat.canonical w = canonical z ↔
      Concrete.ConfiguredBinary.model w = decode z := by
    rw [show Concrete.FloatFormat.canonical w = canonical (ofNativeBits w)
      from canonical_bits (ofNativeBits w)]
    constructor
    · intro h
      exact (import_word (ofNativeBits w)).symm.trans
        ((congrArg Concrete.ConfiguredBinary.model h).trans (import_word z))
    · intro h
      rw [← encode_decode, ← encode_decode]
      exact congrArg (fun v => bits (encode v)) h

  /-- Compose a C-word equation and a FloatLib equation through the actual bit API.
  Both inputs and the output cross the canonicalizing boundary. -/
  theorem export_binary {op : NativeFloat.Model → NativeFloat.Model → NativeFloat.Model}
      {c : StoredWord → StoredWord → StoredWord}
      (model : ∀ a b, Concrete.ConfiguredBinary.model (c a b) =
        op (Concrete.ConfiguredBinary.model a) (Concrete.ConfiguredBinary.model b))
      (x y z : ConfiguredBinary) (law : decode z = op (decode x) (decode y)) :
      Concrete.FloatFormat.canonical (c (canonical x) (canonical y)) = canonical z := by
    rw [export_iff, model, import_word, import_word, law]
}

/-- The FloatLib function for each exported scalar operation, at its original row type. -/
def exportValue : (op : ScalarOp) → RowKind.Words op.row.arguments → op.row.result.Word
  | .floatToBits | .floatToModel | .floatOfBits | .floatOfModel =>
    fun (w : UInt64 × Unit) => Binary64.canonical (ofBits64 w.1)
  | .float32ToBits | .float32ToModel | .float32OfBits | .float32OfModel =>
    fun (w : UInt32 × Unit) => Binary32.canonical (ofBits32 w.1)
  | .floatIsNaN => fun (w : UInt64 × Unit) => (isNaN (ofBits64 w.1)).toUInt8
  | .floatIsFinite => fun (w : UInt64 × Unit) => (isFinite (ofBits64 w.1)).toUInt8
  | .floatIsInf => fun (w : UInt64 × Unit) => (isInfinite (ofBits64 w.1)).toUInt8
  | .float32IsNaN => fun (w : UInt32 × Unit) => (isNaN (ofBits32 w.1)).toUInt8
  | .float32IsFinite => fun (w : UInt32 × Unit) => (isFinite (ofBits32 w.1)).toUInt8
  | .float32IsInf => fun (w : UInt32 × Unit) => (isInfinite (ofBits32 w.1)).toUInt8

/-- All fourteen C++ text specifications agree with FloatLib. -/
theorem export_text (op : ScalarOp) (w : RowKind.Words op.row.arguments) :
    ScalarExport.text op w = exportValue op w := by
  cases op with
  | floatToBits | floatToModel | floatOfBits | floatOfModel =>
    exact Binary64.canonical_bits (ofBits64 w.1)
  | float32ToBits | float32ToModel | float32OfBits | float32OfModel =>
    exact Binary32.canonical_bits (ofBits32 w.1)
  | floatIsNaN => exact congrArg Bool.toUInt8 (Binary64.nan_bits (ofBits64 w.1))
  | floatIsFinite => exact congrArg Bool.toUInt8 (Binary64.finite_bits (ofBits64 w.1))
  | floatIsInf => exact congrArg Bool.toUInt8 (Binary64.inf_bits (ofBits64 w.1))
  | float32IsNaN => exact congrArg Bool.toUInt8 (Binary32.nan_bits (ofBits32 w.1))
  | float32IsFinite => exact congrArg Bool.toUInt8 (Binary32.finite_bits (ofBits32 w.1))
  | float32IsInf => exact congrArg Bool.toUInt8 (Binary32.inf_bits (ofBits32 w.1))

/-- Fixed row types make even the zero-extending Clight encodings injective. -/
private theorem row_inj (k : RowKind) : Function.Injective (rowValue k) := by
  cases k with
  | word s =>
    cases s <;> intro x y h <;> simp only [rowValue, Concrete.Runtime.Header.scalarValue,
      Value.int.injEq, Value.long.injEq, UInt8.toUInt32_inj, UInt16.toUInt32_inj] at h <;> exact h
  | float | float32 => intro x y h; cases h; rfl

/-- The list of Clight arguments determines the entire typed word tuple. -/
private theorem rows_inj (ks : List RowKind) : Function.Injective (rowValues ks) := by
  induction ks with
  | nil => exact fun a b _ => Subsingleton.elim a b
  | cons k ks ih =>
    rintro ⟨x, xs⟩ ⟨y, ys⟩ h
    obtain ⟨h₁,h₂⟩ := List.cons.inj h
    exact Prod.ext (row_inj k h₁) (ih h₂)

/-- The scalar export contract holds exactly for the FloatLib result, without memory effects. -/
theorem export_call_iff (op : ScalarOp) (w : RowKind.Words op.row.arguments)
    (before after : Concrete.Memory.State) (v : Value) :
    ScalarExport.Call op.row (rowValues op.row.arguments w) before v after ↔
      v = rowValue op.row.result (exportValue op w) ∧ after = before := by
  rw [ScalarExport.Call.text, ← export_text]
  constructor
  · rintro ⟨w', h, rest⟩
    cases rows_inj _ h
    exact rest
  · exact fun h => ⟨w, rfl, h⟩

end CertiLean.IEEE
