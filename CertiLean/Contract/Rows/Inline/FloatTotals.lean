/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Claim
public import CertiLean.Contract.Rows.Inline.FloatExports
import all Init.Data.Float.Float32

/-!
# Total source correctness of the floating-point exports

The Clight bodies contain no calls. Their executions therefore yield
total correctness for every runtime interface. The floating-point input
relation accepts every bit pattern reading as the argument, including
all sign and payload choices for a NaN. A word input instead fixes the
bits. The result encoding is exact even for a floating-point result,
whose bits must be the canonical representation of the Lean value.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Floats

open CertiLean.CompCert.V318 Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source.Claim
open CertiLean.Source.Model (ScalarOp)

/-- The source function and the representations at the two ends of a call. -/
structure Signature where
  input : Type
  output : Type
  source : input → output
  accepts : input → List Value → Prop
  covers : ∀ a, ∃ vs, accepts a vs
  encode : output → Value
  injective : ∀ b c, encode b = encode c → b = c

namespace Signature

/-- Represent a word by the single integer value passed to C. -/
def word {A B : Type} (arg : A → Value) (out : B → Value)
    (inj : ∀ b c, out b = out c → b = c) (g : A → B) : Signature :=
  ⟨A, B, g, fun a vs => vs = [arg a], fun _ => ⟨_, rfl⟩, out, inj⟩

def double {B : Type} (g : Float → B) (out : B → Value)
    (inj : ∀ b c, out b = out c → b = c) : Signature :=
  ⟨Float, B, g, LeanFloat.FloatArgRep, LeanFloat.floatArgRep_covers, out, inj⟩

def single {B : Type} (g : Float32 → B) (out : B → Value)
    (inj : ∀ b c, out b = out c → b = c) : Signature :=
  ⟨Float32, B, g, LeanFloat32.Float32ArgRep, LeanFloat32.float32ArgRep_covers, out, inj⟩

def test (g : Float → Bool) : Signature :=
  double g (fun b => .int b.toUInt8.toUInt32) boolValue_injective

def test32 (g : Float32 → Bool) : Signature :=
  single g (fun b => .int b.toUInt8.toUInt32) boolValue_injective

/-- Equality of encoded words implies equality after applying the decoder. -/
theorem decoded {A W : Type} (read : W → A) (bits : A → W)
    (inverse : ∀ x, read (bits x) = x) {x y : A} (same : bits x = bits y) : x = y :=
  (inverse x).symm.trans ((congrArg read same).trans (inverse y))

def returnsFloat {A : Type} (arg : A → Value) (g : A → Float) : Signature :=
  word arg (fun f => .float f.toBits)
    (fun _ _ h => decoded Float.ofBits Float.toBits LeanFloat.ofBits_toBits (Value.float.inj h)) g

def returnsFloat32 {A : Type} (arg : A → Value) (g : A → Float32) : Signature :=
  word arg (fun f => .single f.toBits)
    (fun _ _ h => decoded Float32.ofBits Float32.toBits LeanFloat32.ofBits_toBits
      (Value.single.inj h)) g

end Signature

/-- The Lean constant of each operation, including the two model
operations sharing each pair of conversion symbols. -/
def signature : ScalarOp → Signature
  | .floatToBits => .double Float.toBits .long fun _ _ => Value.long.inj
  | .floatToModel => .double Float.toModel (fun x => .long x.toBits) fun _ _ h =>
    Signature.decoded Float.Model.ofBits Float.Model.toBits LeanFloat.model_ofBits_toBits
      (Value.long.inj h)
  | .floatOfBits => .returnsFloat .long Float.ofBits
  | .floatOfModel => .returnsFloat (fun x => .long x.toBits) Float.ofModel
  | .floatIsNaN => .test Float.isNaN
  | .floatIsFinite => .test Float.isFinite
  | .floatIsInf => .test Float.isInf
  | .float32ToBits => .single Float32.toBits .int fun _ _ => Value.int.inj
  | .float32ToModel => .single Float32.toModel (fun x => .int x.toBits) fun _ _ h =>
    Signature.decoded Float32.Model.ofBits Float32.Model.toBits LeanFloat32.model_ofBits_toBits
      (Value.int.inj h)
  | .float32OfBits => .returnsFloat32 .int Float32.ofBits
  | .float32OfModel => .returnsFloat32 (fun x => .int x.toBits) Float32.ofModel
  | .float32IsNaN => .test32 Float32.isNaN
  | .float32IsFinite => .test32 Float32.isFinite
  | .float32IsInf => .test32 Float32.isInf

variable {p : CheckedProgram} {rt : Runtime.Interface}

/-- The result encoded at the actual Lean argument is the result proved
for the Clight operation. For a model input only its valid bits are passed. -/
theorem computes_source (op : ScalarOp) (a : (signature op).input)
    (vs : List Value) (input : (signature op).accepts a vs) :
    Computes p rt (exported op).function vs ((signature op).encode ((signature op).source a)) := by
  cases op with
  | floatToBits | floatToModel =>
    obtain ⟨w, rfl, rfl⟩ := input
    change Computes p rt Format.double.toBits [.float w] (.long (Float.ofBits w).toBits)
    rw [Binary64.toBits_ofBits]
    exact Format.double.toBits_computes w
  | float32ToBits | float32ToModel =>
    obtain ⟨w, rfl, rfl⟩ := input
    change Computes p rt Format.single.toBits [.single w] (.int (Float32.ofBits w).toBits)
    rw [Binary32.toBits_ofBits]
    exact Format.single.toBits_computes w
  | floatOfBits =>
    cases input
    change UInt64 at a
    change Computes p rt Format.double.ofBits [.long a] (.float (Float.ofBits a).toBits)
    rw [Binary64.toBits_ofBits]
    exact Format.double.ofBits_computes a
  | float32OfBits =>
    cases input
    change UInt32 at a
    change Computes p rt Format.single.ofBits [.int a] (.single (Float32.ofBits a).toBits)
    rw [Binary32.toBits_ofBits]
    exact Format.single.ofBits_computes a
  | floatOfModel =>
    cases input
    change Float.Model at a
    change Computes p rt Format.double.ofBits [.long a.toBits] (.float (Float.ofModel a).toBits)
    rw [← Binary64.ofBits_model, Binary64.toBits_ofBits]
    exact Format.double.ofBits_computes a.toBits
  | float32OfModel =>
    cases input
    change Float32.Model at a
    change Computes p rt Format.single.ofBits [.int a.toBits] (.single (Float32.ofModel a).toBits)
    rw [← Binary32.ofBits_model, Binary32.toBits_ofBits]
    exact Format.single.ofBits_computes a.toBits
  | floatIsNaN | floatIsFinite | floatIsInf =>
    obtain ⟨w, rfl, rfl⟩ := input
    simp only [signature, Signature.test, Signature.double, Binary64.isNaN_ofBits,
      Binary64.isFinite_ofBits, Binary64.isInf_ofBits]
    first
    | exact Format.double.predicate_computes .nan w
    | exact Format.double.predicate_computes .finite w
    | exact Format.double.predicate_computes .infinity w
  | float32IsNaN | float32IsFinite | float32IsInf =>
    obtain ⟨w, rfl, rfl⟩ := input
    simp only [signature, Signature.test32, Signature.single, Binary32.isNaN_ofBits,
      Binary32.isFinite_ofBits, Binary32.isInf_ofBits]
    first
    | exact Format.single.predicate_computes .nan w
    | exact Format.single.predicate_computes .finite w
    | exact Format.single.predicate_computes .infinity w

/-- All executions terminate with the encoding of the actual Lean result. -/
theorem total (op : ScalarOp) {p : CheckedProgram} {rt : Runtime.Interface} :
    TotalCorrect (clightSystem p rt (exported op).function)
      ((clightValueInputs p rt (signature op).accepts (signature op).covers).atCalls
        fun _ _ h => h)
      (clightOutputs p rt (signature op).encode (signature op).injective)
      (signature op).source :=
  totalCorrect_of_computes_values
    (OutRep := fun b v => v = (signature op).encode b)
    (signature op).covers (fun b c _ h k => (signature op).injective b c (h.symm.trans k))
    (by cases op <;> rfl) fun a vs input => ⟨_, rfl, computes_source op a vs input⟩

end CertiLean.Tactic.Header.Inline.Floats
