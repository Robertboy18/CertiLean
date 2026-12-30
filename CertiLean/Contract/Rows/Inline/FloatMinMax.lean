/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Claim
public import CertiLean.Contract.Rows.Claim
public import CertiLean.Contract.Rows.Inline.FloatSelect
import all Init.Data.Float.Float32

/-!
# Total correctness of the portable minima and maxima

These are the explicit branches of lean.h, lines 3467–3550 and
3631–3714, for compilers without the corresponding elementwise builtins.
Every execution of the Clight body returns a value representing the
Lean result. The representation distinguishes the signs of zero and
allows the different bit patterns of a NaN.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Extremum

open CertiLean.CompCert.V318 Concrete
open CertiLean.Source.Claim
open CertiLean.EmitC

variable {p : CheckedProgram} {rt : Runtime.Interface}

/-- Inputs and outputs use the same relations as the arithmetic rows. -/
abbrev doubles (p : CheckedProgram) (rt : Runtime.Interface) :=
  (clightValueInputs p rt LeanFloat.FloatPairRep LeanFloat.floatPairRep_covers).atCalls
    fun _ _ h => h

abbrev doubleResult (p : CheckedProgram) (rt : Runtime.Interface) :=
  clightValueOutputs p rt LeanFloat.FloatRep LeanFloat.floatRep_distinguishes

abbrev singles (p : CheckedProgram) (rt : Runtime.Interface) :=
  (clightValueInputs p rt LeanFloat32.Float32PairRep LeanFloat32.float32PairRep_covers).atCalls
    fun _ _ h => h

abbrev singleResult (p : CheckedProgram) (rt : Runtime.Interface) :=
  clightValueOutputs p rt LeanFloat32.Float32Rep LeanFloat32.float32Rep_distinguishes

private theorem pure (f : Width) (op : Mode) : (function f op).body.callFree = true := by
  obtain ⟨high, number⟩ := op
  cases high <;> cases number <;> rfl

/-- The portable binary64 operation for both tie and NaN policies. -/
theorem double_total (op : Mode) :
    TotalCorrect (clightSystem p rt (function .double op)) (doubles p rt) (doubleResult p rt)
      (fun a => op.double a.1 a.2) :=
  totalCorrect_of_computes_values LeanFloat.floatPairRep_covers LeanFloat.floatRep_distinguishes
    (pure _ _) fun _ _ ⟨x, y, hvs, hx, hy⟩ =>
      ⟨_, ⟨_, rfl, by rw [read_double, hx, hy]⟩, hvs ▸ computes .double op x y⟩

/-- The corresponding binary32 operation. -/
theorem single_total (op : Mode) :
    TotalCorrect (clightSystem p rt (function .single op)) (singles p rt) (singleResult p rt)
      (fun a => op.single a.1 a.2) :=
  totalCorrect_of_computes_values LeanFloat32.float32PairRep_covers
    LeanFloat32.float32Rep_distinguishes
    (pure _ _) fun _ _ ⟨x, y, hvs, hx, hy⟩ =>
      ⟨_, ⟨_, rfl, by rw [read_single, hx, hy]⟩, hvs ▸ computes .single op x y⟩

@[header_total Float.minimum "lean_float_minimum"]
theorem minimum :
    TotalCorrect (clightSystem p rt (function .double ⟨false, false⟩))
      (doubles p rt) (doubleResult p rt) (fun a => Float.minimum a.1 a.2) :=
  double_total ⟨false, false⟩

@[header_total Float.minimumNumber "lean_float_minimum_number"]
theorem minimumNumber :
    TotalCorrect (clightSystem p rt (function .double ⟨false, true⟩))
      (doubles p rt) (doubleResult p rt) (fun a => Float.minimumNumber a.1 a.2) :=
  double_total ⟨false, true⟩

@[header_total Float.maximum "lean_float_maximum"]
theorem maximum :
    TotalCorrect (clightSystem p rt (function .double ⟨true, false⟩))
      (doubles p rt) (doubleResult p rt) (fun a => Float.maximum a.1 a.2) :=
  double_total ⟨true, false⟩

@[header_total Float.maximumNumber "lean_float_maximum_number"]
theorem maximumNumber :
    TotalCorrect (clightSystem p rt (function .double ⟨true, true⟩))
      (doubles p rt) (doubleResult p rt) (fun a => Float.maximumNumber a.1 a.2) :=
  double_total ⟨true, true⟩

@[header_total Float32.minimum "lean_float32_minimum"]
theorem minimum32 :
    TotalCorrect (clightSystem p rt (function .single ⟨false, false⟩))
      (singles p rt) (singleResult p rt) (fun a => Float32.minimum a.1 a.2) :=
  single_total ⟨false, false⟩

@[header_total Float32.minimumNumber "lean_float32_minimum_number"]
theorem minimumNumber32 :
    TotalCorrect (clightSystem p rt (function .single ⟨false, true⟩))
      (singles p rt) (singleResult p rt) (fun a => Float32.minimumNumber a.1 a.2) :=
  single_total ⟨false, true⟩

@[header_total Float32.maximum "lean_float32_maximum"]
theorem maximum32 :
    TotalCorrect (clightSystem p rt (function .single ⟨true, false⟩))
      (singles p rt) (singleResult p rt) (fun a => Float32.maximum a.1 a.2) :=
  single_total ⟨true, false⟩

@[header_total Float32.maximumNumber "lean_float32_maximum_number"]
theorem maximumNumber32 :
    TotalCorrect (clightSystem p rt (function .single ⟨true, true⟩))
      (singles p rt) (singleResult p rt) (fun a => Float32.maximumNumber a.1 a.2) :=
  single_total ⟨true, true⟩

end CertiLean.Tactic.Header.Inline.Extremum
