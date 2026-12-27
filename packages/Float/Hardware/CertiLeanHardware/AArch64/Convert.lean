/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import AArch64Float.Spec
public import CertiLeanHardware.Convert
import AArch64Float.Theory.ClassTables
import IEEEFloat.Core.Ops

/-!
# Precision changes under the default AArch64 policy

For a single operand, `FCVT` and the x86 conversion both keep the sign of a NaN,
align its fraction at the high end and set the quiet bit. The different tininess rules
can affect the exception flags but preserve the result word. This gives exact bits in
both directions, including overflow, gradual underflow, signed zeros and NaN payloads.
-/

@[expose] public section

namespace CertiLean.IEEE

open AArch64Float
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Source.Claim
open FloatLib.Floats

/-- The default conversion policies agree at the word level, including the NaN case. -/
theorem AArch64.fcvt_eq (src dst : IEEEFloat.Format) (a : IEEEFloat.Bits src) :
    (Spec.fcvt .default src dst a).1 =
      (X86Float.Spec.convert src dst .nearestEven a).1 := by
  have unpack : unpacked { Env.default with fz16 := false } a = a :=
    unpacked_of_flushes_false (by simp [flushes, Env.default]) _
  have out : (fcvtPolicy .default).flushOutput dst = none := by
    change flushOutput .default dst = none
    simp [flushOutput, Env.default]
  rw [fcvt_table .default rfl, X86Float.Spec.convert_table]
  simp only [unpack]
  cases a.isNaN with
  | true => rfl
  | false =>
    cases a.isInf with
    | true => rfl
    | false => exact IEEEFloat.Core.policy_finite_fst out _ _ _

/-- Single to double precision. The default `FCVT` result includes the exact payload. -/
theorem aarch64_widen (x : Binary32) :
    (Spec.fcvt .default .binary32 .binary64 (Binary32.bits x).toBitVec).1 =
      (widen x).toBitVec :=
  (AArch64.fcvt_eq .binary32 .binary64 _).trans (sse_widen x)

/-- Double to single precision. The low 29 bits of a NaN payload are dropped. -/
theorem aarch64_narrow (x : Binary64) :
    (Spec.fcvt .default .binary64 .binary32 (Binary64.bits x).toBitVec).1 =
      (narrow x).toBitVec :=
  (AArch64.fcvt_eq .binary64 .binary32 _).trans (sse_narrow x)

variable {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first : Clight.Ident}

/-- Every execution of the widening header returns the exact `FCVT` word. -/
theorem total_aarch64_widen :
    TotalCorrect (clightSystem program runtime (FloatHeaderClight.ofFloat32 first))
      (clightCallInputs program runtime (fun x => [Binary32.value (Binary32.bits x)]))
      (clightOutputs program runtime Binary64.value Binary64.value_injective)
      (fun x => UInt64.ofBitVec
        (Spec.fcvt .default .binary32 .binary64 (Binary32.bits x).toBitVec).1) := by
  simp only [aarch64_widen]
  exact total_widen

/-- Every execution of the narrowing header returns the exact `FCVT` word. -/
theorem total_aarch64_narrow :
    TotalCorrect (clightSystem program runtime (FloatHeaderClight.toFloat32 first))
      (clightCallInputs program runtime (fun x => [Binary64.value (Binary64.bits x)]))
      (clightOutputs program runtime Binary32.value Binary32.value_injective)
      (fun x => UInt32.ofBitVec
        (Spec.fcvt .default .binary64 .binary32 (Binary64.bits x).toBitVec).1) := by
  simp only [aarch64_narrow]
  exact total_narrow

end CertiLean.IEEE
