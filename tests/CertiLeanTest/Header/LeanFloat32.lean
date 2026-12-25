/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.LeanFloat32

/-!
# Tests for the `float` functions at Lean's `Float32`

As at binary64, `lean_float32_add` on `inf` and `-inf` returns CompCert's x86-64 default NaN of
binary32 (sign bit set), whose bits differ from the bits `Float32.toBits` of the NaN of `Float32`,
while both read as the same `Float32` (`Binary32.ofBits_add`). The total correctness theorem of
`lean_float32_add` holds at the parameter identifiers `1` and `2` (the premise
`first ≠ second` is decided). The total correctness header rows of `lean_float32_add`,
`lean_float32_sub`, `lean_float32_mul`, `lean_float32_div` and `lean_float32_negate`
(`@[header_total]`, `Tactic.Header.LeanFloat32`) are registered after the five of `Float`, and the
attribute rejects a binary32 row whose C function is not the `@[extern]` name of the function and
one whose hypothesis does not hold at distinct identifiers (section `Rows`).
-/

namespace CertiLeanTest.Header.LeanFloat32

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim
open CertiLean.EmitC
open CertiLean.Tactic.Header.LeanFloat32

/-- The bits of `inf` at binary32. -/
def infBits : UInt32 := 0x7f800000

/-- The bits of `-inf` at binary32. -/
def negInfBits : UInt32 := 0xff800000

/-- `lean_float32_add` on `inf` and `-inf` returns the default NaN of CompCert on x86-64. -/
theorem add_inf_negInf : FloatFormat.add infBits negInfBits = Binary32.defaultNaN := by decide

/-- The bits of `Float32.ofBits infBits + Float32.ofBits negInfBits` are the canonical NaN. -/
theorem toBits_add_inf_negInf :
    (Float32.ofBits infBits + Float32.ofBits negInfBits).toBits = 0x7fc00000 := by decide

/-- So the bits differ: `Float32.toBits` does not encode the results of `lean_float32_add`. -/
theorem add_bits_ne :
    FloatFormat.add infBits negInfBits ≠
      (Float32.ofBits infBits + Float32.ofBits negInfBits).toBits := by
  rw [add_inf_negInf, toBits_add_inf_negInf]; decide

/-- The floats agree (`Binary32.ofBits_add`). -/
theorem add_floats_eq :
    Float32.ofBits (FloatFormat.add infBits negInfBits) =
      Float32.ofBits infBits + Float32.ofBits negInfBits :=
  Binary32.ofBits_add infBits negInfBits

/-- `lean_float32_add` with total correctness at `Float32.add` in every program and runtime interface, with the
parameter identifiers `1` and `2`. -/
theorem totalCorrect_add_one_two (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect
      (clightSystem program runtime (Float32HeaderClight.add .one (.bit0 .one)))
      ((clightValueInputs _ _ Float32PairRep float32PairRep_covers).atCalls fun _ _ h => h)
      (clightValueOutputs _ _ Float32Rep float32Rep_distinguishes)
      (fun a : Float32 × Float32 => a.1 + a.2) :=
  totalCorrect_add (by decide)

section Rows

/-! The total correctness header rows of `Float32` (`@[header_total]`), and two binary32 rows the attribute
rejects: a C function that is not the `@[extern]` name of the function, and a hypothesis that does
not hold at distinct identifiers; neither is registered. -/

open Lean
open CertiLean.Tactic.Header

/--
info: [Float32.add lean_float32_add CertiLean.Tactic.Header.LeanFloat32.totalCorrect_add, Float32.sub lean_float32_sub CertiLean.Tactic.Header.LeanFloat32.totalCorrect_sub, Float32.mul lean_float32_mul CertiLean.Tactic.Header.LeanFloat32.totalCorrect_mul, Float32.div lean_float32_div CertiLean.Tactic.Header.LeanFloat32.totalCorrect_div, Float32.neg lean_float32_negate CertiLean.Tactic.Header.LeanFloat32.totalCorrect_neg]
-/
#guard_msgs in
run_meta do
  let rows := (totalRowExtension.getState (← getEnv)).toList.filter fun row =>
    row.function.getPrefix == `Float32
  IO.println (rows.map fun row => s!"{row.function} {row.symbol} {row.total}")

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second : Clight.Ident}

/-- error: Float32.add is not implemented by the C function lean_float32_sub -/
#guard_msgs in
@[header_total Float32.add "lean_float32_sub"]
theorem wrongSymbol (distinct : first ≠ second) :
    TotalCorrect (clightSystem program runtime (Float32HeaderClight.add first second))
      ((clightValueInputs program runtime Float32PairRep float32PairRep_covers).atCalls
        fun _ _ h => h)
      (clightValueOutputs program runtime Float32Rep float32Rep_distinguishes)
      (fun a : Float32 × Float32 => a.1 + a.2) :=
  totalCorrect_add distinct

/--
error: the hypothesis first =
  second of CertiLeanTest.Header.LeanFloat32.vacuous is not decided true at the distinct identifiers 1, 2, …, so the row may be vacuous
-/
#guard_msgs in
@[header_total Float32.add "lean_float32_add"]
theorem vacuous (same : first = second) (distinct : first ≠ second) :
    TotalCorrect (clightSystem program runtime (Float32HeaderClight.add first second))
      ((clightValueInputs program runtime Float32PairRep float32PairRep_covers).atCalls
        fun _ _ h => h)
      (clightValueOutputs program runtime Float32Rep float32Rep_distinguishes)
      (fun a : Float32 × Float32 => a.1 + a.2) :=
  totalCorrect_add distinct

/--
info: 10
(some CertiLean.Tactic.Header.LeanFloat32.totalCorrect_add)
none
-/
#guard_msgs in
run_meta do
  IO.println ((totalRowExtension.getState (← getEnv)).size)
  IO.println (← headerTotalTheorem? `Float32.add "lean_float32_add")
  IO.println (← headerTotalTheorem? `Float32.add "lean_float32_sub")

end Rows

end CertiLeanTest.Header.LeanFloat32
