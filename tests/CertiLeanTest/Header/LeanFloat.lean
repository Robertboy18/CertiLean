/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.LeanFloat
import CertiLean.Simulation.Dispatcher

/-!
# Tests for the `double` functions at Lean's `Float`

The link of the binary64 operations to `Float` holds for the floats the bits read as, not for the
bits: `inf + -inf` is a NaN, `FloatFormat.add` returns CompCert's x86-64 default NaN (sign bit set)
and `Float.toBits` of the NaN of `Float` is the canonical NaN (sign bit clear), so results encoded
as the `double` `Float.toBits c` (one value per result) are not what `lean_float_add` returns
(`not_totalCorrect_add_toBits`: no total correctness with that encoding), while both bit patterns read as
the same `Float` (`FloatRep`). The total correctness theorems of
`lean_float_add` and `lean_float_decLt` are instantiated with the runtime of the closed theorems,
`EndToEnd.dispatcher`. The comparisons on concrete bits: `-inf < inf`, and the default NaN is not
`==` to itself (`Float.beq` is not reflexive), both through `Binary64.less_eq_lt` and
`Binary64.equal_eq_beq`. `lean_float_negate` flips the sign bit of the canonical NaN, while the bits
of the negation of its `Float` are the canonical NaN (`neg_bits_ne`); the floats agree
(`Binary64.ofBits_neg`), and its total correctness theorem is instantiated with `EndToEnd.dispatcher`.
The signed conversions to `double` at the parameter identifier `1` on the bits of `-1` (`255`,
`65535`, `4294967295` and `18446744073709551615`) return the bits of `Int8.toFloat (-1)` to
`Int64.toFloat (-1)`, which are the bits `13830554455654793216` of `-1.0`.
The total correctness theorems of `lean_float_add`, `lean_float_sub`, `lean_float_mul`, `lean_float_div`
and `lean_float_negate` are the five rows of `@[header_total]`, and the attribute rejects four
wrong rows (section `Rows`).
-/

namespace CertiLeanTest.Header.LeanFloat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim
open CertiLean.EmitC
open CertiLean.Tactic.Header.LeanFloat

/-- The bits of `inf`. -/
def infBits : UInt64 := 0x7ff0000000000000

/-- The bits of `-inf`. -/
def negInfBits : UInt64 := 0xfff0000000000000

/-- `lean_float_add` on `inf` and `-inf` returns the default NaN of CompCert on x86-64. -/
theorem add_inf_negInf : FloatFormat.add infBits negInfBits = Binary64.defaultNaN := by decide

/-- The bits of `Float.ofBits infBits + Float.ofBits negInfBits` are the canonical NaN. -/
theorem toBits_add_inf_negInf :
    (Float.ofBits infBits + Float.ofBits negInfBits).toBits = 0x7ff8000000000000 := by decide

/-- So the bits differ: `Float.toBits` does not encode the results of `lean_float_add`. -/
theorem add_bits_ne :
    FloatFormat.add infBits negInfBits ≠ (Float.ofBits infBits + Float.ofBits negInfBits).toBits
        := by
  rw [add_inf_negInf, toBits_add_inf_negInf]; decide

/-- The floats agree (`Binary64.ofBits_add`). -/
theorem add_floats_eq :
    Float.ofBits (FloatFormat.add infBits negInfBits) =
      Float.ofBits infBits + Float.ofBits negInfBits :=
  Binary64.ofBits_add infBits negInfBits

/-- `lean_float_add` with total correctness at `Float.add` in every program with the runtime of the closed
theorems (`EndToEnd.dispatcher`), with the parameter identifiers `1` and `2`. -/
theorem totalCorrect_add_dispatcher (program : CheckedProgram) :
    TotalCorrect
      (clightSystem program (CertiLean.EndToEnd.dispatcher program)
        (FloatHeaderClight.add .one (.bit0 .one)))
      ((clightValueInputs _ _ FloatPairRep floatPairRep_covers).atCalls fun _ _ h => h)
      (clightValueOutputs _ _ FloatRep floatRep_distinguishes)
      (fun a : Float × Float => a.1 + a.2) :=
  totalCorrect_add (by decide)

/-- `Float.toBits` is injective: the one `double` `Float.toBits c` per result `c`. -/
theorem toBitsValue_injective (c c' : Float)
    (h : Concrete.Value.float c.toBits = .float c'.toBits) : c = c' := by
  injection h with h
  rw [← ofBits_toBits c, ← ofBits_toBits c', h]

/-- **Negative: `lean_float_add` is not total correctness for results encoded by `Float.toBits`.** On the
bits of `inf` and `-inf` the call returns `Binary64.defaultNaN`, which is not the `Float.toBits` of
`inf + -inf`, so the outputs need the relation `FloatRep`. -/
theorem not_totalCorrect_add_toBits (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) :
    ¬ TotalCorrect (clightSystem program runtime (FloatHeaderClight.add .one (.bit0 .one)))
      (clightCallInputs program runtime fun a : Float × Float =>
        [.float a.1.toBits, .float a.2.toBits])
      (clightOutputs program runtime (fun c : Float => .float c.toBits) toBitsValue_injective)
      (fun a => a.1 + a.2) := by
  intro ⟨correct, _⟩
  have hinf : (Float.ofBits infBits).toBits = infBits := by decide
  have hneg : (Float.ofBits negInfBits).toBits = negInfBits := by decide
  obtain ⟨finalMemory, _, run⟩ :=
    CertiLean.Tactic.Header.Float.computes_add (program := program) (runtime := runtime)
      (first := .one) (second := .bit0 .one) (by decide) infBits negInfBits Memory.empty
  obtain ⟨traces, steps⟩ := run .stop
  have ends := clightSystem_ends_of_steps
    (x := ⟨[.float infBits, .float negInfBits], Memory.empty, .stop⟩) trivial rfl .calling steps
  have hrep := correct (Float.ofBits infBits, Float.ofBits negInfBits)
    ⟨[.float infBits, .float negInfBits], Memory.empty, .stop⟩
    ⟨show [Concrete.Value.float infBits, .float negInfBits] =
        [.float (Float.ofBits infBits).toBits, .float (Float.ofBits negInfBits).toBits] by
      rw [hinf, hneg], trivial⟩ _ ends
  injection hrep with hbits
  exact add_bits_ne hbits

/-- `lean_float_decLt` with total correctness at `Float.lt` in every program with the runtime of the closed
theorems (`EndToEnd.dispatcher`), with the parameter identifiers `1` and `2`. -/
theorem totalCorrect_lt_dispatcher (program : CheckedProgram) :
    TotalCorrect
      (clightSystem program (CertiLean.EndToEnd.dispatcher program)
        (FloatHeaderClight.decLt .one (.bit0 .one)))
      ((clightValueInputs _ _ FloatPairRep floatPairRep_covers).atCalls fun _ _ h => h)
      (clightOutputs _ _ (fun b : Bool => .int b.toUInt8.toUInt32) boolValue_injective)
      (fun a : Float × Float => a.1.lt a.2) :=
  totalCorrect_lt (by decide)

/-- `-inf < inf` on the floats the bits read as, from `FloatFormat.less` by `Binary64.less_eq_lt`.
-/
theorem lt_negInf_inf : (Float.ofBits negInfBits).lt (Float.ofBits infBits) = true := by
  rw [← Binary64.less_eq_lt]; decide

/-- The default NaN is not `==` to itself, from `FloatFormat.equal` by `Binary64.equal_eq_beq`. -/
theorem beq_defaultNaN :
    (Float.ofBits Binary64.defaultNaN == Float.ofBits Binary64.defaultNaN) = false := by
  rw [← Binary64.equal_eq_beq]; decide

/-- The bits of the canonical NaN, `Float.toBits` of the NaN of `Float`. -/
def canonicalNaNBits : UInt64 := 0x7ff8000000000000

/-- `lean_float_negate` on the canonical NaN returns the default NaN of CompCert on x86-64. -/
theorem neg_canonicalNaN : FloatFormat.neg canonicalNaNBits = Binary64.defaultNaN := by decide

/-- The bits of `-Float.ofBits canonicalNaNBits` are the canonical NaN. -/
theorem toBits_neg_canonicalNaN :
    (-Float.ofBits canonicalNaNBits).toBits = canonicalNaNBits := by decide

/-- So the bits differ: `Float.toBits` does not encode the results of `lean_float_negate`. -/
theorem neg_bits_ne : FloatFormat.neg canonicalNaNBits ≠ (-Float.ofBits canonicalNaNBits).toBits
    := by
  rw [neg_canonicalNaN, toBits_neg_canonicalNaN]; decide

/-- The floats agree (`Binary64.ofBits_neg`). -/
theorem neg_floats_eq :
    Float.ofBits (FloatFormat.neg canonicalNaNBits) = -Float.ofBits canonicalNaNBits :=
  Binary64.ofBits_neg canonicalNaNBits

/-- `lean_float_negate` with total correctness at `Float.neg` in every program with the runtime of the closed
theorems (`EndToEnd.dispatcher`), with the parameter identifier `1`. -/
theorem totalCorrect_neg_dispatcher (program : CheckedProgram) :
    TotalCorrect
      (clightSystem program (CertiLean.EndToEnd.dispatcher program)
        (FloatHeaderClight.negate .one))
      ((clightValueInputs _ _ FloatArgRep floatArgRep_covers).atCalls fun _ _ h => h)
      (clightValueOutputs _ _ FloatRep floatRep_distinguishes)
      (fun a : Float => -a) :=
  totalCorrect_neg

#print axioms Binary64.ofBits_add
#print axioms Binary64.ofBits_sub
#print axioms Binary64.ofBits_mul
#print axioms Binary64.ofBits_div
#print axioms totalCorrect_add
#print axioms totalCorrect_sub
#print axioms totalCorrect_mul
#print axioms totalCorrect_div
#print axioms add_bits_ne
#print axioms not_totalCorrect_add_toBits
#print axioms totalCorrect_add_dispatcher
#print axioms totalCorrect_beq
#print axioms totalCorrect_lt
#print axioms totalCorrect_le
#print axioms totalCorrect_lt_dispatcher
#print axioms lt_negInf_inf
#print axioms beq_defaultNaN
#print axioms CertiLean.Tactic.Header.UInt32.computes_toFloat
#print axioms CertiLean.Tactic.Header.Float.computes_decLt_toBits
#print axioms Binary64.ofBits_neg
#print axioms totalCorrect_neg
#print axioms neg_bits_ne
#print axioms totalCorrect_neg_dispatcher

section Signed

open CertiLean.Runtime.Header.Inline

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

/-- The bits of `-1.0`. -/
def minusOneBits : UInt64 := 13830554455654793216

example : Computes program runtime (FloatHeaderClight.ofInt8 .one) [.int 255]
    (.float (Int8.toFloat (-1)).toBits) :=
  CertiLean.Tactic.Header.Int8.computes_toFloat (-1)

example : Computes program runtime (FloatHeaderClight.ofInt16 .one) [.int 65535]
    (.float (Int16.toFloat (-1)).toBits) :=
  CertiLean.Tactic.Header.Int16.computes_toFloat (-1)

example : Computes program runtime (FloatHeaderClight.ofInt32 .one) [.int 4294967295]
    (.float (Int32.toFloat (-1)).toBits) :=
  CertiLean.Tactic.Header.Int32.computes_toFloat (-1)

example : Computes program runtime (FloatHeaderClight.ofInt64 .one) [.long 18446744073709551615]
    (.float (Int64.toFloat (-1)).toBits) :=
  CertiLean.Tactic.Header.Int64.computes_toFloat (-1)

example : (Int8.toFloat (-1)).toBits = minusOneBits := by decide +kernel

example : (Int64.toFloat (-1)).toBits = minusOneBits := by decide +kernel

end Signed

section Rows

/-! The total correctness header rows (`@[header_total]`): the five of `Tactic.Header.LeanFloat`, and the
attribute rejects a C function that is not the `@[extern]` name of the function, a conclusion whose
function is not the function, a hypothesis that does not hold at distinct identifiers, and a
theorem that is not a `TotalCorrect` statement; none of these is registered. -/

open Lean
open CertiLean.Tactic.Header

/--
info: [Float.add lean_float_add CertiLean.Tactic.Header.LeanFloat.totalCorrect_add, Float.sub lean_float_sub CertiLean.Tactic.Header.LeanFloat.totalCorrect_sub, Float.mul lean_float_mul CertiLean.Tactic.Header.LeanFloat.totalCorrect_mul, Float.div lean_float_div CertiLean.Tactic.Header.LeanFloat.totalCorrect_div, Float.neg lean_float_negate CertiLean.Tactic.Header.LeanFloat.totalCorrect_neg]
-/
#guard_msgs in
run_meta do
  IO.println ((totalRowExtension.getState (← getEnv)).toList.map fun row =>
    s!"{row.function} {row.symbol} {row.total}")

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second : Clight.Ident}

/-- error: Float.add is not implemented by the C function lean_float_sub -/
#guard_msgs in
@[header_total Float.add "lean_float_sub"]
theorem wrongSymbol (distinct : first ≠ second) :
    TotalCorrect (clightSystem program runtime (FloatHeaderClight.add first second))
      ((clightValueInputs program runtime FloatPairRep floatPairRep_covers).atCalls
        fun _ _ h => h)
      (clightValueOutputs program runtime FloatRep floatRep_distinguishes)
      (fun a : Float × Float => a.1 + a.2) :=
  totalCorrect_add distinct

/--
error: the function of the conclusion of CertiLeanTest.Header.LeanFloat.wrongFunction is not Float.sub applied to the components of its argument
-/
#guard_msgs in
@[header_total Float.sub "lean_float_sub"]
theorem wrongFunction (distinct : first ≠ second) :
    TotalCorrect (clightSystem program runtime (FloatHeaderClight.add first second))
      ((clightValueInputs program runtime FloatPairRep floatPairRep_covers).atCalls
        fun _ _ h => h)
      (clightValueOutputs program runtime FloatRep floatRep_distinguishes)
      (fun a : Float × Float => a.1 + a.2) :=
  totalCorrect_add distinct

/--
error: the hypothesis first =
  second of CertiLeanTest.Header.LeanFloat.vacuous is not decided true at the distinct identifiers 1, 2, …, so the row may be vacuous
-/
#guard_msgs in
@[header_total Float.add "lean_float_add"]
theorem vacuous (same : first = second) (distinct : first ≠ second) :
    TotalCorrect (clightSystem program runtime (FloatHeaderClight.add first second))
      ((clightValueInputs program runtime FloatPairRep floatPairRep_covers).atCalls
        fun _ _ h => h)
      (clightValueOutputs program runtime FloatRep floatRep_distinguishes)
      (fun a : Float × Float => a.1 + a.2) :=
  totalCorrect_add distinct

/-- error: the conclusion of CertiLeanTest.Header.LeanFloat.notTotal is not a `TotalCorrect` statement -/
#guard_msgs in
@[header_total Float.add "lean_float_add"]
theorem notTotal : True := trivial

/--
info: 5
(some CertiLean.Tactic.Header.LeanFloat.totalCorrect_add)
none
-/
#guard_msgs in
run_meta do
  IO.println ((totalRowExtension.getState (← getEnv)).size)
  IO.println (← headerTotalTheorem? `Float.add "lean_float_add")
  IO.println (← headerTotalTheorem? `Float.add "lean_float_sub")

end Rows

end CertiLeanTest.Header.LeanFloat
