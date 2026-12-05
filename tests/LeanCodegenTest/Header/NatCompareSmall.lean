/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatCompare
import LeanCodegen.Tactic.Axioms

/-!
# The `Nat` and `Int` comparisons on two small tagged words in a checked program

Scope: `Tactic.Header.NatCompare.computes_intDec_small`, `computes_natDec_small` and
`computes_natTest_small`.

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox` (`Clight1Header.unboxFunction` at the generated-main identifiers),
  `lean_scalar_to_int`, and three comparisons with their `dec` wrappers: `lean_int_lt` (fast path
  on the two `int`s of `lean_scalar_to_int`) at the identifiers `NatCompareClight.sliceIdentifiers`,
  and `lean_nat_le` and `lean_int_eq` (fast path on the two words) at `natLeIds` and `intEqIds`.
* `intDecLt_computes`, `intDecEq_computes`: at every runtime `IsScalarRuntimeLayer.extend base`,
  `lean_int_dec_lt` and `lean_int_dec_eq` have executions returning the `uint8_t` of `a < b` and
  `a = b` on the scalar objects of two `Int`s between `-2 ^ 31` and `2 ^ 31`; `natDecLe_computes`:
  `lean_nat_dec_le` has an execution returning that of `m ≤ n` on the scalar objects of two `Nat`s
  below `Source.Model.bound`; `natTestLe_computes`: the same at `computes_natTest_small`, with the
  result `decide (m ≤ n)` of `Nat.decLe`. The premises of the three theorems hold at that program
  and runtime (the satisfiability instances).

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.NatCompareSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.NatCompare
open LeanCodegen.EmitC.NatCompareClight (clight1CompareFunction clight1DecFunction
  clight1ScalarToIntFunction)
open LeanCodegen.Source.Model (IntSmall intPayload bound)

/-- The generated-main header identifiers. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Laws.GeneratedMain.Clight1Execution.ids

/-- The identifiers `1` to `13` of `lean_int_lt` and the functions it calls. -/
abbrev ids : NatCompareClight.Identifiers := NatCompareClight.sliceIdentifiers

/-- The identifiers of `lean_nat_le`: those of `ids` with the comparison at `15`. -/
abbrev natLeIds : NatCompareClight.Identifiers :=
  { NatCompareClight.sliceIdentifiers with compare := .bit1 (.bit1 (.bit1 .one)) }

/-- The identifiers of `lean_int_eq`: those of `ids` with the comparison at `17`. -/
abbrev intEqIds : NatCompareClight.Identifiers :=
  { NatCompareClight.sliceIdentifiers with compare := .bit1 (.bit0 (.bit0 (.bit0 .one))) }

/-- The identifier `14` of `lean_int_dec_lt`. -/
abbrev intDecLtId : Clight.Ident := .bit0 (.bit1 (.bit1 .one))

/-- The identifier `16` of `lean_nat_dec_le`. -/
abbrev natDecLeId : Clight.Ident := .bit0 (.bit0 (.bit0 (.bit0 .one)))

/-- The identifier `18` of `lean_int_dec_eq`. -/
abbrev intDecEqId : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit0 .one)))

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`,
`lean_scalar_to_int`, `lean_int_lt`, `lean_int_dec_lt`, `lean_nat_le`, `lean_nat_dec_le`,
`lean_int_eq` and `lean_int_dec_eq`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function
        (AdaptedHeader.isScalarFundef (InlineHeaderClight.objectPointerType headerIds))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.scalarToInt, .function (.internal (clight1ScalarToIntFunction
        (InlineHeaderClight.objectPointerType headerIds) ids.unbox ids.first ids.callTemporary))),
      (ids.compare, .function (.internal
        (clight1CompareFunction .int .less (InlineHeaderClight.objectPointerType headerIds) ids))),
      (intDecLtId, .function (.internal
        (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) ids))),
      (natLeIds.compare, .function (.internal
        (clight1CompareFunction .word .lessEqual (InlineHeaderClight.objectPointerType headerIds)
          natLeIds))),
      (natDecLeId, .function (.internal
        (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) natLeIds))),
      (intEqIds.compare, .function (.internal
        (clight1CompareFunction .word .equal (InlineHeaderClight.objectPointerType headerIds)
          intEqIds))),
      (intDecEqId, .function (.internal
        (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) intEqIds)))]
  publicNames := []
  main := intDecLtId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_intDec_small` at the fast path `.int`.** At every
runtime `IsScalarRuntimeLayer.extend base`, `lean_int_dec_lt` of `testProgram` has an execution
returning the `uint8_t` of `a < b` on the scalar objects of two `Int`s `a` and `b` between `-2 ^ 31`
and `2 ^ 31`. The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem intDecLt_computes (base : Interface) {a b : Int} (smallA : IntSmall a)
    (smallB : IntSmall b) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord (intPayload a)),
        .long (taggedWord (intPayload b))]
      (.int (if decide (a < b) then 1 else 0)) :=
  computes_intDec_small .intLt rfl ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ⟨by decide, .head _, by decide⟩ (fun _ => ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩)
    (fun _ => ⟨by decide, .tail _ (.head _), by decide⟩)
    (IsScalarRuntimeLayer.includes_extend base) (by decide) (fun _ => by decide) smallA smallB

/-- **The satisfiability instance of `computes_intDec_small` at the fast path `.word`.** At every
runtime `IsScalarRuntimeLayer.extend base`, `lean_int_dec_eq` of `testProgram` has an execution
returning the `uint8_t` of `a = b` on the scalar objects of two `Int`s `a` and `b` between `-2 ^ 31`
and `2 ^ 31`. The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem intDecEq_computes (base : Interface) {a b : Int} (smallA : IntSmall a)
    (smallB : IntSmall b) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) intEqIds)
      [.long (taggedWord (intPayload a)),
        .long (taggedWord (intPayload b))]
      (.int (if decide (a = b) then 1 else 0)) :=
  computes_intDec_small .intEq rfl
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
      by decide⟩
    ⟨by decide, .head _, by decide⟩ (fun word => nomatch word) (fun word => nomatch word)
    (IsScalarRuntimeLayer.includes_extend base) (by decide) (fun word => nomatch word) smallA
    smallB

/-- **The satisfiability instance of `computes_natDec_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, `lean_nat_dec_le` of `testProgram` has an execution returning
the `uint8_t` of `m ≤ n` on the scalar objects `taggedWord m` and `taggedWord n` of two `Nat`s below
`Source.Model.bound`. The statement is `Computes`: for every initial memory there exists a final
memory preserving its existing blocks such that, for every continuation, some finite execution
returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem natDecLe_computes (base : Interface) {m n : Nat} (fitsM : m < bound)
    (fitsN : n < bound) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) natLeIds)
      [.long (taggedWord m), .long (taggedWord n)]
      (.int (if decide ((m : Int) ≤ n) then 1 else 0)) :=
  computes_natDec_small .le rfl
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩
    ⟨by decide, .head _, by decide⟩ (IsScalarRuntimeLayer.includes_extend base) (by decide) fitsM
    fitsN

/-- **The satisfiability instance of `computes_natTest_small`.**
At every runtime `IsScalarRuntimeLayer.extend base`, `lean_nat_dec_le` of `testProgram` has an
execution returning the `uint8_t` of `decide (m ≤ n)`, the `Bool` of `Nat.decLe`, on the scalar
objects `taggedWord m` and `taggedWord n` of two `Nat`s below `Source.Model.bound`. The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks such
that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem natTestLe_computes (base : Interface) {m n : Nat} (fitsM : m < bound)
    (fitsN : n < bound) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) natLeIds)
      [.long (taggedWord m), .long (taggedWord n)]
      (.int (if decide (m ≤ n) then 1 else 0)) :=
  computes_natTest_small .le rfl
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩
    ⟨by decide, .head _, by decide⟩ (IsScalarRuntimeLayer.includes_extend base) (by decide) fitsM
    fitsN

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms intDecLt_computes intDecEq_computes natDecLe_computes natTestLe_computes

end LeanCodegenTest.Header.NatCompareSmall
