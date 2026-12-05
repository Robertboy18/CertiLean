/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.UIntOfNat
import LeanCodegen.Tactic.Axioms

/-!
# `lean_uintN_of_nat` on a small tagged word in a checked program

Scope: `Tactic.Header.UIntOfNat.computes_uintOfNat_small`.

* `testProgram kind`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox` (`Clight1Header.unboxFunction` at the generated programs' inline header
  identifiers) and the Clight1 `lean_uintN_of_nat` of `kind` at the identifiers `ids`.
* `uintOfNat_computes`: at every kind and every runtime `IsScalarRuntimeLayer.extend base`,
  `lean_uintN_of_nat` of `testProgram kind` has an execution returning
  `Contract.OfNat.resultValue kind n` on `taggedWord n` for every `n < 2 ^ 63`: the premises of
  `computes_uintOfNat_small` hold at that program and runtime (the satisfiability instance, at each
  of the five kinds).
* `uint32OfNat_computes_65`: the instance of `lean_uint32_of_nat` (the C function of
  `Char.ofNatAux`, Init/Prelude.lean:3001 of Lean 4.35.0, which `Char.ofNat` calls) at `n = 65`,
  whose word is `65`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.UIntOfNatSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.UIntOfNat
open LeanCodegen.EmitC.OfNatClight (clight1OfNatFunction)

/-- The inline header identifiers of the generated programs. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The identifiers `1` to `10` of `lean_uintN_of_nat` and the functions it calls. -/
abbrev ids : OfNatClight.Identifiers where
  isScalar := .one
  unbox := .bit0 .one
  big := .bit1 .one
  argument := .bit0 (.bit0 .one)
  isScalarTemporary := .bit1 (.bit0 .one)
  resultTemporary := .bit0 (.bit1 .one)
  unboxTemporary := .bit1 (.bit1 .one)
  bigTemporary := .bit0 (.bit0 (.bit0 .one))
  intBig := .bit1 (.bit0 (.bit0 .one))
  intResult := .bit0 (.bit1 (.bit0 .one))

/-- The identifier of `lean_uintN_of_nat`, `11`, distinct from those of `ids`. -/
abbrev ofNatId : Clight.Ident := .bit1 (.bit1 (.bit0 .one))

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox` and the Clight1
`lean_uintN_of_nat` of `kind`. -/
def testInput (kind : LeanCodegen.Source.ScalarKind) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function
        (AdaptedHeader.isScalarFundef (InlineHeaderClight.objectPointerType headerIds))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ofNatId, .function (.internal
        (clight1OfNatFunction (Contract.OfNat.clightKind kind)
          (InlineHeaderClight.objectPointerType headerIds) ids)))]
  publicNames := []
  main := ofNatId

/-- The checked program of `testInput kind`. -/
def testProgram (kind : LeanCodegen.Source.ScalarKind) : CheckedProgram where
  input := testInput kind
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_uintOfNat_small`.** At every kind and every runtime
`IsScalarRuntimeLayer.extend base`, `lean_uintN_of_nat` of `testProgram kind` has an execution
returning `Contract.OfNat.resultValue kind n` on `taggedWord n` for every `n < 2 ^ 63`. The
statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem uintOfNat_computes (kind : LeanCodegen.Source.ScalarKind) (base : Interface) {n : Nat}
    (small : n < 2 ^ 63) :
    Computes (testProgram kind) (IsScalarRuntimeLayer.extend base)
      (clight1OfNatFunction (Contract.OfNat.clightKind kind)
        (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord n)] (Contract.OfNat.resultValue kind n) := by
  cases kind <;>
    exact computes_uintOfNat_small _ ⟨by decide, .head _, by decide⟩
      ⟨by decide, .tail _ (.head _), by decide⟩ (IsScalarRuntimeLayer.includes_extend base) small

/-- The instance of `uintOfNat_computes` for `lean_uint32_of_nat` at `n = 65`: the word is
`65`. -/
theorem uint32OfNat_computes_65 (base : Interface) :
    Computes (testProgram .uint32) (IsScalarRuntimeLayer.extend base)
      (clight1OfNatFunction (Contract.OfNat.clightKind .uint32)
        (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord 65)] (.int 65) :=
  uintOfNat_computes .uint32 base (n := 65) (by decide)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms uintOfNat_computes uint32OfNat_computes_65

end LeanCodegenTest.Header.UIntOfNatSmall
