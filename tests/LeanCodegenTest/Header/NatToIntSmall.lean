/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatToInt
import LeanCodegen.Tactic.Axioms

/-!
# `lean_nat_to_int` on a small tagged word in a checked program

Scope: `Tactic.Header.NatToInt.computes_natToInt_small`.

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox` (`Clight1Header.unboxFunction` at the generated-main identifiers) and the
  Clight1 `lean_nat_to_int` at the identifiers `NatToIntClight.sliceIdentifiers`.
* `natToInt_computes`: at every runtime `IsScalarRuntimeLayer.extend base`, `lean_nat_to_int` has an
  execution returning `taggedWord n` on `taggedWord n` for every `n < 2 ^ 31`: the premises of
  `computes_natToInt_small` hold at that program and runtime (the satisfiability instance).

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.NatToIntSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.NatToInt
open LeanCodegen.EmitC.NatToIntClight (clight1NatToIntFunction)

/-- The generated-main header identifiers. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Laws.GeneratedMain.Clight1Execution.ids

/-- The identifiers `1` to `9` of `lean_nat_to_int` and the functions it calls. -/
abbrev ids : NatToIntClight.Identifiers := NatToIntClight.sliceIdentifiers

/-- The identifier of `lean_nat_to_int`, distinct from those of `ids`. -/
abbrev natToIntId : Clight.Ident := .bit0 (.bit1 (.bit0 .one))

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox` and
`lean_nat_to_int`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function
        (AdaptedHeader.isScalarFundef (InlineHeaderClight.objectPointerType headerIds))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (natToIntId, .function (.internal
        (clight1NatToIntFunction (InlineHeaderClight.objectPointerType headerIds) ids)))]
  publicNames := []
  main := natToIntId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_natToInt_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, `lean_nat_to_int` of `testProgram` has an execution returning
`taggedWord n` on `taggedWord n` for every `n < 2 ^ 31`. The statement is `Computes`: for every
initial memory there exists a final memory preserving its existing blocks such that, for every
continuation, some finite execution returns the stated value to `continuation.callContinuation` in
that final memory. -/
theorem natToInt_computes (base : Interface) {n : Nat} (small : n < 2 ^ 31) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1NatToIntFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord n)] (.long (taggedWord n)) :=
  computes_natToInt_small (by decide) ⟨by decide, .head _, by decide⟩
    ⟨by decide, .tail _ (.head _), by decide⟩ (IsScalarRuntimeLayer.includes_extend base) small

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natToInt_computes

end LeanCodegenTest.Header.NatToIntSmall
