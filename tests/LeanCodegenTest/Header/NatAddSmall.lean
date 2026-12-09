/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatAdd
import LeanCodegen.Tactic.Header.NatArithFast
import LeanCodegen.Tactic.Axioms

/-!
# `lean_nat_add` on two small tagged words in a checked program

Scope: `Tactic.Header.NatAdd.computes_natAdd_small` and `computes_usizeToNat_small`.

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox` (`Clight1Header.unboxFunction` at the generated programs' inline header
  identifiers), the Clight1 `lean_usize_to_nat` and `lean_box` of LP64 and the Clight1
  `lean_nat_add` at the identifiers `ids`.
* `usizeToNat_computes`: at every runtime, `lean_usize_to_nat` of `testProgram` has an execution
  returning `taggedWord n.toNat` on every word `n < 2 ^ 63`: the premises of
  `computes_usizeToNat_small` hold at that program (its satisfiability instance).
* `natAdd_computes`: at every runtime `IsScalarRuntimeLayer.extend base`, `lean_nat_add` has an
  execution returning `taggedWord (a + b)` on `taggedWord a` and `taggedWord b` for every `a` and
  `b` with `a + b < 2 ^ 63`: the premises of `computes_natAdd_small` hold at that program and
  runtime (its satisfiability instance).
* `natAdd_inline_computes`: the premises of `NatArithFast.computes_natAdd_inline_fast` hold at
  that program and runtime: on the fast path of `NatArith.add.Inline` on the tagged `3` and `5`,
  `lean_nat_add` has an execution returning the tagged `8`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.NatAddSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.NatAdd
open LeanCodegen.EmitC.NatAddClight (clight1NatAddFunction)

/-- The inline header identifiers of the generated programs. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The identifiers `1` to `13` of `lean_nat_add` and the functions it calls. -/
abbrev ids : NatAddClight.Identifiers where
  isScalar := .one
  unbox := .bit0 .one
  usizeToNat := .bit1 .one
  big := .bit0 (.bit0 .one)
  first := .bit1 (.bit0 .one)
  second := .bit0 (.bit1 .one)
  firstUnboxTemporary := .bit1 (.bit1 .one)
  secondUnboxTemporary := .bit0 (.bit0 (.bit0 .one))
  sumTemporary := .bit1 (.bit0 (.bit0 .one))
  callTemporary := .bit0 (.bit1 (.bit0 .one))
  firstScalarTemporary := .bit1 (.bit1 (.bit0 .one))
  scalarsTemporary := .bit0 (.bit0 (.bit1 .one))
  secondScalarTemporary := .bit1 (.bit0 (.bit1 .one))

/-- The identifiers of the Clight1 `lean_usize_to_nat` (`lean_usize_to_nat` at `ids.usizeToNat`,
the others `15` to `19`). -/
abbrev literalIds : LiteralInlineClight.Identifiers where
  usizeToNat := ids.usizeToNat
  unsignedToNat := .bit1 (.bit1 (.bit1 .one))
  parameter := .bit0 (.bit0 (.bit0 (.bit0 .one)))
  bigUSizeToNat := .bit1 (.bit0 (.bit0 (.bit0 .one)))
  firstCallTemporary := .bit0 (.bit1 (.bit0 (.bit0 .one)))
  secondCallTemporary := .bit1 (.bit1 (.bit0 (.bit0 .one)))

/-- The identifiers of the Clight1 `lean_box` (`lean_box` at `14`, its parameter `20`). -/
abbrev boxIds : InitializationHeaderClight.Identifiers where
  box := .bit0 (.bit1 (.bit1 .one))
  boxParameter := .bit0 (.bit0 (.bit1 (.bit0 .one)))
  mkOk := .bit1 (.bit0 (.bit1 (.bit0 .one)))
  mkOkParameter := .bit0 (.bit1 (.bit1 (.bit0 .one)))
  mkOkResult := .bit1 (.bit1 (.bit1 (.bit0 .one)))
  mkOkAllocTemporary := .bit0 (.bit0 (.bit0 (.bit1 .one)))
  allocCtor := .bit1 (.bit0 (.bit0 (.bit1 .one)))
  ctorSet := .bit0 (.bit1 (.bit0 (.bit1 .one)))

/-- The identifier of `lean_nat_add`, distinct from the others. -/
abbrev natAddId : Clight.Ident := .bit1 (.bit1 (.bit0 (.bit1 .one)))

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`, the Clight1
`lean_usize_to_nat` and `lean_box` of LP64 and `lean_nat_add`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function
        (AdaptedHeader.isScalarFundef (InlineHeaderClight.objectPointerType headerIds))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.usizeToNat, .function (.internal
        (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context boxIds literalIds))),
      (boxIds.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (natAddId, .function (.internal
        (clight1NatAddFunction (InlineHeaderClight.objectPointerType headerIds) ids)))]
  publicNames := []
  main := natAddId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_usizeToNat_small`.** At every runtime,
`lean_usize_to_nat` of `testProgram` has an execution returning `taggedWord n.toNat` on every word
`n` with `n.toNat < 2 ^ 63`. The statement is `Computes`: for every initial memory there exists a
final memory preserving its existing blocks such that, for every continuation, some finite execution
returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem usizeToNat_computes (runtime : Interface) {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    Computes testProgram runtime
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context boxIds literalIds)
      [.long n] (.long (taggedWord n.toNat)) :=
  computes_usizeToNat_small boxIds (by decide) (by decide)
    ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩ small

/-- **The satisfiability instance of `computes_natAdd_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, `lean_nat_add` of `testProgram` has an execution returning
`taggedWord (a + b)` on `taggedWord a` and `taggedWord b` for every `a` and `b` with
`a + b < 2 ^ 63`. The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem natAdd_computes (base : Interface) {a b : Nat} (sumSmall : a + b < 2 ^ 63) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1NatAddFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] (.long (taggedWord (a + b))) :=
  computes_natAdd_small boxIds (literalIds := literalIds) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, .head _, by decide⟩
    (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    rfl (IsScalarRuntimeLayer.includes_extend base) sumSmall

/-- **The satisfiability instance of `computes_natAdd_inline_fast`.** At every runtime
`IsScalarRuntimeLayer.extend base`, from every memory, on the fast path of `NatArith.add.Inline` on
the tagged `3` and `5`, `lean_nat_add` of `testProgram` has an execution returning the tagged
`8`. -/
theorem natAdd_inline_computes (base : Interface) (memory : Memory.State) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1NatAddFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord 3), .long (taggedWord 5)] (.long (taggedWord 8)) :=
  LeanCodegen.Tactic.Header.NatArithFast.computes_natAdd_inline_fast boxIds
    (literalIds := literalIds) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, .head _, by decide⟩
    (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    rfl (IsScalarRuntimeLayer.includes_extend base) (memory := memory) (finalMemory := memory)
    ⟨_, _, _, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms usizeToNat_computes natAdd_computes natAdd_inline_computes

end LeanCodegenTest.Header.NatAddSmall
