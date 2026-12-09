/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatSub
import LeanCodegen.Tactic.Header.NatArithFast
import LeanCodegen.Tactic.Axioms

/-!
# `lean_nat_sub` on two small tagged words in a checked program

Scope: `Tactic.Header.NatSub.computes_natSub_small`.

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox` (`Clight1Header.unboxFunction` at the generated programs' inline header
  identifiers), the Clight1 `lean_box` of LP64 and the Clight1 `lean_nat_sub` at the identifiers
  `ids`.
* `natSub_computes`: at every runtime `IsScalarRuntimeLayer.extend base`, `lean_nat_sub` has an
  execution returning `taggedWord (a - b)` on `taggedWord a` and `taggedWord b` for every
  `a < 2 ^ 63` and `b < 2 ^ 63`: the premises of `computes_natSub_small` hold at that program and
  runtime (the satisfiability instance).
* `natSub_inline_computes`: the premises of `NatArithFast.computes_natSub_inline_fast` hold at
  that program and runtime: on the fast path of `NatArith.sub.Inline` on the tagged `3` and `5`,
  `lean_nat_sub` has an execution returning the tagged `0`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.NatSubSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.NatSub
open LeanCodegen.EmitC.NatSubClight (clight1NatSubFunction)

/-- The inline header identifiers of the generated programs. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The identifiers `1` to `16` of `lean_nat_sub` and the functions it calls. -/
abbrev ids : NatSubClight.Identifiers where
  isScalar := .one
  unbox := .bit0 .one
  box := .bit1 .one
  big := .bit0 (.bit0 .one)
  first := .bit1 (.bit0 .one)
  second := .bit0 (.bit1 .one)
  firstValue := .bit1 (.bit1 .one)
  secondValue := .bit0 (.bit0 (.bit0 .one))
  firstUnboxTemporary := .bit1 (.bit0 (.bit0 .one))
  secondUnboxTemporary := .bit0 (.bit1 (.bit0 .one))
  zeroTemporary := .bit1 (.bit1 (.bit0 .one))
  differenceTemporary := .bit0 (.bit0 (.bit1 .one))
  callTemporary := .bit1 (.bit0 (.bit1 .one))
  firstScalarTemporary := .bit0 (.bit1 (.bit1 .one))
  scalarsTemporary := .bit1 (.bit1 (.bit1 .one))
  secondScalarTemporary := .bit0 (.bit0 (.bit0 (.bit0 .one)))

/-- The identifiers of the Clight1 `lean_box` (`lean_box` at `ids.box`, its parameter `17`). -/
abbrev boxIds : InitializationHeaderClight.Identifiers where
  box := ids.box
  boxParameter := .bit1 (.bit0 (.bit0 (.bit0 .one)))
  mkOk := .bit0 (.bit1 (.bit0 (.bit0 .one)))
  mkOkParameter := .bit1 (.bit1 (.bit0 (.bit0 .one)))
  mkOkResult := .bit0 (.bit0 (.bit1 (.bit0 .one)))
  mkOkAllocTemporary := .bit1 (.bit0 (.bit1 (.bit0 .one)))
  allocCtor := .bit0 (.bit1 (.bit1 (.bit0 .one)))
  ctorSet := .bit1 (.bit1 (.bit1 (.bit0 .one)))

/-- The identifier of `lean_nat_sub`, distinct from those of `ids`. -/
abbrev natSubId : Clight.Ident := .bit0 (.bit0 (.bit0 (.bit1 .one)))

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`, the Clight1
`lean_box` of LP64 and `lean_nat_sub`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function
        (AdaptedHeader.isScalarFundef (InlineHeaderClight.objectPointerType headerIds))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (natSubId, .function (.internal
        (clight1NatSubFunction (InlineHeaderClight.objectPointerType headerIds) ids)))]
  publicNames := []
  main := natSubId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_natSub_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, `lean_nat_sub` of `testProgram` has an execution returning
`taggedWord (a - b)` on `taggedWord a` and `taggedWord b` for every `a < 2 ^ 63` and `b < 2 ^ 63`.
The statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem natSub_computes (base : Interface) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1NatSubFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] (.long (taggedWord (a - b))) :=
  computes_natSub_small boxIds (by decide) ⟨by decide, .head _, by decide⟩
    (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    rfl (IsScalarRuntimeLayer.includes_extend base) firstSmall secondSmall

/-- **The satisfiability instance of `computes_natSub_inline_fast`.** At every runtime
`IsScalarRuntimeLayer.extend base`, from every memory, on the fast path of `NatArith.sub.Inline` on
the tagged `3` and `5`, `lean_nat_sub` of `testProgram` has an execution returning the tagged
`0`. -/
theorem natSub_inline_computes (base : Interface) (memory : Memory.State) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1NatSubFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord 3), .long (taggedWord 5)] (.long (taggedWord 0)) :=
  LeanCodegen.Tactic.Header.NatArithFast.computes_natSub_inline_fast boxIds (by decide)
    ⟨by decide, .head _, by decide⟩ (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    rfl (IsScalarRuntimeLayer.includes_extend base) (memory := memory) (finalMemory := memory)
    ⟨_, _, _, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natSub_computes natSub_inline_computes

end LeanCodegenTest.Header.NatSubSmall
