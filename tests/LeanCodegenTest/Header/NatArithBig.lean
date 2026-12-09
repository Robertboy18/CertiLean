/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatArithBig
import LeanCodegenTest.Header.NatSubSmall
import LeanCodegenTest.Header.NatAddSmall
import LeanCodegen.Tactic.Axioms

/-!
# `lean_nat_add` and `lean_nat_sub` on a heap argument in checked programs, under the contracts

Scope: `Tactic.Header.NatArithBig.natAdd_big_callReturn` and
`Tactic.Header.NatArithBig.natSub_big_callReturn` (and so `big_callReturn`).

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the external of
  the contract of `lean_nat_big_add` and the Clight1 `lean_nat_add` at the identifiers `ids`.
* `testRuntime`: the runtime with the adapted `lean_is_scalar` and the contracts of
  `NatArith.family` at `MpzGhost.ofExtent`.
* `natAdd_big_returns`: the premises of `natAdd_big_callReturn` hold at that program and
  runtime, at the memory after an allocation that `ofExtent` reads as `2 ^ 63`: on the pointer to
  that block and the tagged word of every `b < 2 ^ 63`, `lean_nat_add` runs back to every caller
  with a result that `ofExtent` reads in the final memory as `2 ^ 63 + b`.
* `subProgram` and `natSub_big_returns`: the same for the Clight1 `lean_nat_sub` and
  `lean_nat_big_sub`, with `2 ^ 63 - b`.
* `fullSubProgram`, `natSub_tagged_returns` and `natSub_heap_returns`: the premises of
  `natSub_callReturn` hold at a program with the adapted `lean_is_scalar`, the header's
  `lean_unbox`, the Clight1 `lean_box`, the external of the contract of `lean_nat_big_sub` and
  `lean_nat_sub`: on the tagged words of every `a, b < 2 ^ 63` from every memory (the fast path),
  and on the block that `ofExtent` reads as `2 ^ 63` and the tagged word of every `b < 2 ^ 63`
  (the call of `lean_nat_big_sub`).
* `fullAddProgram`: a program with the adapted `lean_is_scalar`, the header's `lean_unbox`, the
  Clight1 `lean_usize_to_nat` and `lean_box` of LP64, the externals of the contracts of
  `lean_big_usize_to_nat` and `lean_nat_big_add`, and `lean_nat_add`.
* `usizeToNat_big_returns`: the premises of `usizeToNat_big_callReturn` hold there, on every word
  at or above `2 ^ 63` from every memory.
* `natAdd_overflow_returns`: the premises of `natAdd_overflow_callReturn` hold there, on the
  tagged words of every `a, b < 2 ^ 63` with `2 ^ 63 ≤ a + b`, from every memory.
* `natAdd_tagged_returns` and `natAdd_heap_returns`: the premises of `natAdd_callReturn` hold
  there, on the tagged words of every `a, b < 2 ^ 63`, and on the block that `ofExtent` reads as
  `2 ^ 63` and the tagged word of every `b < 2 ^ 63`.
-/

namespace LeanCodegenTest.Header.NatArithBig

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.NatArithBig
open LeanCodegen.EmitC.NatAddClight (clight1NatAddFunction)
open LeanCodegen.EmitC.NatSubClight (clight1NatSubFunction)

/-- The inline header identifiers of the generated programs. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The `lean_object *` of the inline header. -/
abbrev pointer : Clight.CType := InlineHeaderClight.objectPointerType headerIds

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

/-- The identifier of `lean_nat_add`, distinct from the others. -/
abbrev natAddId : Clight.Ident := .bit1 (.bit1 (.bit0 (.bit1 .one)))

/-- The program input of the adapted `lean_is_scalar`, the external of the contract of
`lean_nat_big_add` and `lean_nat_add`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (ids.big, .function (.external
        (Contract.NatArith.family.entry (.big .add)).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (natAddId, .function (.internal (clight1NatAddFunction pointer ids)))]
  publicNames := []
  main := natAddId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The runtime of `base` with the adapted `lean_is_scalar` and the contracts of
`NatArith.family` at `MpzGhost.ofExtent`. -/
abbrev testRuntime (base : Interface) : Interface :=
  externalUnion (IsScalarRuntimeLayer.extend base)
    (ContractLayer.Call Contract.NatArith.family.entries MpzGhost.ofExtent
      (IsScalarRuntimeLayer.extend base))

/-- **The satisfiability instance of `natAdd_big_callReturn`.** At `testRuntime base`, from
the memory after an allocation on `[0, 16 + code (2 ^ 63))`, whose block `MpzGhost.ofExtent` reads
as `2 ^ 63`, on the pointer to that block and the tagged word of `b < 2 ^ 63`, `lean_nat_add` of
`testProgram` runs back to every caller with a result that `ofExtent` reads in the final memory as
`2 ^ 63 + b`. -/
theorem natAdd_big_returns (base : Interface) (start : Memory.State) {b : Nat}
    (small : b < 2 ^ 63) :
    CallReturnsNat testProgram (testRuntime base) MpzGhost.ofExtent
      (clight1NatAddFunction pointer ids)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord b)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1 (2 ^ 63 + b) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natAdd_big_callReturn (program := testProgram) (runtime := testRuntime base)
    (ids := ids) (headerIds := headerIds) (by decide) ⟨by decide, .head _, by decide⟩
    ⟨by decide, .tail _ (.head _), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Or.inl ⟨_, _, rfl, rfl⟩) _ fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_, MpzGhost.natOf_taggedWord _ _ small⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natAdd_big_returns

/-- The identifiers `1` to `16` of `lean_nat_sub` and the functions it calls. -/
abbrev subIds : NatSubClight.Identifiers where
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

/-- The identifier of `lean_nat_sub`, distinct from those of `subIds`. -/
abbrev natSubId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit0 .one)))

/-- The program input of the adapted `lean_is_scalar`, the external of the contract of
`lean_nat_big_sub` and `lean_nat_sub`. -/
def subInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(subIds.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (subIds.big, .function (.external
        (Contract.NatArith.family.entry (.big .sub)).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (natSubId, .function (.internal (clight1NatSubFunction pointer subIds)))]
  publicNames := []
  main := natSubId

/-- The checked program of `subInput`. -/
def subProgram : CheckedProgram where
  input := subInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `natSub_big_callReturn`.** At `testRuntime base`, from
the memory after an allocation on `[0, 16 + code (2 ^ 63))`, whose block `MpzGhost.ofExtent` reads
as `2 ^ 63`, on the pointer to that block and the tagged word of `b < 2 ^ 63`, `lean_nat_sub` of
`subProgram` runs back to every caller with a result that `ofExtent` reads in the final memory as
`2 ^ 63 - b`. -/
theorem natSub_big_returns (base : Interface) (start : Memory.State) {b : Nat}
    (small : b < 2 ^ 63) :
    CallReturnsNat subProgram (testRuntime base) MpzGhost.ofExtent
      (clight1NatSubFunction pointer subIds)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord b)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1 (2 ^ 63 - b) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natSub_big_callReturn (program := subProgram) (runtime := testRuntime base)
    (ids := subIds) (headerIds := headerIds) (by decide) ⟨by decide, .head _, by decide⟩
    ⟨by decide, .tail _ (.head _), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Or.inl ⟨_, _, rfl, rfl⟩) _ fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_, MpzGhost.natOf_taggedWord _ _ small⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natSub_big_returns

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`, the Clight1
`lean_box` of LP64, the external of the contract of `lean_nat_big_sub` and `lean_nat_sub`. -/
def fullSubInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(subIds.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (subIds.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (subIds.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          NatSubSmall.boxIds))),
      (subIds.big, .function (.external
        (Contract.NatArith.family.entry (.big .sub)).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (NatSubSmall.natSubId, .function (.internal (clight1NatSubFunction pointer subIds)))]
  publicNames := []
  main := NatSubSmall.natSubId

/-- The checked program of `fullSubInput`. -/
def fullSubProgram : CheckedProgram where
  input := fullSubInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `natSub_callReturn` on the fast path.** At
`testRuntime base`, from every memory, on the tagged words of `a < 2 ^ 63` and `b < 2 ^ 63`,
`lean_nat_sub` of `fullSubProgram` runs back to every caller with a result that `ofExtent` reads
in the final memory as `a - b`. -/
theorem natSub_tagged_returns (base : Interface) (memory : Memory.State) {a b : Nat}
    (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    CallReturnsNat fullSubProgram (testRuntime base) MpzGhost.ofExtent
      (clight1NatSubFunction pointer subIds) [.long (taggedWord a), .long (taggedWord b)] memory
      (a - b) :=
  natSub_callReturn (program := fullSubProgram) (runtime := testRuntime base) (ids := subIds)
    (headerIds := headerIds) NatSubSmall.boxIds (by decide) ⟨by decide, .head _, by decide⟩
    (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    rfl ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed memory fun later _ =>
      ⟨Contract.NatArith.family.ofExtent_admits later,
        MpzGhost.natOf_taggedWord _ _ firstSmall, MpzGhost.natOf_taggedWord _ _ secondSmall⟩

/-- **The satisfiability instance of `natSub_callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (2 ^ 63))`, on the
pointer to that block and the tagged word of `b < 2 ^ 63`, `lean_nat_sub` of `fullSubProgram`
runs back to every caller with a result that `ofExtent` reads in the final memory as
`2 ^ 63 - b`. -/
theorem natSub_heap_returns (base : Interface) (start : Memory.State) {b : Nat}
    (small : b < 2 ^ 63) :
    CallReturnsNat fullSubProgram (testRuntime base) MpzGhost.ofExtent
      (clight1NatSubFunction pointer subIds)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord b)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1 (2 ^ 63 - b) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natSub_callReturn (program := fullSubProgram) (runtime := testRuntime base)
    (ids := subIds) (headerIds := headerIds) NatSubSmall.boxIds (by decide)
    ⟨by decide, .head _, by decide⟩ (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    rfl ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed _ fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_, MpzGhost.natOf_taggedWord _ _ small⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natSub_tagged_returns natSub_heap_returns

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`, the Clight1
`lean_usize_to_nat` and `lean_box` of LP64, the externals of the contracts of
`lean_big_usize_to_nat` and `lean_nat_big_add`, and `lean_nat_add`. -/
def fullAddInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.usizeToNat, .function (.internal
        (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context NatAddSmall.boxIds
          NatAddSmall.literalIds))),
      (NatAddSmall.boxIds.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          NatAddSmall.boxIds))),
      (NatAddSmall.literalIds.bigUSizeToNat, .function (.external
        (Contract.NatArith.family.entry .usizeToNat).external
        [LiteralInlineClight.sizeType LP64ClightContext.context]
        (LiteralInlineClight.objectPointerType LP64ClightContext.context)
        Clight.defaultCallingConvention)),
      (ids.big, .function (.external
        (Contract.NatArith.family.entry (.big .add)).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (natAddId, .function (.internal (clight1NatAddFunction pointer ids)))]
  publicNames := []
  main := natAddId

/-- The checked program of `fullAddInput`. -/
def fullAddProgram : CheckedProgram where
  input := fullAddInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `usizeToNat_big_callReturn`.** At `testRuntime base`, from
every memory, on every word `n` with `2 ^ 63 ≤ n.toNat`, `lean_usize_to_nat` of
`fullAddProgram` runs back to every caller with a result that `ofExtent` reads in the final
memory as `n.toNat`. -/
theorem usizeToNat_big_returns (base : Interface) (memory : Memory.State) {n : UInt64}
    (large : 2 ^ 63 ≤ n.toNat) :
    CallReturnsNat fullAddProgram (testRuntime base) MpzGhost.ofExtent
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context NatAddSmall.boxIds
        NatAddSmall.literalIds) [.long n] memory n.toNat :=
  usizeToNat_big_callReturn (program := fullAddProgram) (runtime := testRuntime base)
    NatAddSmall.boxIds (by decide) (by decide)
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed large memory fun later _ =>
      Contract.NatArith.family.ofExtent_admits later

/-- **The satisfiability instance of `natAdd_overflow_callReturn`.** At `testRuntime base`, from
every memory, on the tagged words of `a < 2 ^ 63` and `b < 2 ^ 63` with `2 ^ 63 ≤ a + b`,
`lean_nat_add` of `fullAddProgram` runs back to every caller with a result that `ofExtent` reads
in the final memory as `a + b`. -/
theorem natAdd_overflow_returns (base : Interface) (memory : Memory.State) {a b : Nat}
    (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) (overflow : 2 ^ 63 ≤ a + b) :
    CallReturnsNat fullAddProgram (testRuntime base) MpzGhost.ofExtent
      (clight1NatAddFunction pointer ids) [.long (taggedWord a), .long (taggedWord b)] memory
      (a + b) :=
  natAdd_overflow_callReturn (program := fullAddProgram) (runtime := testRuntime base)
    (ids := ids) (headerIds := headerIds) NatAddSmall.boxIds (literalIds := NatAddSmall.literalIds)
    (by decide) (by decide) (by decide) (by decide) ⟨by decide, .head _, by decide⟩
    (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩ rfl
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed firstSmall secondSmall overflow memory fun later _ =>
      Contract.NatArith.family.ofExtent_admits later

/-- **The satisfiability instance of `natAdd_callReturn` on two tagged words.** At
`testRuntime base`, from every memory, on the tagged words of `a < 2 ^ 63` and `b < 2 ^ 63`,
`lean_nat_add` of `fullAddProgram` runs back to every caller with a result that `ofExtent` reads
in the final memory as `a + b`. -/
theorem natAdd_tagged_returns (base : Interface) (memory : Memory.State) {a b : Nat}
    (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    CallReturnsNat fullAddProgram (testRuntime base) MpzGhost.ofExtent
      (clight1NatAddFunction pointer ids) [.long (taggedWord a), .long (taggedWord b)] memory
      (a + b) :=
  natAdd_callReturn (program := fullAddProgram) (runtime := testRuntime base) (ids := ids)
    (headerIds := headerIds) NatAddSmall.boxIds (literalIds := NatAddSmall.literalIds)
    (by decide) (by decide) (by decide) (by decide) ⟨by decide, .head _, by decide⟩
    (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩ rfl
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed memory fun later _ =>
      ⟨Contract.NatArith.family.ofExtent_admits later,
        MpzGhost.natOf_taggedWord _ _ firstSmall, MpzGhost.natOf_taggedWord _ _ secondSmall⟩

/-- **The satisfiability instance of `natAdd_callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (2 ^ 63))`, on the
pointer to that block and the tagged word of `b < 2 ^ 63`, `lean_nat_add` of `fullAddProgram`
runs back to every caller with a result that `ofExtent` reads in the final memory as
`2 ^ 63 + b`. -/
theorem natAdd_heap_returns (base : Interface) (start : Memory.State) {b : Nat}
    (small : b < 2 ^ 63) :
    CallReturnsNat fullAddProgram (testRuntime base) MpzGhost.ofExtent
      (clight1NatAddFunction pointer ids)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord b)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1 (2 ^ 63 + b) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natAdd_callReturn (program := fullAddProgram) (runtime := testRuntime base) (ids := ids)
    (headerIds := headerIds) NatAddSmall.boxIds (literalIds := NatAddSmall.literalIds)
    (by decide) (by decide) (by decide) (by decide) ⟨by decide, .head _, by decide⟩
    (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩ rfl
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed _ fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_, MpzGhost.natOf_taggedWord _ _ small⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms usizeToNat_big_returns natAdd_overflow_returns natAdd_tagged_returns
  natAdd_heap_returns

end LeanCodegenTest.Header.NatArithBig
