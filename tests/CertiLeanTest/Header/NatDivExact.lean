/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Nat.DivExact
import CertiLeanTest.Header.NatArithBig
import CertiLean.Tactic.Axioms

/-!
# `lean_nat_div_exact` in checked programs, under the contract of `lean_nat_big_div_exact`

Scope: `Tactic.Header.NatDivExact.natDivExact_callReturn`, `Slice` and `Slice.divExactReturns`.

* `divExactProgram`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox`, the Clight1 `lean_box` of LP64, the external of the contract of
  `lean_nat_big_div_exact` and the Clight1 `lean_nat_div_exact` (`Division.div.function` at the
  identifiers of `NatSubSmall`); `divExactRuntime`: the runtime with the adapted `lean_is_scalar`
  and the contracts of `Contract.NatDivExact.family` at `MpzGhost.ofExtent`.
* `natDivExact_tagged_returns`: the premises of `natDivExact_callReturn` hold there, on the tagged
  words of every `a, b < 2 ^ 63` with `b ∣ a`; `natDivExact_six_returns` is its instance at `6`
  and `3`, with the result `2`.
* `natDivExact_heap_returns`: the same on the block that `MpzGhost.ofExtent` reads as `2 ^ 63`
  and the tagged `2`, which calls the slow path, with the result `2 ^ 62`.
* `sliceProgram`, `slice_sliceProgram`: a checked program with the slice of `lp64Function`
  (`Slice`), whose `lean_unbox` is the header's external; `sliceRuntime_includes` and
  `slice_divExactReturns`: at a runtime with the contracts of the layer and of
  `Contract.NatDivExact.family` at the route ghost, `Slice.divExactReturns` gives the call of
  `lp64Function` on every pair with `b ∣ a`.
-/

namespace CertiLeanTest.Header.NatDivExact

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatDivExact
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat)
open CertiLean.Tactic.Header.NatArithRun (lp64InitializationIds)
open CertiLean.EmitC.NatArithClight (Division)
open CertiLeanTest.Header.NatSubSmall (headerIds ids boxIds natSubId)
open CertiLeanTest.Header.NatArithBig (pointer)

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`, the Clight1
`lean_box` of LP64, the external of the contract of `lean_nat_big_div_exact` and the Clight1
`lean_nat_div_exact`. -/
def divExactInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (ids.big, .function (.external
        (Contract.NatDivExact.family.entry .bigDivExact).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (natSubId, .function (.internal (Division.div.function pointer ids)))]
  publicNames := []
  main := natSubId

/-- The checked program of `divExactInput`. -/
def divExactProgram : CheckedProgram where
  input := divExactInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The names of `divExactInput` are distinct. -/
theorem names_nodup : (divExactProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The runtime of `base` with the adapted `lean_is_scalar` and the contracts of
`Contract.NatDivExact.family` at `MpzGhost.ofExtent`. -/
abbrev divExactRuntime (base : Interface) : Interface :=
  externalUnion (IsScalarRuntimeLayer.extend base)
    (ContractLayer.Call Contract.NatDivExact.family.entries MpzGhost.ofExtent
      (IsScalarRuntimeLayer.extend base))

/-- **The satisfiability instance of `natDivExact_callReturn` on the fast path.** At
`divExactRuntime base`, from every memory, on the tagged words of `a < 2 ^ 63` and `b < 2 ^ 63`
with `b ∣ a`, `lean_nat_div_exact` runs back to every caller with a result that `ofExtent` reads
in the final memory as `a / b`. -/
theorem natDivExact_tagged_returns (base : Interface) (memory : Memory.State) {a b : Nat}
    (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) (dvd : b ∣ a) :
    CallReturnsNat divExactProgram (divExactRuntime base) MpzGhost.ofExtent
      (Division.div.function pointer ids) [.long (taggedWord a), .long (taggedWord b)] memory
      (a / b) :=
  natDivExact_callReturn (program := divExactProgram) (runtime := divExactRuntime base)
    (ids := ids) (headerIds := headerIds) boxIds (by decide)
    ⟨names_nodup, .head _, by decide⟩
    (.internal rfl ⟨names_nodup, .tail _ (.head _), by decide⟩)
    ⟨names_nodup, .tail _ (.tail _ (.head _)), by decide⟩
    rfl ⟨names_nodup, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatDivExact.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed dvd memory fun later _ =>
      ⟨Contract.NatDivExact.family.ofExtent_admits later,
        MpzGhost.natOf_taggedWord _ _ firstSmall, MpzGhost.natOf_taggedWord _ _ secondSmall⟩

/-- `lean_nat_div_exact` on the tagged `6` and the tagged `3` returns a value that `ofExtent`
reads as `2`. -/
theorem natDivExact_six_returns (base : Interface) (memory : Memory.State) :
    CallReturnsNat divExactProgram (divExactRuntime base) MpzGhost.ofExtent
      (Division.div.function pointer ids) [.long (taggedWord 6), .long (taggedWord 3)] memory
      2 :=
  natDivExact_tagged_returns base memory (by decide) (by decide) (by decide)

/-- **The satisfiability instance of `natDivExact_callReturn` on a heap argument.** At
`divExactRuntime base`, from the memory after an allocation on `[0, 16 + code (2 ^ 63))`, whose
block `MpzGhost.ofExtent` reads as `2 ^ 63`, on the pointer to that block and the tagged `2`,
`lean_nat_div_exact` calls its slow path and runs back to every caller with a result that
`ofExtent` reads in the final memory as `2 ^ 62`. -/
theorem natDivExact_heap_returns (base : Interface) (start : Memory.State) :
    CallReturnsNat divExactProgram (divExactRuntime base) MpzGhost.ofExtent
      (Division.div.function pointer ids) [.pointer start.nextBlock Offset.zero,
        .long (taggedWord 2)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1 (2 ^ 62) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natDivExact_callReturn (program := divExactProgram) (runtime := divExactRuntime base)
    (ids := ids) (headerIds := headerIds) (a := 2 ^ 63) (b := 2) boxIds (by decide)
    ⟨names_nodup, .head _, by decide⟩
    (.internal rfl ⟨names_nodup, .tail _ (.head _), by decide⟩)
    ⟨names_nodup, .tail _ (.tail _ (.head _)), by decide⟩
    rfl ⟨names_nodup, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatDivExact.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (by decide) _ fun later preservation =>
      ⟨Contract.NatDivExact.family.ofExtent_admits later, ?_,
        MpzGhost.natOf_taggedWord _ _ (by decide)⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- A checked program with the slice of `lp64Function`: the adapted `lean_is_scalar`, the
header's external `lean_unbox`, the external of the contract of `lean_nat_big_div_exact`, the
LP64 header's `lean_box` and `lp64Function`. -/
def sliceProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        [(LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
            .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)),
          (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              Contract.unboxEntry.spec)),
          (lp64Identifiers.big, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatDivExact.family.entry .bigDivExact).spec)),
          (lp64InitializationIds.box, .function (.internal
            (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
              lp64InitializationIds))),
          (LP64ClightContext.sourceIdentifier "lean_nat_div_exact",
            .function (.internal lp64Function))]
      publicNames := [LP64ClightContext.sourceIdentifier "lean_nat_div_exact"]
      main := LP64ClightContext.sourceIdentifier "lean_nat_div_exact" }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `sliceProgram` has the slice of `lp64Function`. -/
theorem slice_sliceProgram : Slice sliceProgram where
  namesNodup := by decide +kernel
  isScalarMember := .head _
  unboxMember := ⟨false, .tail _ (.head _)⟩
  bigMember := .tail _ (.tail _ (.head _))
  boxMember := .tail _ (.tail _ (.tail _ (.head _)))

/-- The runtime of `base` with the adapted `lean_is_scalar`, the contracts of the layer and the
contracts of `Contract.NatDivExact.family`, both at the route ghost
`MpzGhost.withWord entry entryHeap`. -/
noncomputable abbrev sliceRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Interface :=
  externalUnion (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
      (MpzGhost.withWord entry entryHeap))
    (ContractLayer.Call Contract.NatDivExact.family.entries (MpzGhost.withWord entry entryHeap)
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
        (MpzGhost.withWord entry entryHeap)))

/-- `sliceRuntime` includes the contracts of `Contract.NatDivExact.family` at the route ghost. -/
theorem sliceRuntime_includes (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    ContractLayer.IncludesOf Contract.NatDivExact.family.entries
      (sliceRuntime base entry entryHeap) (MpzGhost.withWord entry entryHeap) :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- **The satisfiability instance of `Slice.divExactReturns`.** At `sliceProgram` and
`sliceRuntime base entry entryHeap`, `lp64Function`, whose `lean_unbox` is the header's external,
returns `a / b` on every pair that the route ghost reads as `a` and `b` with `b ∣ a`. -/
theorem slice_divExactReturns (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State)
    (dvd : b ∣ a)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatDivExact.family.Admits (MpzGhost.withWord entry entryHeap) later ∧
        (MpzGhost.withWord entry entryHeap).natOf later x = some a ∧
        (MpzGhost.withWord entry entryHeap).natOf later y = some b) :
    CallReturnsNat sliceProgram (sliceRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) lp64Function [x, y] memory (a / b) :=
  slice_sliceProgram.divExactReturns
    (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _) (sliceRuntime_includes base entry entryHeap)
    (MpzGhost.withWord_framed entry entryHeap) memory dvd reads

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natDivExact_tagged_returns natDivExact_six_returns natDivExact_heap_returns
  slice_sliceProgram sliceRuntime_includes slice_divExactReturns natDivExact_callReturn
  Slice.divExactReturns definitions_lp64

end CertiLeanTest.Header.NatDivExact
