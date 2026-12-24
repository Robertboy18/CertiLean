/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Int.DivExact
import CertiLeanTest.Header.IntDivisionBig
import CertiLean.Tactic.Axioms

/-!
# `lean_int_div_exact` in checked programs, under the contract of `lean_int_big_div_exact`

Scope: `Tactic.Header.IntDivExact.intDivExact_callReturn`,
`Tactic.Header.IntDivExact.Slice.divExactReturns` and
`Tactic.Header.IntArithBig.heap_familyCallReturnInt`.

* `divExactProgram`: a checked program with the callees of `IntDivisionSmall.testProgram` (the
  adapted external `lean_is_scalar`, the Clight1 `lean_scalar_to_int`, the inline header's
  `lean_unbox`, the Clight1 `lean_int64_to_int` and `lean_box` of LP64), the Clight1
  `lean_int_div_exact` (`IntArithClight.Division.tdiv.function` at `IntDivisionSmall.bigId`), at
  `bigId` the external of the contract of `lean_int_big_div_exact`, and the external of the
  contract of `lean_big_int64_to_int`.
* `divExactRuntime base`: the runtime `IntArithBig.testRuntime base` (the adapted
  `lean_is_scalar` and the contracts of `Contract.IntArith.family` at `MpzGhost.ofExtent`) with
  the contracts of `Contract.IntDivExact.family` at `MpzGhost.ofExtent`; `arith_includes`: it
  includes the contracts of `Contract.IntArith.family`, and so (`IncludesOf.append`) those that
  the registry generates for `Int.divExact` (`Contract.IntDivExact.callEntries`).
* `divExact_returns`: the premises of `intDivExact_callReturn` hold there, from every memory, on
  every `x` and `y` that `ofExtent` reads as `a` and `b` with `b ∣ a` in every memory that
  preserves its blocks.
* `negSix_returns`: on the scalar objects of `-6` and `3` the fast path returns `-2`.
* `overflow_returns`: on the scalar objects of `-2 ^ 31` and `-1` the fast path calls
  `lean_big_int64_to_int` and returns `2 ^ 31`.
* `heap_returns`: on the block that `ofExtent` reads as `-2 ^ 40` and the scalar object of `2`
  the call goes to `lean_int_big_div_exact` and returns `-2 ^ 39`.
* `sliceProgram`, `slice_sliceProgram`: a checked program with the slice of `lp64Function`
  (`Tactic.Header.IntDivExact.Slice`); `sliceRuntime base`: the runtime with the adapted
  `lean_is_scalar`, the contracts of the layer and those of `Contract.IntDivExact.callEntries` at
  `MpzGhost.ofExtent`; `slice_divExactReturns`: the premises of `Slice.divExactReturns` hold
  there; `slice_negSix_returns`, `slice_heap_returns`: two of its calls.

These are satisfiability instances at two programs, not a generated program.
-/

namespace CertiLeanTest.Header.IntDivExact

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.IntDivExact
open CertiLean.Tactic.Header.IntArithBig (CallReturnsInt)
open CertiLean.Tactic.Header.IntArithRun (lp64Identifiers lp64ScalarToIntFunction)
open CertiLean.Tactic.Header.NatArithRun (lp64InitializationIds)
open CertiLean.EmitC.IntArithClight (Division clight1Int64ToIntFunction)
open CertiLean.Source.Model (IntSmall intPayload)
open CertiLeanTest.Header.Int64SintSmall (headerIds ids boxIds)
open CertiLeanTest.Header.IntDivisionSmall (testPointer divisionIds bigId unboxId
  scalarArgumentId scalarTemporaryId divisionId readerFunction divisionFunction calleeDefinitions)
open CertiLeanTest.Header.IntArithBig (testRuntime heap_reads)

/-- The program input of the callees of `IntDivisionSmall.testInput`, the function of `.tdiv`, the
external of the contract of `lean_int_big_div_exact` at `bigId` and that of
`lean_big_int64_to_int`. -/
def divExactInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := calleeDefinitions ++
    [(divisionId .tdiv, .function (.internal (divisionFunction .tdiv))),
      (bigId, .function (.external
        (Contract.IntDivExact.family.entry .intBigDivExact).external [testPointer, testPointer]
        testPointer Clight.defaultCallingConvention)),
      (ids.bigInt64ToInt, .function (.external
        (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
        testPointer Clight.defaultCallingConvention))]
  publicNames := []
  main := divisionId .tdiv

/-- The checked program of `divExactInput`. -/
def divExactProgram : CheckedProgram where
  input := divExactInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The names of `divExactInput` are distinct. -/
theorem names_nodup : (divExactProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The runtime `testRuntime base` with the contracts of `Contract.IntDivExact.family` at
`MpzGhost.ofExtent`. -/
abbrev divExactRuntime (base : Interface) : Interface :=
  externalUnion (testRuntime base)
    (ContractLayer.Call Contract.IntDivExact.family.entries MpzGhost.ofExtent (testRuntime base))

/-- `divExactRuntime base` includes the contracts of `Contract.IntArith.family` at
`MpzGhost.ofExtent`: those of `testRuntime base`. -/
theorem arith_includes (base : Interface) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (divExactRuntime base)
      MpzGhost.ofExtent :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inl ((Contract.IntArith.family.includes_ofExtent
          (IsScalarRuntimeLayer.extend base)).call (.entry member external_eq trace_eq rule))⟩

/-- **The satisfiability instance of `intDivExact_callReturn`.** At `divExactRuntime base`, from
every memory, on every `x` and `y` that `ofExtent` reads as `a` and `b` with `b ∣ a` in every
memory that preserves the blocks, the function of `.tdiv` in `divExactProgram` runs back to every
caller with a result that `ofExtent` reads in the final memory as `a / b`. -/
theorem divExact_returns (base : Interface) (memory : Memory.State) {x y : Value} {a b : Int}
    (dvd : b ∣ a)
    (readX : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      MpzGhost.ofExtent.intOf later x = some a)
    (readY : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      MpzGhost.ofExtent.intOf later y = some b) :
    CallReturnsInt divExactProgram (divExactRuntime base) MpzGhost.ofExtent
      (divisionFunction .tdiv) [x, y] memory (a / b) :=
  intDivExact_callReturn (program := divExactProgram) (runtime := divExactRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) boxIds (by decide)
    ⟨names_nodup, List.mem_append_left _ (.head _), by decide⟩
    ⟨names_nodup, List.mem_append_left _ (.tail _ (.head _)), by decide⟩
    (.internal rfl ⟨names_nodup, List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))),
      by decide⟩)
    ⟨names_nodup, List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      by decide⟩
    ⟨names_nodup,
      List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      by decide⟩
    ⟨names_nodup,
      List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      by decide⟩
    rfl ⟨names_nodup, List.mem_append_right _ (.tail _ (.tail _ (.head _))), by decide⟩
    ⟨names_nodup, List.mem_append_right _ (.tail _ (.head _)), by decide⟩
    (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((arith_includes base).append (Contract.IntDivExact.family.includes_ofExtent
      (testRuntime base))) MpzGhost.ofExtent_framed
    dvd memory fun later preserved =>
      ⟨Contract.IntArith.family.ofExtent_admits later,
        Contract.IntDivExact.family.ofExtent_admits later, readX later preserved,
        readY later preserved⟩

/-- `lean_int_div_exact` on the scalar objects of `-6` and `3` returns a value that `ofExtent`
reads as `-2`. -/
theorem negSix_returns (base : Interface) (memory : Memory.State) :
    CallReturnsInt divExactProgram (divExactRuntime base) MpzGhost.ofExtent
      (divisionFunction .tdiv)
      [.long (taggedWord (intPayload (-6))), .long (taggedWord (intPayload 3))] memory (-2) :=
  divExact_returns base memory (a := -6) (b := 3) ⟨-2, by decide⟩
    (fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide))
    fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide)

/-- `lean_int_div_exact` on the scalar objects of `-2 ^ 31` and `-1`, whose quotient `2 ^ 31` is
not small, returns a fresh block that `ofExtent` reads as `2 ^ 31`. -/
theorem overflow_returns (base : Interface) (memory : Memory.State) :
    CallReturnsInt divExactProgram (divExactRuntime base) MpzGhost.ofExtent
      (divisionFunction .tdiv)
      [.long (taggedWord (intPayload (-2 ^ 31))), .long (taggedWord (intPayload (-1)))] memory
      (2 ^ 31) :=
  divExact_returns base memory (a := -2 ^ 31) (b := -1) ⟨2 ^ 31, by decide⟩
    (fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide))
    fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide)

/-- `lean_int_div_exact` on the pointer to the block that `ofExtent` reads as `-2 ^ 40` and the
scalar object of `2` calls `lean_int_big_div_exact` and returns a value that `ofExtent` reads as
`-2 ^ 39`. -/
theorem heap_returns (base : Interface) (start : Memory.State) :
    CallReturnsInt divExactProgram (divExactRuntime base) MpzGhost.ofExtent
      (divisionFunction .tdiv)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload 2))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (-2 ^ 39) :=
  divExact_returns base _ (a := -2 ^ 40) (b := 2) ⟨-2 ^ 39, by decide⟩ (heap_reads start)
    fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide)

/-- A checked program with the slice of `lp64Function`: the adapted `lean_is_scalar`, the
lowered `lean_scalar_to_int`, the header's external `lean_unbox`, the Clight1 `lean_int64_to_int`,
the LP64 header's `lean_box`, the externals of the contracts of `lean_big_int64_to_int` and of
`lean_int_big_div_exact`, and `lp64Function`. -/
def sliceProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        [(lp64Identifiers.isScalar,
            .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)),
          ((IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt,
            .function (.internal lp64ScalarToIntFunction)),
          (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              Contract.unboxEntry.spec)),
          (lp64Identifiers.int64ToInt, .function (.internal
            (clight1Int64ToIntFunction Contract.NatComparison.objectPointer
              lp64Identifiers))),
          (lp64Identifiers.box, .function (.internal
            (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
              lp64InitializationIds))),
          (lp64Identifiers.bigInt64ToInt, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.IntArith.family.entry .int64ToInt).spec)),
          (lp64Big, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.IntDivExact.family.entry .intBigDivExact).spec)),
          (LP64ClightContext.sourceIdentifier "lean_int_div_exact",
            .function (.internal lp64Function))]
      publicNames := [LP64ClightContext.sourceIdentifier "lean_int_div_exact"]
      main := LP64ClightContext.sourceIdentifier "lean_int_div_exact" }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `sliceProgram` has the slice of `lp64Function`. -/
theorem slice_sliceProgram : Slice sliceProgram where
  namesNodup := by decide +kernel
  isScalarMember := .head _
  scalarToIntMember := .tail _ (.head _)
  unboxMember := ⟨false, .tail _ (.tail _ (.head _))⟩
  int64ToIntMember := .tail _ (.tail _ (.tail _ (.head _)))
  boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  bigInt64ToIntMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  bigMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-- The runtime of `base` with the adapted `lean_is_scalar`, the contracts of the layer and the
contracts that the registry generates for `Int.divExact` (`Contract.IntDivExact.callEntries`),
both at `MpzGhost.ofExtent`. -/
noncomputable abbrev sliceRuntime (base : Interface) : Interface :=
  externalUnion (ContractLayer.extend (IsScalarRuntimeLayer.extend base) MpzGhost.ofExtent)
    (ContractLayer.Call Contract.IntDivExact.callEntries MpzGhost.ofExtent
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) MpzGhost.ofExtent))

/-- `sliceRuntime base` includes the contracts of `Contract.IntDivExact.callEntries` at
`MpzGhost.ofExtent`. -/
theorem sliceRuntime_includes (base : Interface) :
    ContractLayer.IncludesOf Contract.IntDivExact.callEntries (sliceRuntime base)
      MpzGhost.ofExtent :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- **The satisfiability instance of `Slice.divExactReturns`.** At `sliceProgram` and
`sliceRuntime base`, from every memory, on every `x` and `y` that `ofExtent` reads as `a` and `b`
with `b ∣ a` in every memory that preserves the blocks, `lp64Function` returns a value that
`ofExtent` reads in the final memory as `a / b`. -/
theorem slice_divExactReturns (base : Interface) (memory : Memory.State) {x y : Value}
    {a b : Int} (dvd : b ∣ a)
    (readX : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      MpzGhost.ofExtent.intOf later x = some a)
    (readY : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      MpzGhost.ofExtent.intOf later y = some b) :
    CallReturnsInt sliceProgram (sliceRuntime base) MpzGhost.ofExtent lp64Function [x, y] memory
      (a / b) :=
  slice_sliceProgram.divExactReturns
    (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _) (sliceRuntime_includes base)
    MpzGhost.ofExtent_framed memory dvd fun later preserved =>
      ⟨Contract.IntArith.family.ofExtent_admits later,
        Contract.IntDivExact.family.ofExtent_admits later, readX later preserved,
        readY later preserved⟩

/-- `lp64Function` in `sliceProgram` on the scalar objects of `-6` and `3` returns a value that
`ofExtent` reads as `-2`. -/
theorem slice_negSix_returns (base : Interface) (memory : Memory.State) :
    CallReturnsInt sliceProgram (sliceRuntime base) MpzGhost.ofExtent lp64Function
      [.long (taggedWord (intPayload (-6))), .long (taggedWord (intPayload 3))] memory (-2) :=
  slice_divExactReturns base memory (a := -6) (b := 3) ⟨-2, by decide⟩
    (fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide))
    fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide)

/-- `lp64Function` in `sliceProgram` on the pointer to the block that `ofExtent` reads as
`-2 ^ 40` and the scalar object of `2` calls `lean_int_big_div_exact` and returns a value that
`ofExtent` reads as `-2 ^ 39`. -/
theorem slice_heap_returns (base : Interface) (start : Memory.State) :
    CallReturnsInt sliceProgram (sliceRuntime base) MpzGhost.ofExtent lp64Function
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload 2))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (-2 ^ 39) :=
  slice_divExactReturns base _ (a := -2 ^ 40) (b := 2) ⟨-2 ^ 39, by decide⟩ (heap_reads start)
    fun _ _ => Contract.IntArith.intOf_tagged _ _ (by decide)

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms names_nodup arith_includes divExact_returns negSix_returns overflow_returns
  heap_returns CertiLean.Tactic.Header.IntDivExact.intDivExact_callReturn
  ContractLayer.IncludesOf.append slice_sliceProgram sliceRuntime_includes slice_divExactReturns
  slice_negSix_returns slice_heap_returns Slice.divExactReturns definitions_lp64

end CertiLeanTest.Header.IntDivExact
