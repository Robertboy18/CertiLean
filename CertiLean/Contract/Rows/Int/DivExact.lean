/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntDivExact
public import CertiLean.Contract.Rows.Int.ArithRoute
public import CertiLean.Runtime.Header.Inline.DivExactDefinitions

/-!
# `lean_int_div_exact`: the call under the contract of `lean_int_big_div_exact`

`lean_int_div_exact` (lean.h:2052-2074, behind the extern `Int.divExact`) is the text of
`lean_int_div` (lean.h:2028-2050) with the slow path `lean_int_big_div_exact` (lean.h:1930) in
place of `lean_int_big_div`. So its Clight1 function is `IntArithClight.Division.tdiv.function`
at a `big` that names `lean_int_big_div_exact`, whose call is under the contract
`Contract.IntDivExact.family`, whose domain holds the pairs `a`, `b` with `b ∣ a`.

* `intDivExact_callReturn`: in every program with the call targets of
  `IntArithBig.division_small_callReturn` and `IntArithBig.division_overflow_callReturn` at
  `.tdiv`, whose slow path is the external of the contract of `lean_int_big_div_exact`, at every
  runtime that includes the adapted `lean_is_scalar` and the contracts of the registry rows that
  name `Int.divExact` (`Contract.IntDivExact.callEntries`: those of `Contract.IntArith.family`
  and of `Contract.IntDivExact.family`) at a ghost with the frame law, the call of the
  function on every `x` and `y` that the ghost reads as `a` and `b` with `b ∣ a` returns a value
  that the ghost reads in the final memory as `a / b`. On such pairs `a.tdiv b = a / b`
  (`Int.tdiv_eq_ediv_of_dvd`). Two small arguments take the fast path, with a small result
  (`IntArithBig.division_small_callReturn`) or as the quotient of `-2 ^ 31` by `-1`, which calls
  `lean_big_int64_to_int` (`IntArithBig.division_overflow_callReturn`); every other pair calls
  the slow path (`IntArithBig.heap_familyCallReturnInt` at the member `.intBigDivExact`).

* `lp64Big`, `lp64Function`: the identifier of `lean_int_big_div_exact` and the Clight1 function of
  `lean_int_div_exact` at the LP64 identifiers of the `Int` arithmetic (`IntArithRun`).
* `Slice`: the program facts of `lp64Function`, those of `IntArithRun.SliceCore` at `.tdiv` without
  `lean_scalar_to_int64` and with the external of the contract of `lean_int_big_div_exact` as the
  slow path.
* `Slice.divExactReturns`: `intDivExact_callReturn` from the program facts, in every program with
  the slice.
* `definitions_lp64`: at `LP64ClightContext.context` the lowered definitions of
  `lean_int_div_exact` (`DivExactClight.kindDefinitions` at `.int`) are the external of the
  contract of `lean_int_big_div_exact` and `lp64Function`, the definitions of `Slice.bigMember`.
* `divExactDefinitions_lp64`: at every unit whose exact quotients are `[.int]`, the lowering's
  `ToClight.divExactDefinitions` at `LP64ClightContext.context` ends with these definitions, after
  the callees that no earlier part defines.

This covers all programs with these call targets (or this slice) and every pair with `b ∣ a`, not
one example. On a pair with `¬ b ∣ a` nothing is stated.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntDivExact

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Identifiers DivisionIdentifiers Division
  clight1Int64ToIntFunction)
open CertiLean.Tactic.Header.IntArithBig (CallReturnsInt castedValue_of_intOf
  tagged_or_heapPair division_small_callReturn division_overflow_callReturn
  heap_familyCallReturnInt)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_int_div_exact` on every pair of `Int`s with `b ∣ a`, under the contracts.** Let the
Clight1 function of `.tdiv` have the call targets of `IntArithBig.division_small_callReturn` and
`IntArithBig.division_overflow_callReturn`, and let its `big` be the external of the contract of
`lean_int_big_div_exact` (`Contract.IntDivExact.family`). At every runtime that includes the
adapted `lean_is_scalar` and the contracts that the registry generates for `Int.divExact`
(`Contract.IntDivExact.callEntries`) at a ghost with the frame law, the call from `memory`
on every `x` and `y` that the ghost reads as `a` and `b` with `b ∣ a` in every memory that
preserves the blocks of `memory`, where it also admits both families, returns a value that the
ghost reads in the final memory as `a / b` (`CallReturnsInt`). -/
theorem intDivExact_callReturn {ids : Identifiers} {d : DivisionIdentifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (names_nodup : (ids.first :: ids.second :: (Division.tdiv.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program
      (Division.tdiv.function (objectPointer headerIds) ids d big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (readerTarget : CallTarget program (Division.tdiv.function (objectPointer headerIds) ids d big)
      (Division.tdiv.reader ids d)
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary Division.tdiv.readType))
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary Division.tdiv.readType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (Division.tdiv.function (objectPointer headerIds) ids d big) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (zeroBoxTarget : CallTarget program
      (Division.tdiv.function (objectPointer headerIds) ids d big) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (bigInt64ToIntTarget : ExternalTarget program
      (clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (Division.tdiv.function (objectPointer headerIds) ids d big) big
      (Contract.IntDivExact.family.entry .intBigDivExact).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntDivExact.callEntries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Int} (dvd : b ∣ a) (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ Contract.IntDivExact.family.Admits ghost later ∧
        ghost.intOf later x = some a ∧ ghost.intOf later y = some b) :
    CallReturnsInt program runtime ghost
      (Division.tdiv.function (objectPointer headerIds) ids d big) [x, y] memory (a / b) := by
  have arith : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost :=
    contracts.mono fun _ member =>
      Contract.IntDivExact.callEntries_eq ▸ List.mem_append_left _ member
  have slow : ContractLayer.IncludesOf Contract.IntDivExact.family.entries runtime ghost :=
    contracts.mono fun _ member =>
      Contract.IntDivExact.callEntries_eq ▸ List.mem_append_right _ member
  obtain ⟨-, -, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · rw [← Int.tdiv_eq_ediv_of_dvd dvd]
    rcases IntArith.apply_small_or_overflow .tdiv fa fb with resultSmall | ⟨quotient, rfl, rfl⟩
    · exact division_small_callReturn .tdiv boxIds names_nodup isScalarTarget readerTarget
        unboxCall int64ToIntTarget boxTarget (fun _ => zeroBoxTarget) boxPointer isScalar ghost
        fa fb resultSmall memory
    · exact division_overflow_callReturn .tdiv quotient names_nodup isScalarTarget readerTarget
        unboxCall int64ToIntTarget bigInt64ToIntTarget isScalar arith framed memory
        fun later preserved => (reads later preserved).1
  · exact heap_familyCallReturnInt (function := Division.tdiv.function (objectPointer headerIds)
      ids d big) rfl rfl rfl names_nodup isScalarTarget rfl bigTarget isScalar slow framed
      heap (castedValue_of_intOf headerIds readX) (castedValue_of_intOf headerIds readY) rfl
      memory fun later preserved => by
        obtain ⟨-, admits, laterX, laterY⟩ := reads later preserved
        exact ⟨admits, x, y, a, b, rfl, heap.not_tagged, laterX, laterY, dvd, rfl⟩

/-! ## The LP64 slice -/

/-- The identifier of `lean_int_big_div_exact`, the slow path of `lean_int_div_exact`, in
`LP64ClightContext.context`: the symbol of the contract of `Contract.IntDivExact.family`. -/
def lp64Big : Clight.Ident :=
  LP64ClightContext.sourceIdentifier (Contract.IntDivExact.family.spec .intBigDivExact).name

/-- The Clight1 function of `lean_int_div_exact` at the LP64 identifiers: the body of `.tdiv`
(`IntArithClight.Division.tdiv.function`) at the identifiers of `IntArithRun.lp64Identifiers`
and of `IntArithClight.divisionIdentifiersOf`, with the slow path at `lp64Big`. -/
def lp64Function : Clight.Function :=
  Division.tdiv.function Contract.NatComparison.objectPointer IntArithRun.lp64Identifiers
    (IntArithClight.divisionIdentifiersOf LP64ClightContext.context) lp64Big

/-- The program facts of `lp64Function`: distinct definition names; the adapted external
`lean_is_scalar`; the lowered `lean_scalar_to_int` (`IntArithRun.lp64ScalarToIntFunction`); the
header's `lean_unbox`, the external of `Contract.unboxEntry` or the Clight1 body of the inline
header (`NatArithRun.unboxDefinition`); the Clight1 `lean_int64_to_int`; the header's `lean_box`
(the Clight1 body over `NatArithRun.lp64InitializationIds`); the external `lean_big_int64_to_int`
of the contract `Contract.IntArith.family.entry .int64ToInt`; and at `lp64Big` the external of
the contract of `lean_int_big_div_exact` (`Contract.IntDivExact.family`). -/
structure Slice (program : CheckedProgram) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (IntArithRun.lp64Identifiers.isScalar,
        .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)) ∈
      program.input.definitions
  scalarToIntMember :
    ((IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt,
        .function (.internal IntArithRun.lp64ScalarToIntFunction)) ∈ program.input.definitions
  unboxMember : ∃ inline,
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
        NatArithRun.unboxDefinition inline) ∈ program.input.definitions
  int64ToIntMember :
    (IntArithRun.lp64Identifiers.int64ToInt, .function (.internal
        (clight1Int64ToIntFunction Contract.NatComparison.objectPointer
          IntArithRun.lp64Identifiers))) ∈
      program.input.definitions
  boxMember :
    (IntArithRun.lp64Identifiers.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          NatArithRun.lp64InitializationIds))) ∈
      program.input.definitions
  bigInt64ToIntMember :
    (IntArithRun.lp64Identifiers.bigInt64ToInt, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.IntArith.family.entry .int64ToInt).spec)) ∈
      program.input.definitions
  bigMember :
    (lp64Big, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.IntDivExact.family.entry .intBigDivExact).spec)) ∈
      program.input.definitions

/-- **`lean_int_div_exact` from the program facts.** In every program with the slice, at every
runtime that includes the adapted `lean_is_scalar`, the contracts of the layer (the header's
`lean_unbox`) and the contracts that the registry generates for `Int.divExact`
(`Contract.IntDivExact.callEntries`) at a ghost with the frame law, `lp64Function` returns
`a / b` on every `x` and `y` that the ghost reads as `a` and `b` with `b ∣ a`:
`intDivExact_callReturn` with the call of `lean_unbox` in the lowered `lean_scalar_to_int` that
the slice defines (`NatArithRun.unboxCall_of_member`). -/
theorem Slice.divExactReturns (slice : Slice program)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntDivExact.callEntries runtime ghost)
    (framed : ghost.Framed) :
    ∀ ⦃x y : Value⦄ ⦃a b : Int⦄ (memory : Memory.State), b ∣ a →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.IntArith.family.Admits ghost later ∧
          Contract.IntDivExact.family.Admits ghost later ∧
            ghost.intOf later x = some a ∧ ghost.intOf later y = some b) →
        CallReturnsInt program runtime ghost lp64Function [x, y] memory (a / b) :=
  fun _ _ _ _ memory dvd reads =>
    intDivExact_callReturn (ids := IntArithRun.lp64Identifiers)
      (d := IntArithClight.divisionIdentifiersOf LP64ClightContext.context)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers)
      NatArithRun.lp64InitializationIds (IntArithRun.divisionNames_nodup .tdiv)
      ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.scalarToIntMember, by decide +kernel⟩
      (NatArithRun.unboxCall_of_member slice.namesNodup slice.unboxMember layer (by decide +kernel))
      ⟨slice.namesNodup, slice.int64ToIntMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
      ⟨slice.namesNodup, slice.bigInt64ToIntMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
      isScalar contracts framed dvd memory reads

/-- **The lowered definitions at LP64.** At `LP64ClightContext.context`,
`DivExactClight.kindDefinitions` of `.int` is the external of the contract of
`lean_int_big_div_exact` (`RuntimeHeaderClight.externalFundef` of the spec of
`Contract.IntDivExact.family.entry .intBigDivExact`) at `lp64Big`, then `lp64Function` at the
identifier of `lean_int_div_exact`. -/
theorem definitions_lp64 :
    DivExactClight.kindDefinitions LP64ClightContext.context .int =
      .ok [(lp64Big, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context
            (Contract.IntDivExact.family.entry .intBigDivExact).spec)),
        (LP64ClightContext.sourceIdentifier DivExactClight.Kind.int.symbol,
          .function (.internal lp64Function))] := by
  kernel_rfl

/-- **The lowering of `lean_int_div_exact` at LP64.** At every unit whose exact quotients
(`ToClight.divExactBodies`) are `[.int]`, `ToClight.divExactDefinitions` at
`LP64ClightContext.context` is, under the three flags of `ToClight.divExactFlags`, the adapted
`lean_is_scalar`, the external `lean_big_int64_to_int` with the Clight1 `lean_int64_to_int`, and
the Clight1 `lean_scalar_to_int` (`IntArithRun.lp64ScalarToIntFunction`), each only when its flag
holds (no earlier part of the header definitions defines it), then the definitions of
`definitions_lp64`. -/
theorem divExactDefinitions_lp64 {items : List Surface.ExternalItem}
    (selected : ToClight.divExactBodies items = [.int]) :
    ToClight.divExactDefinitions LP64ClightContext.context items =
      .ok ((if (ToClight.divExactFlags items).1 then
          [(IntArithRun.lp64Identifiers.isScalar, .function (AdaptedHeader.isScalarFundef
            (ToClight.pointerType LP64ClightContext.context.leanObjectType)))]
        else []) ++
        (if (ToClight.divExactFlags items).2.1 then
          [(IntArithRun.lp64Identifiers.bigInt64ToInt, .function (.external
              (IntArithClight.bigExternal LP64ClightContext.context
                IntArithClight.bigInt64ToIntName [ScalarClight.signedLongType])
              [ScalarClight.signedLongType]
              (ToClight.pointerType LP64ClightContext.context.leanObjectType)
              Clight.defaultCallingConvention)),
            (IntArithRun.lp64Identifiers.int64ToInt, .function (.internal
              (IntArithClight.clight1Int64ToIntFunction
                (ToClight.pointerType LP64ClightContext.context.leanObjectType)
                IntArithRun.lp64Identifiers)))]
        else []) ++
        (if (ToClight.divExactFlags items).2.2 then
          [(LP64ClightContext.sourceIdentifier NatCompareClight.scalarToIntName,
            .function (.internal IntArithRun.lp64ScalarToIntFunction))]
        else []) ++
        [(lp64Big, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.IntDivExact.family.entry .intBigDivExact).spec)),
          (LP64ClightContext.sourceIdentifier DivExactClight.Kind.int.symbol,
            .function (.internal lp64Function))]) := by
  unfold ToClight.divExactDefinitions
  rw [selected]
  generalize (ToClight.divExactFlags items).1 = isScalar
  generalize (ToClight.divExactFlags items).2.1 = int64ToInt
  generalize (ToClight.divExactFlags items).2.2 = scalarToInt
  cases isScalar <;> cases int64ToInt <;> cases scalarToInt <;> (show _ = _; kernel_rfl)

end CertiLean.Tactic.Header.IntDivExact
