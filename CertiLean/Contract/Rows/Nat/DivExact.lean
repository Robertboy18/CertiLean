/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.Contract.Nat.DivExact
public import CertiLean.Contract.Rows.Nat.ArithRun
public import CertiLean.Runtime.Header.Inline.DivExactDefinitions

/-!
# `lean_nat_div_exact`: the call under the contract of `lean_nat_big_div_exact`

`lean_nat_div_exact` (lean.h:1780-1792, behind the extern `Nat.divExact`) is the text of
`lean_nat_div` (lean.h:1767-1778) with the slow path `lean_nat_big_div_exact` (lean.h:1696) in
place of `lean_nat_big_div`. So its Clight1 function is `NatArithClight.Division.div.function` at
identifiers whose `big` names `lean_nat_big_div_exact`, and its slow path is under the contract
`Contract.NatDivExact.family`, whose domain holds the pairs `a`, `b` with `b ∣ a` (lean.h:1780
assumes `a1 % a2 = 0`).

* `natDivExact_callReturn`: in every program with the call targets of
  `NatDivision.natDivision_familyCallReturn` whose slow path is the external of the contract of
  `lean_nat_big_div_exact`, at every runtime that includes the adapted `lean_is_scalar` and the
  contracts of `Contract.NatDivExact.family` at a ghost with the frame law, the call of the
  function on every `x` and `y` that the ghost reads as `a` and `b` with `b ∣ a` returns a value
  that the ghost reads in the final memory as `a / b`: the instance of
  `natDivision_familyCallReturn` at `.div` and the member `.bigDivExact`.
* `lp64Identifiers` and `lp64Function`: the identifiers of `lean_nat_div_exact` at
  `LP64ClightContext.context` (those of `NatArithRun.lp64DivIdentifiers` with the slow path
  `lean_nat_big_div_exact`) and its Clight1 function there.
* `Slice`: the program facts of `lp64Function`: distinct definition names, the adapted external
  `lean_is_scalar`, the header's `lean_unbox` (`NatArithRun.unboxDefinition`), the external of the
  contract of `lean_nat_big_div_exact` and the LP64 `lean_box`.
* `Slice.divExactReturns`: in every program with the slice, at the runtime of
  `natDivExact_callReturn` that also includes the contracts of the layer, `lp64Function` returns
  `a / b` on every pair that the ghost reads as `a` and `b` with `b ∣ a`.
* `definitions_lp64`: at `LP64ClightContext.context` the lowered definitions of
  `lean_nat_div_exact` (`DivExactClight.kindDefinitions` at `.nat`) are the external of the
  contract of `lean_nat_big_div_exact` and `lp64Function`, the definitions of `Slice.bigMember`.
* `divExactDefinitions_lp64`: at every unit whose exact quotients are `[.nat]`, the lowering's
  `ToClight.divExactDefinitions` at `LP64ClightContext.context` ends with these definitions.

These cover all programs with these call targets and every such pair, not one example. On a pair
with `¬ b ∣ a` nothing is stated.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatDivExact

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatSubClight (Identifiers)
open CertiLean.EmitC.NatArithClight (Division)
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat)
open CertiLean.Tactic.Header.NatArithRun (lp64DivIdentifiers lp64InitializationIds
  unboxDefinition)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_nat_div_exact` on every pair of numbers with `b ∣ a`, under the contracts.** Under the
premises of `NatDivision.natDivision_familyCallReturn` at `.div` whose slow path `ids.big` names
the external of the contract of `lean_nat_big_div_exact` (`Contract.NatDivExact.family`), with
the contracts of that family at a ghost with the frame law: on every `x` and `y` that the ghost
reads as `a` and `b` with `b ∣ a` in every memory that preserves the blocks of `memory`, where it
also admits the contracts, the call returns a value that the ghost reads in the final memory as
`a / b`. -/
theorem natDivExact_callReturn {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (Division.div.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (Division.div.function (objectPointer headerIds) ids) ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (Division.div.function (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (bigTarget : ExternalTarget program (Division.div.function (objectPointer headerIds) ids)
      ids.big (Contract.NatDivExact.family.entry .bigDivExact).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatDivExact.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat} (dvd : b ∣ a) (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatDivExact.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost (Division.div.function (objectPointer headerIds) ids)
      [x, y] memory (a / b) :=
  NatDivision.natDivision_familyCallReturn .div boxIds distinct isScalarTarget unboxCall
    boxTarget boxPointer rfl bigTarget isScalar contracts framed rfl memory reads
    fun notTagged readX readY => ⟨x, y, a, b, rfl, notTagged, readX, readY, dvd, rfl⟩

/-- The identifiers of `lean_nat_div_exact` in `LP64ClightContext.context`: those of
`lean_nat_div` (`NatArithRun.lp64DivIdentifiers`) with the slow path named by the symbol of the
contract of `lean_nat_big_div_exact`. -/
def lp64Identifiers : Identifiers :=
  { lp64DivIdentifiers with
    big := LP64ClightContext.sourceIdentifier
      (Contract.NatDivExact.family.spec .bigDivExact).name }

/-- The Clight1 function of `lean_nat_div_exact` at the LP64 identifiers. -/
def lp64Function : Clight.Function :=
  Division.div.function Contract.NatComparison.objectPointer lp64Identifiers

/-- The program facts of `lp64Function`: distinct definition names; the adapted external
`lean_is_scalar`; the header's `lean_unbox`, the external of `Contract.unboxEntry` or the Clight1
body of the inline header (`unboxDefinition`); the external of the contract of
`lean_nat_big_div_exact` (`Contract.NatDivExact.family`) at the identifier of its symbol; and the
header's `lean_box` (the Clight1 body over `lp64InitializationIds`). -/
structure Slice (program : CheckedProgram) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
        .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)) ∈
      program.input.definitions
  unboxMember : ∃ inline,
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, unboxDefinition inline) ∈
      program.input.definitions
  bigMember :
    (lp64Identifiers.big, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.NatDivExact.family.entry .bigDivExact).spec)) ∈
      program.input.definitions
  boxMember :
    (lp64InitializationIds.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          lp64InitializationIds))) ∈
      program.input.definitions

/-- **`lean_nat_div_exact` from the program facts.** In every program with the slice, at every
runtime that includes the adapted `lean_is_scalar`, the contracts of the layer (the header's
`lean_unbox`) and the contracts of `Contract.NatDivExact.family` at a ghost with the frame law,
`lp64Function` returns `a / b` on every `x` and `y` that the ghost reads as `a` and `b` with
`b ∣ a`: `natDivExact_callReturn` with the call of `lean_unbox` that the slice defines
(`NatArithRun.unboxCall_of_member`). -/
theorem Slice.divExactReturns (slice : Slice program)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatDivExact.family.entries runtime ghost)
    (framed : ghost.Framed) :
    ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State), b ∣ a →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.NatDivExact.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
          ghost.natOf later y = some b) →
        CallReturnsNat program runtime ghost lp64Function [x, y] memory (a / b) :=
  fun _ _ _ _ memory dvd reads =>
    natDivExact_callReturn (ids := lp64Identifiers)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
      (by decide +kernel)
      ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
      (NatArithRun.unboxCall_of_member slice.namesNodup slice.unboxMember layer (by decide +kernel))
      ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
      ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
      isScalar contracts framed dvd memory reads

/-- **The lowered definitions at LP64.** At `LP64ClightContext.context`,
`DivExactClight.kindDefinitions` of `.nat` is the external of the contract of
`lean_nat_big_div_exact` (`RuntimeHeaderClight.externalFundef` of the spec of
`Contract.NatDivExact.family.entry .bigDivExact`) at `lp64Identifiers.big`, then `lp64Function` at
the identifier of `lean_nat_div_exact`. -/
theorem definitions_lp64 :
    DivExactClight.kindDefinitions LP64ClightContext.context .nat =
      .ok [(lp64Identifiers.big, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context
            (Contract.NatDivExact.family.entry .bigDivExact).spec)),
        (LP64ClightContext.sourceIdentifier DivExactClight.Kind.nat.symbol,
          .function (.internal lp64Function))] := by
  kernel_rfl

/-- **The lowering of `lean_nat_div_exact` at LP64.** At every unit whose exact quotients
(`ToClight.divExactBodies`) are `[.nat]`, `ToClight.divExactDefinitions` at
`LP64ClightContext.context` is the adapted `lean_is_scalar` when the first flag of
`ToClight.divExactFlags` holds (no earlier part of the header definitions defines it), then the
definitions of `definitions_lp64`. The two other flags, of the `Int` callees, do not hold. -/
theorem divExactDefinitions_lp64 {items : List Surface.ExternalItem}
    (selected : ToClight.divExactBodies items = [.nat]) :
    ToClight.divExactDefinitions LP64ClightContext.context items =
      .ok ((if (ToClight.divExactFlags items).1 then
          [(LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
            .function (AdaptedHeader.isScalarFundef
              (ToClight.pointerType LP64ClightContext.context.leanObjectType)))]
        else []) ++
        [(lp64Identifiers.big, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatDivExact.family.entry .bigDivExact).spec)),
          (LP64ClightContext.sourceIdentifier DivExactClight.Kind.nat.symbol,
            .function (.internal lp64Function))]) := by
  have int64ToInt : (ToClight.divExactFlags items).2.1 = false := by
    simp [ToClight.divExactFlags, selected, DivExactClight.Kind.isInt]
  have scalarToInt : (ToClight.divExactFlags items).2.2 = false := by
    simp [ToClight.divExactFlags, selected, DivExactClight.Kind.isInt]
  unfold ToClight.divExactDefinitions
  rw [selected, int64ToInt, scalarToInt]
  generalize (ToClight.divExactFlags items).1 = isScalar
  cases isScalar <;> (show _ = _; kernel_rfl)

end CertiLean.Tactic.Header.NatDivExact
