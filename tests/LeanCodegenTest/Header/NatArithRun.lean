/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatArithRun
import LeanCodegenTest.Header.NatArithBig
import LeanCodegen.EndToEnd.Config

/-!
# The call runs of `lean_nat_add` and `lean_nat_sub` for `Nat.add` and `Nat.sub` at the ghost of
the route

Scope: `Tactic.Header.NatArithRun.clightCallRunAt_mpzTied` (and so `clightCallRunAt`) and
`callsRefineAt_prim` at `Nat.add` and `Nat.sub`.

* `routeRuntime`: the runtime with the adapted `lean_is_scalar` and the contracts of
  `NatArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`.
* `routeRuntime_includes`: it includes those contracts at that ghost.
* `natSub_returns`: the premise `returns` (`ReturnsApply`) holds there for `lean_nat_sub`, by
  `natSub_callReturn`.
* `natSub_run`: the premises of `clightCallRunAt_mpzTied` hold at `fullSubProgram` and
  `routeRuntime`: every source step of `Nat.sub` has a `ClightCallRunAt` of `lean_nat_sub` under
  the invariant `MpzTied` of the route.
* `natSub_run_tagged`: the same at the source step `5 - 3` on two tagged values, from every state.
* `natSub_refines`: the premises of `callsRefineAt_prim` hold there, for every module that
  declares no name whose canonical name is `Nat.sub` (the empty module among them).
* `natAdd_returns`, `natAdd_run`, `natAdd_run_overflow` and `natAdd_refines`: the same for
  `lean_nat_add` of `fullAddProgram` and `Nat.add`, by `natAdd_callReturn`; the source step at
  `natAdd_run_overflow` is `2 ^ 62 + 2 ^ 62` on two tagged values, which allocates.
* `definitionsIn_lp64`: at LP64 the lowered definitions of `lean_nat_add` and `lean_nat_sub`
  (`NatArithClight.definitionsIn` of `NatArithClight.Kind.all`) are, by `kindDefinitions_lp64`,
  the externals of the contracts of `lean_nat_big_add` and `lean_nat_big_sub` and the Clight1
  bodies at the LP64 identifiers; `bigFundef_lp64` gives those externals in the form of the
  premise `bigTarget` of `natAdd_callReturn` and `natSub_callReturn`, and `lp64_distinct` the
  distinctness premises of both at the LP64 identifiers.
* `sliceProgram`, `slice_sliceProgram`: a checked program with the slice of each kind (`Slice`),
  whose `lean_unbox` is the header's external; `sliceRuntime_includes`, `slice_returns` and
  `slice_refines`: at a runtime with the contracts of the layer and of `NatArith.family` at the
  route ghost, `Slice.returnsApply` gives the premise `returns` of each kind (with
  `Unbox.UnboxCall.external`), and `callsRefineAt_prim` its typed calls.
* `header_slice`: the LP64 header (`EndToEnd.lp64Header`) defines `lean_unbox`, `lean_box`,
  `lean_usize_to_nat` and `lean_big_usize_to_nat` at the identifiers and with the definitions of
  `Slice`.
-/

namespace LeanCodegenTest.Header.NatArithRun

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.NatArithRun
open LeanCodegen.Tactic.Header.NatArithBig (natAdd_callReturn natSub_callReturn)
open LeanCodegen.EmitC.NatAddClight (clight1NatAddFunction)
open LeanCodegen.EmitC.NatSubClight (clight1NatSubFunction)
open LeanCodegenTest.Header.NatArithBig (fullAddProgram fullSubProgram ids subIds headerIds pointer)

/-- The runtime of `base` with the adapted `lean_is_scalar` and the contracts of
`NatArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`. -/
abbrev routeRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) : Interface :=
  externalUnion (IsScalarRuntimeLayer.extend base)
    (ContractLayer.Call Contract.NatArith.family.entries (MpzGhost.withWord entry entryHeap)
      (IsScalarRuntimeLayer.extend base))

/-- `routeRuntime` includes the contracts of `NatArith.family` at the route ghost. -/
theorem routeRuntime_includes (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    ContractLayer.IncludesOf Contract.NatArith.family.entries (routeRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- **The premise `returns` for `Nat.sub`.** At `fullSubProgram` and
`routeRuntime base entry entryHeap`, `natSub_callReturn` runs `lean_nat_sub` on every pair of
numbers that the route ghost reads (`ReturnsApply`). -/
theorem natSub_returns (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    ReturnsApply fullSubProgram (routeRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) .sub (clight1NatSubFunction pointer subIds) :=
  fun _ _ _ _ memory reads =>
    natSub_callReturn (program := fullSubProgram) (runtime := routeRuntime base entry entryHeap)
      (ids := subIds) (headerIds := headerIds) LeanCodegenTest.Header.NatSubSmall.boxIds
      (by decide) ⟨by decide, .head _, by decide⟩
      (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
      ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩ rfl
      ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
      ((IsScalarRuntimeLayer.includes_extend base).lift _)
      (routeRuntime_includes base entry entryHeap) (MpzGhost.withWord_framed entry entryHeap)
      memory reads

/-- **The satisfiability instance of `clightCallRunAt_mpzTied`.** At `fullSubProgram` and
`routeRuntime base entry entryHeap`, every source step of `Nat.sub` has a `ClightCallRunAt` of
`lean_nat_sub` under `MpzTied (MpzGhost.withWord entry entryHeap) entry`. -/
theorem natSub_run (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    {va vb result : LeanCodegen.Runtime.Value} {state finalState : LeanCodegen.Runtime.State}
    (step : LeanCodegen.Source.Model.Prim ``Nat.sub [va, vb] state finalState result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) fullSubProgram
      (routeRuntime base entry entryHeap) projectionIds (clight1NatSubFunction pointer subIds)
      (fun _ => True) [va, vb] state finalState result :=
  clightCallRunAt_mpzTied (op := .sub) (Or.inr (Or.inl rfl))
    (natSub_returns base entry entryHeap) step trivial

/-- **`natSub_run` at a source step.** From every state, the source step of `Nat.sub` on the
tagged `5` and `3` returns the tagged `2`, and it has a `ClightCallRunAt` of `lean_nat_sub`. -/
theorem natSub_run_tagged (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (state : LeanCodegen.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) fullSubProgram
      (routeRuntime base entry entryHeap) projectionIds (clight1NatSubFunction pointer subIds)
      (fun _ => True) [.tagged 5, .tagged 3] state state (.tagged 2) :=
  natSub_run base entry entryHeap projectionIds
    (.natSub (a := 5) (b := 3) (LeanCodegen.Source.Model.NatRep.small (by decide))
      (LeanCodegen.Source.Model.NatRep.small (by decide)) (.natImmediate (by decide)))

/-- **The satisfiability instance of `callsRefineAt_prim`.** At `fullSubProgram` and
`routeRuntime base entry entryHeap`, for every module `P` that declares no name whose canonical
name is `Nat.sub`, the typed calls of the modeled externs refine over
`functions .sub (clight1NatSubFunction pointer subIds)` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry`. -/
theorem natSub_refines (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, LeanCodegen.Source.canonical d.name ≠ ``Nat.sub) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) fullSubProgram
      (routeRuntime base entry entryHeap) projectionIds P
      (functions .sub (clight1NatSubFunction pointer subIds)) LeanCodegen.Source.Model.prim :=
  callsRefineAt_prim (op := .sub) (Or.inr (Or.inl rfl)) (natSub_returns base entry entryHeap)
    undeclared

/-- The empty module declares no name whose canonical name is `Nat.sub`. -/
example (base : Interface) (entry : BlockAllocation) (entryHeap : LeanCodegen.Runtime.Heap)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) fullSubProgram
      (routeRuntime base entry entryHeap) projectionIds []
      (functions .sub (clight1NatSubFunction pointer subIds)) LeanCodegen.Source.Model.prim :=
  natSub_refines base entry entryHeap projectionIds (fun _ member => nomatch member)

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms routeRuntime_includes natSub_returns natSub_run natSub_run_tagged natSub_refines

/-- **The premise `returns` for `Nat.add`.** At `fullAddProgram` and
`routeRuntime base entry entryHeap`, `natAdd_callReturn` runs `lean_nat_add` on every pair of
numbers that the route ghost reads (`ReturnsApply`). -/
theorem natAdd_returns (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    ReturnsApply fullAddProgram (routeRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) .add (clight1NatAddFunction pointer ids) :=
  fun _ _ _ _ memory reads =>
    natAdd_callReturn (program := fullAddProgram) (runtime := routeRuntime base entry entryHeap)
      (ids := ids) (headerIds := headerIds) LeanCodegenTest.Header.NatAddSmall.boxIds
      (literalIds := LeanCodegenTest.Header.NatAddSmall.literalIds)
      (by decide) (by decide) (by decide) (by decide) ⟨by decide, .head _, by decide⟩
      (.internal rfl ⟨by decide, .tail _ (.head _), by decide⟩)
      ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
      ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
      ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩
      ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩ rfl
      ((IsScalarRuntimeLayer.includes_extend base).lift _)
      (routeRuntime_includes base entry entryHeap) (MpzGhost.withWord_framed entry entryHeap)
      memory reads

/-- **The satisfiability instance of `clightCallRunAt_mpzTied` at `Nat.add`.** At
`fullAddProgram` and `routeRuntime base entry entryHeap`, every source step of `Nat.add` has a
`ClightCallRunAt` of `lean_nat_add` under `MpzTied (MpzGhost.withWord entry entryHeap) entry`. -/
theorem natAdd_run (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    {va vb result : LeanCodegen.Runtime.Value} {state finalState : LeanCodegen.Runtime.State}
    (step : LeanCodegen.Source.Model.Prim ``Nat.add [va, vb] state finalState result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) fullAddProgram
      (routeRuntime base entry entryHeap) projectionIds (clight1NatAddFunction pointer ids)
      (fun _ => True) [va, vb] state finalState result :=
  clightCallRunAt_mpzTied (op := .add) (Or.inl rfl) (natAdd_returns base entry entryHeap) step
    trivial

/-- **`natAdd_run` at a source step that allocates.** From every state, the source step of
`Nat.add` on the tagged `2 ^ 62` and `2 ^ 62` returns a fresh MPZ object for `2 ^ 63`, and it
has a `ClightCallRunAt` of `lean_nat_add`. -/
theorem natAdd_run_overflow (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (state : LeanCodegen.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) fullAddProgram
      (routeRuntime base entry entryHeap) projectionIds (clight1NatAddFunction pointer ids)
      (fun _ => True) [.tagged (2 ^ 62), .tagged (2 ^ 62)]
      state (state.allocate (LeanCodegen.Runtime.HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).1
      (state.allocate (LeanCodegen.Runtime.HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).2 :=
  natAdd_run base entry entryHeap projectionIds
    (.natAdd (a := 2 ^ 62) (b := 2 ^ 62) (LeanCodegen.Source.Model.NatRep.small (by decide))
      (LeanCodegen.Source.Model.NatRep.small (by decide)) (.natMPZ (by decide)))

/-- **The satisfiability instance of `callsRefineAt_prim` at `Nat.add`.** At `fullAddProgram`
and `routeRuntime base entry entryHeap`, for every module `P` that declares no name whose
canonical name is `Nat.add`, the typed calls of the modeled externs refine over
`functions .add (clight1NatAddFunction pointer ids)` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry`. -/
theorem natAdd_refines (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, LeanCodegen.Source.canonical d.name ≠ ``Nat.add) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) fullAddProgram
      (routeRuntime base entry entryHeap) projectionIds P
      (functions .add (clight1NatAddFunction pointer ids)) LeanCodegen.Source.Model.prim :=
  callsRefineAt_prim (op := .add) (Or.inl rfl) (natAdd_returns base entry entryHeap) undeclared

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natAdd_returns natAdd_run natAdd_run_overflow natAdd_refines

/-- **The lowered definitions at LP64.** Both kinds of `NatArithClight.Kind.all` lower to the
external of the contract of their slow path and their Clight1 body at the LP64 identifiers. -/
theorem definitionsIn_lp64 :
    NatArithClight.definitionsIn LP64ClightContext.context NatArithClight.Kind.all =
      .ok (NatArithClight.Kind.all.flatMap fun kind =>
        [(LP64ClightContext.sourceIdentifier kind.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big (kindOp kind))).spec)),
          (LP64ClightContext.sourceIdentifier kind.symbol,
            .function (.internal (lp64Function kind)))]) := by
  simp only [NatArithClight.definitionsIn, NatArithClight.Kind.all, List.mapM_cons,
    List.mapM_nil, kindDefinitions_lp64]
  rfl

/-- The lowered external of the slow path of a kind is the external of its contract at
`lean_object * (lean_object *, lean_object *)`, the form of the premise `bigTarget` of
`natAdd_callReturn` and `natSub_callReturn`. -/
theorem bigFundef_lp64 (kind : NatArithClight.Kind) :
    RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.NatArith.family.entry (.big (kindOp kind))).spec =
      .external (Contract.NatArith.family.entry (.big (kindOp kind))).external
        [Contract.NatComparison.objectPointer, Contract.NatComparison.objectPointer]
        Contract.NatComparison.objectPointer Clight.defaultCallingConvention := by
  cases kind <;> rfl

/-- The distinctness premises of `natAdd_callReturn` and `natSub_callReturn` at the LP64
identifiers. -/
theorem lp64_distinct :
    lp64AddIdentifiers.first ≠ lp64AddIdentifiers.second ∧
      lp64AddIdentifiers.firstUnboxTemporary ≠ lp64AddIdentifiers.secondUnboxTemporary ∧
      [lp64SubIdentifiers.first, lp64SubIdentifiers.second, lp64SubIdentifiers.firstValue,
        lp64SubIdentifiers.secondValue].Nodup := by
  decide +kernel

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms definitionsIn_lp64 bigFundef_lp64 lp64_distinct

/-- A checked program with the slice of `kind`: the adapted `lean_is_scalar`, the header's
external `lean_unbox`, the external of the slow path of `kind`, the LP64 header's
`lean_usize_to_nat`, `lean_box` and external `lean_big_usize_to_nat`, and the Clight1 body of
`kind` at the LP64 identifiers. -/
def sliceProgram (kind : NatArithClight.Kind) : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        [(LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
            .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)),
          (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              Contract.unboxEntry.spec)),
          (LP64ClightContext.sourceIdentifier kind.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big (kindOp kind))).spec)),
          (lp64LiteralIds.usizeToNat, .function (.internal
            (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
              lp64InitializationIds lp64LiteralIds))),
          (lp64InitializationIds.box, .function (.internal
            (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
              lp64InitializationIds))),
          (lp64LiteralIds.bigUSizeToNat, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry .usizeToNat).spec)),
          (LP64ClightContext.sourceIdentifier kind.symbol,
            .function (.internal (lp64Function kind)))]
      publicNames := [LP64ClightContext.sourceIdentifier kind.symbol]
      main := LP64ClightContext.sourceIdentifier kind.symbol }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `sliceProgram kind` has the slice of `kind`. -/
theorem slice_sliceProgram (kind : NatArithClight.Kind) : Slice (sliceProgram kind) kind where
  namesNodup := by cases kind <;> decide +kernel
  isScalarMember := .head _
  unboxMember := ⟨false, .tail _ (.head _)⟩
  bigMember := .tail _ (.tail _ (.head _))
  usizeToNatMember := .tail _ (.tail _ (.tail _ (.head _)))
  boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  bigUSizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- The runtime of `base` with the adapted `lean_is_scalar`, the contracts of the layer and the
contracts of `NatArith.family`, both at the route ghost `MpzGhost.withWord entry entryHeap`. -/
noncomputable abbrev sliceRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) : Interface :=
  externalUnion (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
      (MpzGhost.withWord entry entryHeap))
    (ContractLayer.Call Contract.NatArith.family.entries (MpzGhost.withWord entry entryHeap)
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
        (MpzGhost.withWord entry entryHeap)))

/-- `sliceRuntime` includes the contracts of `NatArith.family` at the route ghost. -/
theorem sliceRuntime_includes (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    ContractLayer.IncludesOf Contract.NatArith.family.entries (sliceRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- **The satisfiability instance of `Slice.returnsApply`.** At `sliceProgram kind` and
`sliceRuntime base entry entryHeap`, the Clight1 body of `kind`, whose `lean_unbox` is the
header's external, returns the number of its operation on every pair of numbers that the route
ghost reads. -/
theorem slice_returns (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (kind : NatArithClight.Kind) :
    ReturnsApply (sliceProgram kind) (sliceRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) (kindOp kind) (lp64Function kind) :=
  (slice_sliceProgram kind).returnsApply
    (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _) (sliceRuntime_includes base entry entryHeap)
    (MpzGhost.withWord_framed entry entryHeap)

/-- **`callsRefineAt_prim` at the slice.** At `sliceProgram kind` and
`sliceRuntime base entry entryHeap`, the typed calls of the empty module refine over
`functions (kindOp kind) (lp64Function kind)` under the route invariant. -/
theorem slice_refines (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (kind : NatArithClight.Kind) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (sliceProgram kind)
      (sliceRuntime base entry entryHeap) projectionIds []
      (functions (kindOp kind) (lp64Function kind)) LeanCodegen.Source.Model.prim :=
  callsRefineAt_prim (op := kindOp kind)
    (by cases kind <;> simp [kindOp, Contract.NatArith.Stepped])
    (slice_returns base entry entryHeap kind) (fun _ member => nomatch member)

set_option maxRecDepth 20000 in
/-- **The LP64 header defines the header functions of `Slice`.** `EndToEnd.lp64Header`, the
header of every input with `inlineClosure = false`, defines `lean_unbox` as the external of
`Contract.unboxEntry`, `lean_usize_to_nat` and `lean_box` as the Clight1 bodies over
`lp64InitializationIds` and `lp64LiteralIds`, and `lean_big_usize_to_nat` as the external of
the contract `Contract.NatArith.family.entry .usizeToNat`. -/
theorem header_slice :
    LeanCodegen.EndToEnd.lp64Header.definitions.lookup
        (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName) =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        Contract.unboxEntry.spec)) ∧
    LeanCodegen.EndToEnd.lp64Header.definitions.lookup lp64LiteralIds.usizeToNat =
      some (.function (.internal (Clight1.LiteralHeader.usizeToNatFunction
        LP64ClightContext.context lp64InitializationIds lp64LiteralIds))) ∧
    LeanCodegen.EndToEnd.lp64Header.definitions.lookup lp64InitializationIds.box =
      some (.function (.internal (Clight1.InitializationHeader.boxFunction
        LP64ClightContext.context lp64InitializationIds))) ∧
    LeanCodegen.EndToEnd.lp64Header.definitions.lookup lp64LiteralIds.bigUSizeToNat =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.NatArith.family.entry .usizeToNat).spec)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms slice_sliceProgram sliceRuntime_includes slice_returns slice_refines header_slice
  Slice.returnsApply

end LeanCodegenTest.Header.NatArithRun
