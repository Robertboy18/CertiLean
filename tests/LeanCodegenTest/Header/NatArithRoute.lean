/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatArithRoute
import LeanCodegen.Tactic.Axioms

/-!
# The calls of `lean_nat_add` and `lean_nat_sub` together on the contract route

Non-vacuity of `NatArithRun.callsRefineAt_selected` at both kinds at once:

* `bothProgram`, `slice_bothProgram`: one checked program with the slice of each kind
  (`NatArithRun.Slice`): the adapted `lean_is_scalar`, the header's external `lean_unbox`, the
  externals `lean_nat_big_add` and `lean_nat_big_sub`, the LP64 header's `lean_usize_to_nat`,
  `lean_box` and external `lean_big_usize_to_nat`, and the Clight1 bodies of both kinds.
* `bothRuntime`: the runtime of `base` with the adapted `lean_is_scalar`,
  the contracts of the layer and, by `NatArithRun.extend`, the contracts of
  `Contract.NatArith.family`, all at the route ghost.
* `both_refines`: the typed calls of the empty module refine over
  `selectedFunctions NatArithClight.Kind.all` there.
* `selectedFunctions_all`: that map takes `Nat.add` to the body of `lean_nat_add` and `Nat.sub` to
  the body of `lean_nat_sub`, and `Nat.mul` to no function.
-/

namespace LeanCodegenTest.Header.NatArithRoute

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.NatArithRun

/-- A checked program with the slice of both kinds. -/
def bothProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        [(LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
            .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)),
          (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              Contract.unboxEntry.spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.add.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .add)).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.sub.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .sub)).spec)),
          (lp64LiteralIds.usizeToNat, .function (.internal
            (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
              lp64InitializationIds lp64LiteralIds))),
          (lp64InitializationIds.box, .function (.internal
            (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
              lp64InitializationIds))),
          (lp64LiteralIds.bigUSizeToNat, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry .usizeToNat).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.add.symbol,
            .function (.internal (lp64Function .add))),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.sub.symbol,
            .function (.internal (lp64Function .sub)))]
      publicNames := [LP64ClightContext.sourceIdentifier NatArithClight.Kind.add.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.sub.symbol]
      main := LP64ClightContext.sourceIdentifier NatArithClight.Kind.add.symbol }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `bothProgram` has the slice of each kind. -/
theorem slice_bothProgram (kind : NatArithClight.Kind) : Slice bothProgram kind := by
  cases kind
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := .tail _ (.tail _ (.head _))
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        bigUSizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := .tail _ (.tail _ (.tail _ (.head _)))
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        bigUSizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) }

/-- The runtime of `base` with the adapted `lean_is_scalar`, the contracts of the layer and the
contracts of `Contract.NatArith.family`, all at the route ghost. -/
noncomputable abbrev bothRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) : Interface :=
  extend (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
      (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- **`callsRefineAt_selected` at both kinds.** At `bothProgram` and `bothRuntime`, the typed calls
of the empty module refine over `selectedFunctions NatArithClight.Kind.all` under the route
invariant. -/
theorem both_refines (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) bothProgram
      (bothRuntime base entry entryHeap) projectionIds []
      (selectedFunctions NatArithClight.Kind.all) LeanCodegen.Source.Model.prim :=
  callsRefineAt_selected (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _) (includesOf_extend _ _)
    (fun kind _ => slice_bothProgram kind) fun _ member => nomatch member

/-- `selectedFunctions NatArithClight.Kind.all` maps `Nat.add` to the Clight1 body of
`lean_nat_add`, `Nat.sub` to the Clight1 body of `lean_nat_sub`, and not `Nat.mul`. -/
theorem selectedFunctions_all :
    selectedFunctions NatArithClight.Kind.all ``Nat.add = some (lp64Function .add) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.sub = some (lp64Function .sub) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.mul = none := by
  have add : LeanCodegen.Source.canonical ``Nat.add = ``Nat.add := by decide +kernel
  have sub : LeanCodegen.Source.canonical ``Nat.sub = ``Nat.sub := by decide +kernel
  have mul : LeanCodegen.Source.canonical ``Nat.mul = ``Nat.mul := by decide +kernel
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [selectedFunctions, NatArithClight.Kind.all, functions, kindOp,
      Contract.NatArith.source, add, sub, mul]

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms slice_bothProgram both_refines selectedFunctions_all

end LeanCodegenTest.Header.NatArithRoute
