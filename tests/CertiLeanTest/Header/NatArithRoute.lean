/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Nat.ArithCounted
import CertiLean.Tactic.Axioms

/-!
# The calls of the Nat arithmetic of `lean.h` together on the contract route

Non-vacuity of `NatArithRun.callsRefineAt_selected` at all kinds but `.mod` at once, and of
`NatArithRun.callsRefineAt_selected_withCounts` at all kinds at once:

* `bothProgram`, `slice_bothProgram`: one checked program with the slice of each kind
  (`NatArithRun.Slice`): the adapted `lean_is_scalar`, the header's external `lean_unbox`, the
  externals `lean_nat_big_add`, `lean_nat_big_sub`, `lean_nat_big_div` and `lean_nat_big_mod`, the
  LP64 header's `lean_usize_to_nat`, `lean_box` and external `lean_big_usize_to_nat`, the Clight1
  bodies of all kinds, the externals `lean_nat_big_mul` and `lean_nat_overflow_mul` of
  `lean_nat_mul`, and the externals `lean_nat_big_land`, `lean_nat_big_lor`, `lean_nat_big_xor`
  and `lean_nat_big_shiftr`.
* `bothRuntime`: the runtime of `base` with the adapted `lean_is_scalar`,
  the contracts of the layer and, by `NatArithRun.extend`, the contracts of
  `Contract.NatArith.family`, all at the route ghost.
* `both_refines`: the typed calls of the empty module refine over
  `selectedFunctions [.add, .sub, .div, .mul]` there, under the route invariant.
* `all_refines_withCounts`: they refine over `selectedFunctions NatArithClight.Kind.all` under the
  counts of the heap and the route invariant.
* `selectedFunctions_all`: that map takes `Nat.add`, `Nat.sub`, `Nat.div`, `Nat.mod`,
  `Nat.mul`, `Nat.land`, `Nat.lor`, `Nat.xor` and `Nat.shiftRight` to the bodies of
  `lean_nat_add`, `lean_nat_sub`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_mul`, `lean_nat_land`,
  `lean_nat_lor`, `lean_nat_lxor` and `lean_nat_shiftr`, and `Nat.pow` to no function.
-/

namespace CertiLeanTest.Header.NatArithRoute

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header.NatArithRun

/-- A checked program with the slice of every kind. -/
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
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.div.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .div)).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.mod.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .mod)).spec)),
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
            .function (.internal (lp64Function .sub))),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.div.symbol,
            .function (.internal (lp64Function .div))),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.mod.symbol,
            .function (.internal (lp64Function .mod))),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.mul.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .mul)).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.mul.symbol,
            .function (.internal (lp64Function .mul))),
          overflowDefinition,
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.land.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .land)).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.land.symbol,
            .function (.internal (lp64Function .land))),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.lor.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .lor)).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.lor.symbol,
            .function (.internal (lp64Function .lor))),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.xor.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .xor)).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.xor.symbol,
            .function (.internal (lp64Function .xor))),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.shiftRight.bigName, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.NatArith.family.entry (.big .shiftRight)).spec)),
          (LP64ClightContext.sourceIdentifier NatArithClight.Kind.shiftRight.symbol,
            .function (.internal (lp64Function .shiftRight)))]
      publicNames := [LP64ClightContext.sourceIdentifier NatArithClight.Kind.add.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.sub.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.div.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.mod.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.mul.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.land.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.lor.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.xor.symbol,
        LP64ClightContext.sourceIdentifier NatArithClight.Kind.shiftRight.symbol]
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
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := .tail _ (.tail _ (.tail _ (.head _)))
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := List.mem_iff_getElem?.mpr ⟨13, rfl⟩
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := fun _ => List.mem_iff_getElem?.mpr ⟨15, rfl⟩ }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := List.mem_iff_getElem?.mpr ⟨16, rfl⟩
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := List.mem_iff_getElem?.mpr ⟨18, rfl⟩
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := List.mem_iff_getElem?.mpr ⟨20, rfl⟩
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }
  · exact
      { namesNodup := by decide +kernel
        isScalarMember := .head _
        unboxMember := ⟨false, .tail _ (.head _)⟩
        bigMember := List.mem_iff_getElem?.mpr ⟨22, rfl⟩
        usizeToNatMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        boxMember := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        bigUSizeToNatMember :=
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        overflowMember := nofun }

/-- The runtime of `base` with the adapted `lean_is_scalar`, the contracts of the layer and the
contracts of `Contract.NatArith.family`, all at the route ghost. -/
noncomputable abbrev bothRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Interface :=
  extend (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
      (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- **`callsRefineAt_selected` at all kinds but `.mod`.** At `bothProgram` and `bothRuntime`, the
typed calls of the empty module refine over `selectedFunctions [.add, .sub, .div, .mul]` under the
route invariant. -/
theorem both_refines (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) bothProgram
      (bothRuntime base entry entryHeap) projectionIds []
      (selectedFunctions [.add, .sub, .div, .mul]) CertiLean.Source.Model.prim :=
  callsRefineAt_selected (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _) (includesOf_extend _ _) (by decide)
    (fun kind _ => slice_bothProgram kind) fun _ member => nomatch member

/-- **`callsRefineAt_selected_withCounts` at all kinds.** At `bothProgram` and `bothRuntime`, the
typed calls of the empty module refine over `selectedFunctions NatArithClight.Kind.all` under
`WithCounts 0` of the route invariant. -/
theorem all_refines_withCounts (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) bothProgram
      (bothRuntime base entry entryHeap) projectionIds []
      (selectedFunctions NatArithClight.Kind.all) CertiLean.Source.Model.prim :=
  callsRefineAt_selected_withCounts (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _) (includesOf_extend _ _)
    (fun kind _ => slice_bothProgram kind) fun _ member => nomatch member

/-- `selectedFunctions NatArithClight.Kind.all` maps `Nat.add` to the Clight1 body of
`lean_nat_add`, `Nat.sub` to the Clight1 body of `lean_nat_sub`, `Nat.div` to the Clight1 body of
`lean_nat_div`, `Nat.mod` to the Clight1 body of `lean_nat_mod`, `Nat.mul` to the Clight1 body of
`lean_nat_mul`, `Nat.land`, `Nat.lor`, `Nat.xor` and `Nat.shiftRight` to the Clight1 bodies of
`lean_nat_land`, `lean_nat_lor`, `lean_nat_lxor` and `lean_nat_shiftr`, and not `Nat.pow`. -/
theorem selectedFunctions_all :
    selectedFunctions NatArithClight.Kind.all ``Nat.add = some (lp64Function .add) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.sub = some (lp64Function .sub) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.div = some (lp64Function .div) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.mod = some (lp64Function .mod) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.mul = some (lp64Function .mul) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.land = some (lp64Function .land) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.lor = some (lp64Function .lor) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.xor = some (lp64Function .xor) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.shiftRight =
        some (lp64Function .shiftRight) ∧
      selectedFunctions NatArithClight.Kind.all ``Nat.pow = none := by
  have add : CertiLean.Source.canonical ``Nat.add = ``Nat.add := by decide +kernel
  have sub : CertiLean.Source.canonical ``Nat.sub = ``Nat.sub := by decide +kernel
  have div : CertiLean.Source.canonical ``Nat.div = ``Nat.div := by decide +kernel
  have mod : CertiLean.Source.canonical ``Nat.mod = ``Nat.mod := by decide +kernel
  have mul : CertiLean.Source.canonical ``Nat.mul = ``Nat.mul := by decide +kernel
  have land : CertiLean.Source.canonical ``Nat.land = ``Nat.land := by decide +kernel
  have lor : CertiLean.Source.canonical ``Nat.lor = ``Nat.lor := by decide +kernel
  have pow : CertiLean.Source.canonical ``Nat.pow = ``Nat.pow := by decide +kernel
  have xor : CertiLean.Source.canonical ``Nat.xor = ``Nat.xor := by decide +kernel
  have shiftRight : CertiLean.Source.canonical ``Nat.shiftRight = ``Nat.shiftRight := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [selectedFunctions, selectedMap, NatArithClight.Kind.all, functions, kindOp,
      Contract.NatArith.source, add, sub, div, mod, mul, land, lor, pow, xor, shiftRight]

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms slice_bothProgram both_refines all_refines_withCounts selectedFunctions_all

end CertiLeanTest.Header.NatArithRoute
