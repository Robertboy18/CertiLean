/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Header.DivExactCalls
import CertiLean.Tactic.Header.DivExactCheck
import CertiLean.Tactic.Header.IntArithClosing
import CertiLean.Tactic.Certify.ArrayCall
import CertiLeanTest.Header.NatDivExact
import CertiLeanTest.Header.IntDivExact
import CertiLean.Tactic.Axioms

/-!
# The calls of both exact quotients in one checked program

Scope: `Tactic.Header.DivExact.exactCallsRefineAt`.

* `bothProgram`: a checked program with the definitions of `NatDivExact.sliceProgram` followed
  by those of `IntDivExact.sliceProgram` that the first lacks; `natSlice_bothProgram` and
  `intSlice_bothProgram`: it has the slices of `lean_nat_div_exact` and of `lean_int_div_exact`;
  `defines_bothProgram`: its definition at the identifier of the C name of each exact quotient is
  `DivExact.lp64Function` of it.
* `natSlice_bothProgram_of_lookups` and `intSlice_bothProgram_of_lookups`: the same slices from
  the lookups of `NatDivExact.Slice.of_lookups` and `IntDivExact.Slice.of_lookups`, each evaluated
  by the kernel.
* `bothRuntime`: the runtime of a base with the adapted `lean_is_scalar`, the contracts of the
  layer and the contracts of both families at the route ghost `MpzGhost.withWord entry entryHeap`.
* `bothProgram_exactCallsRefineAt`: the premises of `exactCallsRefineAt` hold there, at the closed
  calls over the primitives with the table `Source.Model.ExactOp.table` as the call relation.

One example (one concrete program); it holds at every base runtime, entry block and heap,
projection identifiers, emitter context, caller, module and primitives.
-/

namespace CertiLeanTest.Header.DivExactCalls

open Lean.Compiler.LCNF (Decl)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header
open CertiLean.Tactic.Header.DivExact

/-- The definitions of `NatDivExact.sliceProgram`, then those of `IntDivExact.sliceProgram` that
the first lacks: `lean_scalar_to_int`, `lean_int64_to_int`, the externals of the contracts of
`lean_big_int64_to_int` and of `lean_int_big_div_exact`, and `lean_int_div_exact`. -/
def bothProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions := NatDivExact.sliceProgram.input.definitions ++
        [((IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt,
            .function (.internal IntArithRun.lp64ScalarToIntFunction)),
          (IntArithRun.lp64Identifiers.int64ToInt, .function (.internal
            (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer
              IntArithRun.lp64Identifiers))),
          (IntArithRun.lp64Identifiers.bigInt64ToInt, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.IntArith.family.entry .int64ToInt).spec)),
          (IntDivExact.lp64Big, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context
              (Contract.IntDivExact.family.entry .intBigDivExact).spec)),
          (LP64ClightContext.sourceIdentifier "lean_int_div_exact",
            .function (.internal IntDivExact.lp64Function))]
      publicNames := [LP64ClightContext.sourceIdentifier "lean_nat_div_exact",
        LP64ClightContext.sourceIdentifier "lean_int_div_exact"]
      main := LP64ClightContext.sourceIdentifier "lean_nat_div_exact" }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `bothProgram` has the slice of `lean_nat_div_exact`: the members of
`NatDivExact.sliceProgram`. -/
theorem natSlice_bothProgram : NatDivExact.Slice bothProgram where
  namesNodup := by decide +kernel
  isScalarMember := List.mem_append_left _ NatDivExact.slice_sliceProgram.isScalarMember
  unboxMember := NatDivExact.slice_sliceProgram.unboxMember.imp fun _ member =>
    List.mem_append_left _ member
  bigMember := List.mem_append_left _ NatDivExact.slice_sliceProgram.bigMember
  boxMember := List.mem_append_left _ NatDivExact.slice_sliceProgram.boxMember

/-- `bothProgram` has the slice of `lean_int_div_exact`: `lean_is_scalar`, `lean_unbox` and
`lean_box` of `NatDivExact.sliceProgram` (the identifier of `lean_box` is the same,
`IntArithRun.lp64Identifiers_box`), and the members that follow them. -/
theorem intSlice_bothProgram : IntDivExact.Slice bothProgram where
  namesNodup := natSlice_bothProgram.namesNodup
  isScalarMember := natSlice_bothProgram.isScalarMember
  scalarToIntMember := List.mem_append_right _ (.head _)
  unboxMember := natSlice_bothProgram.unboxMember
  int64ToIntMember := List.mem_append_right _ (.tail _ (.head _))
  boxMember := by
    rw [IntArithRun.lp64Identifiers_box]
    exact natSlice_bothProgram.boxMember
  bigInt64ToIntMember := List.mem_append_right _ (.tail _ (.tail _ (.head _)))
  bigMember := List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- The definition of `bothProgram` at the identifier of the C name of each exact quotient is
`lp64Function` of it: the definition there is in the list, and the names are distinct. -/
theorem defines_bothProgram (op : CertiLean.Source.Model.ExactOp) (identifier : Clight.Ident)
    (fundef : Clight.Fundef)
    (identifier_eq : LP64ClightContext.context.identifier op.symbol = some identifier)
    (member : (identifier, .function fundef) ∈ bothProgram.input.definitions) :
    fundef = .internal (lp64Function op) := by
  have defined : (LP64ClightContext.sourceIdentifier op.symbol,
      Clight.GlobDef.function (.internal (lp64Function op))) ∈ bothProgram.input.definitions := by
    cases op
    · exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain rfl := Option.some.inj identifier_eq.symm
  cases eq_of_mem_of_map_nodup natSlice_bothProgram.namesNodup member defined rfl
  rfl

/-- `bothProgram` has the slice of `lean_nat_div_exact` by its lookups: the kernel evaluates each
lookup at the recorded definitions (the definitions themselves have no decidable equality). -/
theorem natSlice_bothProgram_of_lookups : NatDivExact.Slice bothProgram :=
  NatDivExact.Slice.of_lookups (by decide +kernel) (by kernel_rfl) ⟨false, by kernel_rfl⟩
    (by kernel_rfl) (by kernel_rfl)

/-- `bothProgram` has the slice of `lean_int_div_exact` by its lookups, each evaluated by the
kernel. -/
theorem intSlice_bothProgram_of_lookups : IntDivExact.Slice bothProgram :=
  IntDivExact.Slice.of_lookups (by decide +kernel) (by kernel_rfl) (by kernel_rfl)
    ⟨false, by kernel_rfl⟩ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- The runtime of `base` with the adapted `lean_is_scalar`, the contracts of the layer and the
contracts of both families (`Contract.NatDivExact.family.entries` and
`Contract.IntDivExact.callEntries`), all at the route ghost `MpzGhost.withWord entry entryHeap`. -/
noncomputable abbrev bothRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Interface :=
  externalUnion (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
      (MpzGhost.withWord entry entryHeap))
    (ContractLayer.Call (Contract.NatDivExact.family.entries ++ Contract.IntDivExact.callEntries)
      (MpzGhost.withWord entry entryHeap)
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base)
        (MpzGhost.withWord entry entryHeap)))

/-- **The satisfiability instance of `exactCallsRefineAt`.** At `bothProgram` and
`bothRuntime base entry entryHeap`, the calls of `Source.Model.ExactOp.table` refine under
`MpzTied` at the route ghost, at the closed calls over the primitives with the table, for every
projection identifiers, emitter context, caller, module and primitives; the contracts of both
families are in the runtime by `ContractLayer.includesOf_union`. -/
theorem bothProgram_exactCallsRefineAt (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context) (caller : Clight.Function) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) :
    TableCallsRefineAt CertiLean.Source.Model.ExactOp.table
      (MpzTied (MpzGhost.withWord entry entryHeap) entry) bothProgram
      (bothRuntime base entry entryHeap) projectionIds P primitives directContext caller
      (CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable CertiLean.Source.Model.ExactOp.table).call
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave) :=
  exactCallsRefineAt natSlice_bothProgram intSlice_bothProgram
    (((IsScalarRuntimeLayer.includes_extend base).lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _)
    ((ContractLayer.includesOf_union _ _ _).mono fun _ member => List.mem_append_left _ member)
    ((ContractLayer.includesOf_union _ _ _).mono fun _ member => List.mem_append_right _ member)
    defines_bothProgram (fun _ _ _ _ _ none => none) fun _ _ _ _ _ call => call

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natSlice_bothProgram intSlice_bothProgram defines_bothProgram
  bothProgram_exactCallsRefineAt exactCallsRefineAt natSlice_bothProgram_of_lookups
  intSlice_bothProgram_of_lookups

end CertiLeanTest.Header.DivExactCalls
