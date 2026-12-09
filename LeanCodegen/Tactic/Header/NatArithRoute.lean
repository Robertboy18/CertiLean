/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.NatArithRun

/-!
# The calls of a selection of the Nat arithmetic of `lean.h` on the contract route

The lowering defines the Clight1 bodies of the kinds of `NatArithClight.Kind` that a unit declares
and does not define (`ToClight.natArithBodies`). This module states what the contract route needs
of such a selection, for every list of kinds:

* `extend`: a runtime with the contracts of `Contract.NatArith.family` (the slow paths
  `lean_nat_big_*` and `lean_big_usize_to_nat`) at a ghost added as external calls, and
  `includesOf_extend`: the extended runtime includes those contracts.
* `selectedFunctions`: the map of the source names of the operations of a list of kinds to their
  Clight1 bodies at the LP64 identifiers (`lp64Function`).
* `callsRefineAt_selected`: in every program with the slice of each selected kind (`Slice`), at
  every runtime with the adapted `lean_is_scalar`, the contracts of the layer and the contracts of
  `Contract.NatArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`, the typed
  calls of the modeled externs refine over `selectedFunctions selected` under the route invariant
  `MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`), for every module that
  declares no source name of a selected operation: `callsRefineAt_prim` at `Slice.returnsApply`
  for each kind, joined by `CallsRefineAt.or`.
-/

namespace LeanCodegen.Tactic.Header.NatArithRun

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The runtime `base` with the contracts of `Contract.NatArith.family` at `ghost` added as
external calls (`ContractLayer.Call`). -/
def extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    Concrete.Runtime.Interface :=
  externalUnion base (ContractLayer.Call Contract.NatArith.family.entries ghost base)

/-- The extended runtime includes the contracts of `Contract.NatArith.family` at the ghost. -/
theorem includesOf_extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.NatArith.family.entries (extend base ghost) ghost :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- The operation of every kind has a source step. -/
theorem kindOp_stepped (kind : NatArithClight.Kind) : (kindOp kind).Stepped := by
  cases kind <;> simp [kindOp, Contract.NatArith.Stepped]

/-- The Clight1 functions of the kinds `selected` at the LP64 identifiers: a name whose canonical
name is the source name of the operation of a kind of `selected` maps to the Clight1 body of the
first such kind (`functions (kindOp kind) (lp64Function kind)`), and no other name maps to a
function. -/
def selectedFunctions : List NatArithClight.Kind → Lean.Name → Option Clight.Function
  | [] => fun _ => none
  | kind :: rest => fun name =>
      (functions (kindOp kind) (lp64Function kind) name).or (selectedFunctions rest name)

/--
**The calls of a selection refine on the contract route.** For every list `selected` of kinds,
in every program with the slice of each kind of `selected` (`sliced`), at every runtime that
includes the adapted `lean_is_scalar` (`isScalar`), the contracts of the layer (`layer`, the
header's `lean_unbox`) and the contracts of `Contract.NatArith.family` (`contracts`) at the route
ghost `MpzGhost.withWord entry entryHeap`, and for every module `P` that declares no name whose
canonical name is the source name of the operation of a kind of `selected` (`undeclared`), the
typed calls of the modeled externs (`Source.Model.prim`) refine over `selectedFunctions selected`
under `MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`).
-/
theorem callsRefineAt_selected {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        (MpzGhost.withWord entry entryHeap)) :
    ∀ {selected : List NatArithClight.Kind},
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
        projectionIds P (selectedFunctions selected) Source.Model.prim
  | [], _, _ => by
    intro _ _ _ _ _ _ _ mapped
    exact absurd mapped (by simp [selectedFunctions])
  | kind :: _, sliced, undeclared =>
    CallsRefineAt.or
      (callsRefineAt_prim (kindOp_stepped kind)
        ((sliced kind List.mem_cons_self).returnsApply isScalar layer contracts
          (MpzGhost.withWord_framed entry entryHeap))
        fun d member => undeclared d member kind List.mem_cons_self)
      (callsRefineAt_selected isScalar layer contracts
        (fun other member => sliced other (List.mem_cons_of_mem _ member))
        fun d member other selected =>
          undeclared d member other (List.mem_cons_of_mem _ selected))

end LeanCodegen.Tactic.Header.NatArithRun
