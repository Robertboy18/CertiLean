/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithRun

/-!
# The calls of a selection of the Nat arithmetic of `lean.h` on the contract route

The lowering defines the Clight1 bodies of the kinds of `NatArithClight.Kind` that a unit declares
and does not define (`ToClight.natArithBodies`). This module states what the contract route needs
of such a selection, for every list of kinds:

* `extend`: a runtime with the contracts of `Contract.NatArith.family` (the slow paths
  `lean_nat_big_*` and `lean_big_usize_to_nat`) at a ghost added as external calls, and
  `includesOf_extend`: the extended runtime includes those contracts.
* `selectedFunctions`: the map of the source names of the operations of a list of kinds to their
  Clight1 bodies at the LP64 identifiers (`lp64Function`); `selectedFunctions_eq_none`: it maps no
  other name.
* `callsRefineAt_selected_and`: for every list of kinds without `.mod`, whose retained remainder
  needs the counts of the heap, in every program with the slice of each selected kind (`Slice`), at
  every runtime with the adapted `lean_is_scalar`, the contracts of the layer and the contracts of
  `Contract.NatArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`, the typed
  calls of the modeled externs refine over `selectedFunctions selected` under the route invariant
  `MpzTied (MpzGhost.withWord entry entryHeap) entry` joined with every predicate `other` that
  survives a step that keeps every existing block and the allocation of an MPZ object
  (`CallsRefineAt`), for every module that declares no source name of a selected operation:
  `clightCallRunAt` at `Slice.returnsApply` for each kind, joined by `callsRefineAt_selectedMap`.
* `callsRefineAt_selected`: the same under the route invariant alone (`other` is `True`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The runtime `base` with the contracts of `Contract.NatArith.family` at `ghost` added as
external calls (`ContractLayer.Call`). -/
def extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    Concrete.Runtime.Interface :=
  externalUnion base (ContractLayer.Call Contract.NatArith.family.entries ghost base)

/-- The extended runtime includes the contracts of `Contract.NatArith.family` at the ghost. -/
theorem includesOf_extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.NatArith.family.entries (extend base ghost) ghost :=
  ContractLayer.includesOf_union _ _ _

/-- The operation of every kind other than `.mod` has a source step that builds its result. -/
theorem kindOp_stepped {kind : NatArithClight.Kind} (ne : kind ≠ .mod) :
    (kindOp kind).Stepped := by
  cases kind <;> simp [kindOp, Contract.NatArith.Stepped] at ne ⊢

/-- The Clight1 functions of the kinds `selected` at the LP64 identifiers (`selectedMap`): a name
whose canonical name is the source name of the operation of a kind of `selected` maps to the
Clight1 body of the first such kind (`functions (kindOp kind) (lp64Function kind)`), and no other
name maps to a function. -/
def selectedFunctions : List NatArithClight.Kind → Lean.Name → Option Clight.Function :=
  selectedMap fun kind => functions (kindOp kind) (lp64Function kind)

/-- `selectedFunctions selected` maps no name whose canonical name is the source name of the
operation of no kind, for every list `selected` of kinds. -/
theorem selectedFunctions_eq_none {name : Lean.Name}
    (notKind : ∀ kind, Source.canonical name ≠ (kindOp kind).source)
    (selected : List NatArithClight.Kind) : selectedFunctions selected name = none := by
  induction selected with
  | nil => rfl
  | cons kind rest ih =>
    change (functions (kindOp kind) (lp64Function kind) name).or
      (selectedFunctions rest name) = none
    rw [ih]
    simp only [functions, notKind kind, ↓reduceIte, Option.or_none]

/-- Selected natural arithmetic preserves both the MPZ tie of any route and a
second invariant stable under frames and allocations. -/
theorem selectedWithInvariant {entry : BlockAllocation}
    {ghost : MpzGhost} [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (preserve :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        other allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          other laterAllocation state laterMemory)
    (grows :
      ∀ ⦃n : Nat⦄ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          other allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory →
          other laterAllocation
            (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 laterMemory)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        ghost) :
    ∀ {selected : List NatArithClight.Kind}, NatArithClight.Kind.mod ∉ selected →
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt (fun allocation state memory =>
          MpzTied ghost entry allocation state memory ∧
            other allocation state memory)
        program runtime projectionIds P (selectedFunctions selected) Source.Model.prim :=
  fun noMod sliced undeclared => callsRefineAt_selectedMap fun kind selected =>
    have ne : kind ≠ .mod := fun same => noMod (same ▸ selected)
    have framed := route.framed
    callsRefineAt_prim_of (kindOp_stepped ne)
      (fun step typed => clightCallRunAt (kindOp_stepped ne)
        ((sliced kind selected).returnsApply isScalar layer contracts framed ne)
        (fun _ _ _ _ relation both preserved =>
          mpzTied_reads Contract.NatArith.family relation both.1 preserved)
        (fun _ _ _ _ _ relation both extension preserved =>
          ⟨MpzTied.of_preservesExistingBlocks framed relation both.1 extension preserved,
            preserve both.2 relation extension preserved⟩)
        (fun _ _ allocates _ _ _ _ _ relation both extension laterNext preserved reading _ _ => by
          subst allocates
          exact ⟨mpzTied_grows rfl relation both.1 extension laterNext preserved reading,
            grows relation both.2 extension preserved⟩)
        step typed)
      fun d member => undeclared d member kind selected

/--
**The calls of a selection refine on the contract route, under a joint invariant.** For every
list `selected` of kinds without `.mod` (`noMod`), in every program with the slice of each kind of
`selected` (`sliced`), at every runtime that includes the adapted `lean_is_scalar` (`isScalar`),
the contracts of the layer (`layer`, the header's `lean_unbox`) and the contracts of
`Contract.NatArith.family` (`contracts`) at the route ghost `MpzGhost.withWord entry entryHeap`,
for every predicate `other` of the world, the source state and the memory that survives a step
that keeps the source state and every existing block (`preserve`) and the allocation of an MPZ
object at every later world and memory that keeps every existing block (`grows`), and for every
module `P` that declares no name whose canonical name is the source name of the operation of a
kind of `selected` (`undeclared`), the typed calls of the modeled externs (`Source.Model.prim`)
refine over `selectedFunctions selected` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry ∧ other` (`CallsRefineAt`).
-/
theorem callsRefineAt_selected_and {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (preserve :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        other allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          other laterAllocation state laterMemory)
    (grows :
      ∀ ⦃n : Nat⦄ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          other allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory →
          other laterAllocation
            (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 laterMemory)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        (MpzGhost.withWord entry entryHeap)) :
    ∀ {selected : List NatArithClight.Kind}, NatArithClight.Kind.mod ∉ selected →
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt (fun allocation state memory =>
          MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
            other allocation state memory)
        program runtime projectionIds P (selectedFunctions selected) Source.Model.prim :=
  selectedWithInvariant preserve grows isScalar layer contracts

/-- Selected natural arithmetic preserves the tie of any route ghost. -/
theorem selectedAtRoute {entry : BlockAllocation} {ghost : MpzGhost} [route : ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        ghost) :
    ∀ {selected : List NatArithClight.Kind}, NatArithClight.Kind.mod ∉ selected →
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt (MpzTied ghost entry) program runtime
        projectionIds P (selectedFunctions selected) Source.Model.prim :=
  fun noMod sliced undeclared => by
    simpa only [and_true] using selectedWithInvariant (P := P) (other := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) isScalar layer
      contracts noMod sliced undeclared

/--
**The calls of a selection refine on the contract route.** `callsRefineAt_selected_and` at the
predicate `True`: for every list `selected` of kinds without `.mod` (`noMod`), in every program
with the slice of each kind of `selected` (`sliced`), at every runtime that includes the adapted
`lean_is_scalar` (`isScalar`), the contracts of the layer (`layer`) and the contracts of
`Contract.NatArith.family` (`contracts`) at the route ghost `MpzGhost.withWord entry entryHeap`,
and for every module `P` that declares no name whose canonical name is the source name of the
operation of a kind of `selected` (`undeclared`), the typed calls of the modeled externs
(`Source.Model.prim`) refine over `selectedFunctions selected` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`).
-/
theorem callsRefineAt_selected {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        (MpzGhost.withWord entry entryHeap)) :
    ∀ {selected : List NatArithClight.Kind}, NatArithClight.Kind.mod ∉ selected →
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
        projectionIds P (selectedFunctions selected) Source.Model.prim :=
  selectedAtRoute isScalar layer contracts

end CertiLean.Tactic.Header.NatArithRun
