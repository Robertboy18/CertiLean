/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.Externs
import CertiLean.Tactic.Certify.Route.IntArith
import CertiLean.EndToEnd.Rows.NatAbsCall
import CertiLean.EndToEnd.Closing.OfBitVec

/-!
# The function map of a module on the counted route

A claim of the counted route is over a map from the names that the bodies call to their C functions:
the members of the module, linked functions, and the functions of `lean.h` with a Clight body.
`RouteFunctions` is all that a claim asks of this map, so a new function of `lean.h` adds one map
with its proof and changes no claim.

* `RouteFunctions need externs program base projectionIds P functions`: the calls of the modeled
  externs refine over `functions` under the counts and the tie of the route, and no operation of a
  table of standard externs has a function there.
* `RouteFunctions.restrict`: a part of such a map is one, such as the map without the names of the
  closed terms (`RouteFunctions.withoutTables`); `RouteFunctions.or`: two of them together are one.
* `CalleeEntryReady.routeFunctions`: the map of a module with the comparisons of the registry, the
  conversions and the Nat and the `Int` arithmetic of `lean.h` is one.
* `TableKeeps.natAbsCallsRefineAt`: the calls of `Int.natAbs` refine under the counts and every tie
  with the laws of the tables that survives a decrement. `CalleeEntryReady.routeFunctions_natAbs`:
  the map with `lean_nat_abs` is one (`Closing.Input.natAbsIntFunctions`), at `externs = .tables gives`,
  where the runtime has the contract of the slow path of `lean_int_to_nat`.
* `RouteFunctions.ofBitVec`: the map of the `ofBitVec` conversions is one, at runtimes with the
  reference counts, since the C functions release their argument by the external `lean_dec`.
  `RouteFunctions.withConversions`: a map of a module joined with them is one
  (`Closing.withConversions`).

All results hold for every program, module, ghost of the route and entry memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC
open CertiLean.Tactic.Header

/--
**The calls of `Int.natAbs` refine under the counts and every tie with the laws of the tables that
survives a decrement** (`decrement`: `lean_nat_abs` takes a reference to a nonnegative argument,
which `lean_int_to_nat` gives back). In every program with the facts `targets` of `lean_nat_abs`, at
a runtime with the adapted `lean_is_scalar`, the reference counts, the contracts of the layer and
those of `Contract.NatAbs.family` and `Contract.IntArith.family` at a ghost of the route, for every
module `P` that declares no name whose canonical name is `Int.natAbs` (`undeclared`).
`NatAbs.Targets.callsRefineAt_countedRoute` is the same at the tie of the ghost alone.
-/
theorem TableKeeps.natAbsCallsRefineAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {ghost : MpzGhost} {entry : BlockAllocation}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : TableKeeps ghost entry good) (decrement : KeepsDecrement good)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets program ids boxIds compareIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime) [route : ghost.Route entry]
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (intContracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.natAbs) :
    CallsRefineAt (WithCounts 0 good) program runtime projectionIds P
      (NatAbs.functions (NatAbsClight.function Contract.NatComparison.objectPointer ids))
      Source.Model.prim :=
  NatAbs.callsRefineAt
    (fun step typed => NatAbs.clightCallRunAt
      (NatAbs.returns_of_withCounts targets.slice isScalar refCounts targets.bigTarget
        targets.boxTarget targets.compareSlice targets.lessTarget targets.incTarget
        targets.negTarget rfl targets.toNatTarget layer contracts route.framed
        (targets.negSlice.returnsEval isScalar layer intContracts route.framed)
        (fun _ _ _ held => laws.tie held) laws.increment decrement
        (fun _ _ _ relation tied _ grown =>
          NatAbs.admits_of_mpzTiedRoute Contract.NatAbs.family relation tied grown)
        (fun _ _ _ relation tied _ grown =>
          NatAbs.admits_of_mpzTiedRoute Contract.IntArith.family relation tied grown))
      (fun _ _ _ _ _ _ _ _ relation held extension preserved =>
        laws.withCounts_keeps relation held extension preserved)
      (by
        intro _ _ _ _ _ allocates _ _ _ _ _ relation held extension _ preserved reading count
          writable
        subst allocates
        exact laws.withCounts_grows relation held extension preserved reading count writable)
      step typed)
    undeclared

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header
open CertiLean.Tactic.Certify.ArrayCall (arrayEntries)

/-- **What a claim of the counted route asks of the function map `functions` of a module `P`** over
the base runtimes `base`: with calls of the tables of standard externs no operation of a table has a
function (`outside`), and the calls of the modeled externs refine over the map under the counts and
the tie of the route, at every code map of the closures and at the headed ghost of
`MpzGhost.withMalloc` at every entry world and entry heap (`refines`). -/
structure RouteFunctions (need : RouteConfig) (externs : Bool) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (functions : Name → Option Clight.Function) : Prop where
  outside :
    externs = true → ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, functions name = none
  refines :
    ∀ (codes : Name → Value) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CallsRefineAt
        (WithCounts 0 (RouteTie need codes (RouteStrings program)
          (MpzGhost.withMalloc entry entryHeap).headed entry))
        program
        (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds P functions Source.Model.prims.call

namespace RouteFunctions

variable {need : RouteConfig} {externs : Bool} {program : CheckedProgram}
  {base : MpzGhost → Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
  {P : List (Decl .impure)} {functions others : Name → Option Clight.Function}

/-- A map with only entries of a map of the route is a map of the route. -/
theorem restrict (map : RouteFunctions need externs program base projectionIds P functions)
    (restricts :
      ∀ ⦃name : Name⦄ ⦃function : Clight.Function⦄, others name = some function →
        functions name = some function) :
    RouteFunctions need externs program base projectionIds P others where
  outside on name listed := by
    cases found : others name with
    | none => rfl
    | some function =>
      exact absurd ((restricts found).symm.trans (map.outside on name listed)) nofun
  refines codes entry entryHeap name arguments state finalState result typed function found :=
    map.refines codes entry entryHeap name arguments state finalState result typed function
      (restricts found)

/-- A map of the route without the names of the tables of closed terms is one. -/
theorem withoutTables (map : RouteFunctions need externs program base projectionIds P functions)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    RouteFunctions need externs program base projectionIds P
      (Closing.withoutTables functions pointers cells) :=
  map.restrict fun _ _ => Closing.eq_some_of_withoutTables

/-- Two maps of the route together are a map of the route: the function of the first one, or else of
the second. -/
theorem or (map : RouteFunctions need externs program base projectionIds P functions)
    (second : RouteFunctions need externs program base projectionIds P others) :
    RouteFunctions need externs program base projectionIds P
      fun name => (functions name).or (others name) where
  outside on name listed := by rw [map.outside on name listed, second.outside on name listed]; rfl
  refines codes entry entryHeap :=
    (map.refines codes entry entryHeap).or (second.refines codes entry entryHeap)

/-- **The map of `lean_nat_abs` is a map of the route**, in every program with its facts `targets`,
over base runtimes with the adapted `lean_is_scalar`, the reference counts, the contracts of the
`Int` arithmetic and that of the slow path of `lean_int_to_nat` (`contracts`), for a module that
declares no name whose canonical name is `Int.natAbs`. -/
theorem natAbs {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets program ids boxIds compareIds)
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (refCounts : ∀ ghost, RefCountRuntimeLayer.Includes (base ghost))
    (contracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.NatAbs.family.entries (base ghost) ghost)
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.natAbs) :
    RouteFunctions need externs program base projectionIds P
      (NatAbs.functions (NatAbsClight.function Contract.NatComparison.objectPointer ids)) where
  outside _ name listed := by
    have other : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
        Source.canonical name ≠ ``Int.natAbs := by decide +kernel
    simp only [NatAbs.functions, other name listed, ↓reduceIte]
  refines codes entry entryHeap :=
    have step := RouteTie.step (need := need) (code := codes) (strings := RouteStrings program)
      (entry := entry) (projectionIds := projectionIds)
      (MpzGhost.withMalloc_framed entry entryHeap).headed
    (RouteTie.tableKeeps (MpzGhost.withMalloc_framed entry entryHeap)).natAbsCallsRefineAt
      step.decrement targets ((isScalar _).lift _) ((refCounts _).lift _)
      ((ContractLayer.includesOf_union
        (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries) _ _).mono
          fun _ found => List.mem_append_left _ (List.mem_append_left _
            (Contract.mem_layerRegistry_of_mem_registry found)))
      ((contracts _).lift _) ((intContracts _).lift _) undeclared

/-- **The map of the `ofBitVec` conversions is a map of the route**, in every program with the facts of
the selected kinds at the external `lean_dec` of the header (`Contract.OfBitVec.externalDec`), over
base runtimes with the adapted `lean_is_scalar` and the reference counts, for a module that declares
no name whose canonical name is an `ofBitVec` conversion. -/
theorem ofBitVec {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → OfNatClight.Identifiers}
    {mk : Source.ScalarKind → OfNatClight.MkIdentifiers}
    (slices : ∀ kind, selected kind = true →
      Contract.OfBitVec.MkSlice program kind (ids kind) (mk kind) Contract.OfBitVec.externalDec)
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (refCounts : ∀ ghost, RefCountRuntimeLayer.Includes (base ghost))
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind,
      Source.canonical d.name ≠ kind.ofBitVecName) :
    RouteFunctions need externs program base projectionIds P
      (Contract.OfBitVec.ofBitVecFunctions selected ids mk) where
  outside _ name listed := by
    have other : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
        (Contract.OfBitVec.ofBitVecSource? name).isNone = true := by decide +kernel
    simp only [Contract.OfBitVec.ofBitVecFunctions, Option.isNone_iff_eq_none.1 (other name listed),
      Option.filter_none, Option.map_none]
  refines codes entry entryHeap :=
    Contract.OfBitVec.callsRefineAt_external slices ((refCounts _).lift _) ((isScalar _).lift _)
      ((ContractLayer.includesOf_union
        (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries) _ _).mono
          fun _ found => List.mem_append_left _ (List.mem_append_left _
            (Contract.mem_layerRegistry_of_mem_registry found)))
      (fun _ _ _ _ _ _ relation held extension preserved =>
        (RouteTie.tableKeeps (MpzGhost.withMalloc_framed entry entryHeap)).withCounts_keeps
          relation held extension preserved)
      undeclared

end RouteFunctions

namespace Closing

namespace Input

variable {input : Input}

/-- The function map with the Nat and the `Int` arithmetic is the one without closed terms, without
the names of the tables. -/
theorem contractModuleTableFunctionsNatInt_eq (members : List Input)
    (links : List (Name × Clight.Function)) (selection : ContractSelection) (intSelected : Bool)
    (intIds : NatToIntClight.Identifiers) (natSelected : List NatArithClight.Kind)
    (arithSelected : List IntArithClight.Kind) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    input.contractModuleTableFunctionsNatInt members links selection intSelected intIds natSelected
        arithSelected pointers cells =
      withoutTables (input.contractModuleTableFunctionsNatInt members links selection intSelected
        intIds natSelected arithSelected [] []) pointers cells := by
  rw [contractModuleTableFunctionsNatInt_nil]
  rfl

/-- The function map with the Nat and the `Int` arithmetic maps no name of the tables. -/
theorem contractModuleTableFunctionsNatInt_unmapped (members : List Input)
    (links : List (Name × Clight.Function)) (selection : ContractSelection) (intSelected : Bool)
    (intIds : NatToIntClight.Identifiers) (natSelected : List NatArithClight.Kind)
    (arithSelected : List IntArithClight.Kind) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    tablesUnmapped (input.contractModuleTableFunctionsNatInt members links selection intSelected
      intIds natSelected arithSelected pointers cells) pointers cells = true := by
  rw [contractModuleTableFunctionsNatInt_eq]
  exact withoutTables_unmapped _ _ _

/-- **The function map of a module with the comparisons of the registry, the conversions and the Nat
and the `Int` arithmetic is a map of the route**, for all tables of closed terms: every selection of
contracts, of `Int.ofNat` and of kinds has its slices in the program, over base runtimes with the
adapted `lean_is_scalar` and the contracts of the `Int` arithmetic, and with calls of the tables of
standard externs neither the input nor a member declares one (`tables`). It is
`CalleeEntryReady.natIntArithPrimitivesRefineAtTable` at the tie of the route. -/
theorem CalleeEntryReady.routeFunctions (ready : input.CalleeEntryReady) {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {need : RouteConfig} {gives : Source.Model.ForeignAnswers} {externs : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsUnit gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    RouteFunctions need externs input.program base projectionIds (members.map Input.declaration)
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected pointers cells) := by
  rw [contractModuleTableFunctionsNatInt_eq]
  refine RouteFunctions.restrict ⟨fun on _ listed => ?_, fun codes entry entryHeap => ?_⟩
    fun _ _ => eq_some_of_withoutTables
  · exact contractModuleTableFunctionsNatInt_tableNames linked (tables on).outside listed
  · have union := ContractLayer.includesOf_union
      (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
      (base (MpzGhost.withMalloc entry entryHeap).headed)
      (MpzGhost.withMalloc entry entryHeap).headed
    exact ready.natIntArithPrimitivesRefineAtTable links linked ((isScalar _).lift _) sliced
      intSliced natSliced arithSliced notExtern
      (union.mono fun _ found => List.mem_append_left _ (List.mem_append_left _ found))
      (union.mono fun _ found => List.mem_append_right _ found) ((intContracts _).lift _)
      (RouteTie.tableKeeps (MpzGhost.withMalloc_framed entry entryHeap))

/-- **The function map of a module with `lean_nat_abs` is a map of the route**:
`CalleeEntryReady.routeFunctions` joined with `RouteFunctions.natAbs` at the program facts `targets`
of `lean_nat_abs`, over base runtimes that also have the reference counts (`refCounts`). They have
the contracts of the tables of standard externs (`tables`), and with them the one of the slow path
of `lean_int_to_nat` (`routeTableEntries`). -/
theorem CalleeEntryReady.routeFunctions_natAbs (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {need : RouteConfig} {gives : Source.Model.ForeignAnswers} {excluded : List Name}
    (tables : ExternsUnit gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (refCounts : ∀ ghost, RefCountRuntimeLayer.Includes (base ghost))
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds) :
    RouteFunctions need true input.program base projectionIds (members.map Input.declaration)
      (input.natAbsIntFunctions members links selection intSelected intIds natSelected arithSelected
        ids) :=
  (ready.routeFunctions links linked isScalar intContracts sliced intSliced natSliced arithSliced
    (fun _ => tables) notExtern [] []).or
      (.natAbs targets isScalar refCounts
        (fun ghost => (tables.contracts ghost).mono fun _ found =>
          natAbs_mem_routeTableEntries found)
        intContracts (canonical_ne_of_members notExtern (f := ``Int.natAbs) (by decide +kernel)))

end Input

end Closing

/-- **A function map of a module joined with its `ofBitVec` conversions is a map of the route**, for
every selection of kinds with their facts in the program (`slices`), over base runtimes with the
adapted `lean_is_scalar` and the reference counts, for members that declare no extern. -/
theorem RouteFunctions.withConversions {need : RouteConfig} {externs : Bool}
    {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs program base projectionIds
      (members.map Closing.Input.declaration) functions)
    {selected : Source.ScalarKind → Bool}
    (slices : ∀ kind, selected kind = true → Contract.OfBitVec.MkSlice program kind
      (Contract.OfBitVec.lp64Identifiers kind) (Contract.OfBitVec.lp64MkIdentifiers kind)
      Contract.OfBitVec.externalDec)
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (refCounts : ∀ ghost, RefCountRuntimeLayer.Includes (base ghost))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    RouteFunctions need externs program base projectionIds (members.map Closing.Input.declaration)
      (Closing.withConversions functions selected pointers cells) :=
  (map.or (.ofBitVec slices isScalar refCounts fun declaration member _ =>
    Closing.Input.canonical_ne_of_members notExtern
      (Source.Model.ofBitVecNames_facts _ (Source.ScalarKind.ofBitVecName_mem rfl)).1
      declaration member)).withoutTables pointers cells

end CertiLean.EndToEnd
