/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CstrToNat
public import CertiLean.Tactic.Certify.Route.IntArith

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contracts that the function map of a module uses

The function map of a module has the functions of `lean.h` with a Clight body that its bodies call: the comparisons
and conversions of a selection (`ContractSelection`), `Int.ofNat`, and kinds of the `Nat` and the `Int` arithmetic.
Such a function handles small numbers itself and calls a function of the runtime for big ones, which has a contract. A
claim asks the runtime for the contracts of each family that has a function in the map:

* `ContractSelection.any`: whether a selection has a comparison or a conversion.
* `selectedContracts`: the contracts of the families that the map selects. A module without such functions has none
  (`selectedContracts_nil`), so its claim says nothing about big numbers. Every list with the families that the map
  uses has them (`selectedContracts_among`).
* `askedContracts`: all contracts that a claim can ask for, those of the maps (`mapContracts`) and those that only the
  initializers of constants use (`initializerContracts`).
* `CalleeEntryReady.selectedPrimitivesRefineAt`: **over every runtime with these contracts the calls of the modeled
  externs refine over the map**, under the counts and every tie with the laws of the tables.
  `CalleeEntryReady.natIntArithPrimitivesRefineAtTable` is the same for a runtime with the contracts of all families.

All results hold for every program, module, selection, ghost of the route and tie with the laws.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer

/-- A runtime that meets each contract of a list alone meets the list. -/
theorem IncludesOf.of_each {entries : List Contract.Entry} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (each : ∀ entry ∈ entries, IncludesOf [entry] runtime ghost) : IncludesOf entries runtime ghost :=
  ⟨fun member => (each _ member).call (.head _)⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header

/-- Whether the selection has a comparison or a conversion. -/
def ContractSelection.any (selection : ContractSelection) : Bool :=
  Contract.NatComparison.all.any selection.selected ||
    Contract.OfNat.kinds.any fun kind =>
      selection.ofNatSelected false kind || selection.ofNatSelected true kind ||
        selection.ofIntSelected kind || selection.ofBitVecSelected kind

/-- **The contracts for the functions of `lean.h` in the map of a module**, by family: the registry when the map has a
comparison, a conversion or a function of the arithmetic, those of the layer for `Int.ofNat`, and all of the `Nat` or of
the `Int` arithmetic when the map has a function of it. -/
def selectedContracts (selection : ContractSelection) (intSelected : Bool)
    (natSelected : List NatArithClight.Kind) (arithSelected : List IntArithClight.Kind) :
    List Contract.Entry :=
  (if (selection.any || !natSelected.isEmpty || !arithSelected.isEmpty) = true then Contract.registry else []) ++
    ((if intSelected = true then Contract.layerRegistry else []) ++
      ((if natSelected.isEmpty = true then [] else Contract.NatArith.family.entries) ++
        (if arithSelected.isEmpty = true then [] else Contract.IntArith.family.entries)))

/-- Whether the map of a module has none of these functions. -/
def ContractSelection.usesNone (selection : ContractSelection) (intSelected : Bool)
    (natSelected : List NatArithClight.Kind) (arithSelected : List IntArithClight.Kind) : Bool :=
  !(selection.any || (intSelected || (!natSelected.isEmpty || !arithSelected.isEmpty)))

/-- **A map without functions of `lean.h` that call the runtime for big numbers uses no contract.** -/
theorem selectedContracts_nil {selection : ContractSelection} {intSelected : Bool}
    {natSelected : List NatArithClight.Kind} {arithSelected : List IntArithClight.Kind}
    (none : selection.usesNone intSelected natSelected arithSelected = true) :
    selectedContracts selection intSelected natSelected arithSelected = [] := by
  simp only [ContractSelection.usesNone, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false',
    List.isEmpty_iff] at none
  obtain ⟨none, rfl, rfl, rfl⟩ := none
  simp [selectedContracts, none]

/-- Every runtime has the contracts of such a map. -/
theorem selectedContracts_unused {selection : ContractSelection} {intSelected : Bool}
    {natSelected : List NatArithClight.Kind} {arithSelected : List IntArithClight.Kind}
    (none : selection.usesNone intSelected natSelected arithSelected = true) (runtime : Runtime.Interface)
    (ghost : MpzGhost) :
    ContractLayer.IncludesOf (selectedContracts selection intSelected natSelected arithSelected) runtime ghost := by
  rw [selectedContracts_nil none]
  exact ⟨nofun⟩

/-- The contracts of a map are among `asked` when each family with a function in the map is. So a claim lists these
families, and its statement does not name the selection. -/
theorem selectedContracts_among {selection : ContractSelection} {intSelected : Bool}
    {natSelected : List NatArithClight.Kind} {arithSelected : List IntArithClight.Kind} {asked : List Contract.Entry}
    (registry : (selection.any || !natSelected.isEmpty || !arithSelected.isEmpty) = true →
      ∀ ⦃entry⦄, entry ∈ Contract.registry → entry ∈ asked)
    (layer : intSelected = true → ∀ ⦃entry⦄, entry ∈ Contract.layerRegistry → entry ∈ asked)
    (nats : (!natSelected.isEmpty) = true → ∀ ⦃entry⦄, entry ∈ Contract.NatArith.family.entries → entry ∈ asked)
    (ints : (!arithSelected.isEmpty) = true → ∀ ⦃entry⦄, entry ∈ Contract.IntArith.family.entries → entry ∈ asked)
    ⦃entry : Contract.Entry⦄
    (member : entry ∈ selectedContracts selection intSelected natSelected arithSelected) : entry ∈ asked := by
  simp only [selectedContracts, List.mem_append] at member
  rcases member with found | found | found | found <;> split at found <;> rename_i chosen
  · exact registry chosen found
  · exact absurd found List.not_mem_nil
  · exact layer chosen found
  · exact absurd found List.not_mem_nil
  · exact absurd found List.not_mem_nil
  · exact nats (by simpa using chosen) found
  · exact absurd found List.not_mem_nil
  · exact ints (by simpa using chosen) found

/-- **All contracts that a function map can use**: those of the layer and of the two families of the arithmetic. -/
def mapContracts : List Contract.Entry :=
  Contract.layerRegistry ++ (Contract.NatArith.family.entries ++ Contract.IntArith.family.entries)

/-- The contracts of every map are among them. -/
theorem selectedContracts_subset {selection : ContractSelection} {intSelected : Bool}
    {natSelected : List NatArithClight.Kind} {arithSelected : List IntArithClight.Kind} ⦃entry : Contract.Entry⦄
    (member : entry ∈ selectedContracts selection intSelected natSelected arithSelected) : entry ∈ mapContracts := by
  simp only [mapContracts, List.mem_append]
  simp only [selectedContracts, List.mem_append] at member
  rcases member with found | found | found | found <;> split at found
  · exact .inl (Contract.mem_layerRegistry_of_mem_registry found)
  · exact absurd found List.not_mem_nil
  · exact .inl found
  · exact absurd found List.not_mem_nil
  · exact absurd found List.not_mem_nil
  · exact .inr (.inl found)
  · exact absurd found List.not_mem_nil
  · exact .inr (.inr found)

/-- The contracts of the registry, which the conversions use, are among them. -/
theorem registry_subset_mapContracts ⦃entry : Contract.Entry⦄ (member : entry ∈ Contract.registry) :
    entry ∈ mapContracts :=
  List.mem_append_left _ (Contract.mem_layerRegistry_of_mem_registry member)

/-- **The contracts that only the initializers of constants use**: of `lean_cstr_to_nat`, which reads the digits of a
first constant from `2 ^ 64` on, and of the conversions of big numbers. -/
def initializerContracts : List Contract.Entry :=
  Contract.cstrToNatEntry :: Contract.BigWord.entries

/-- **All contracts that a claim can ask for** besides those of the tables of standard externs: those of the function
maps and those of the initializers. -/
def askedContracts : List Contract.Entry :=
  mapContracts ++ initializerContracts

/-- Contracts of the function maps are among them. -/
theorem askedContracts_of_map {asked : List Contract.Entry} (known : ∀ ⦃entry⦄, entry ∈ asked → entry ∈ mapContracts)
    ⦃entry : Contract.Entry⦄ (member : entry ∈ asked) : entry ∈ askedContracts :=
  List.mem_append_left _ (known member)

/-- The contracts of the initializers are among them. -/
theorem initializerContracts_subset ⦃entry : Contract.Entry⦄ (member : entry ∈ initializerContracts) :
    entry ∈ askedContracts :=
  List.mem_append_right _ member

/-- Shows that the contracts which a claim asks for are among `mapContracts` or among `askedContracts`. The list can be
empty, have the contracts of a function map, of the registry or of `lean_cstr_to_nat`, be one of the two lists or one of
those that they consist of, or be such lists in a row. -/
syntax "known_contracts" : tactic

macro_rules
  | `(tactic| known_contracts) => `(tactic| first
    | with_reducible exact fun _ found => found
    | with_reducible exact fun _ found => absurd found List.not_mem_nil
    | with_reducible exact fun _ found => CertiLean.EndToEnd.Closing.selectedContracts_subset found
    | with_reducible exact fun _ found => CertiLean.EndToEnd.Closing.registry_subset_mapContracts found
    | with_reducible exact fun _ found => CertiLean.EndToEnd.Closing.initializerContracts_subset found
    | (intro _ found
       try rw [List.mem_singleton] at found
       simp only [CertiLean.EndToEnd.Closing.askedContracts, CertiLean.EndToEnd.Closing.mapContracts,
         CertiLean.EndToEnd.Closing.initializerContracts, List.mem_append, List.mem_cons, found, true_or, or_true]
       done)
    | with_reducible exact CertiLean.EndToEnd.Closing.askedContracts_of_map (by known_contracts)
    | exact List.append_subset.mpr ⟨by known_contracts, by known_contracts⟩)

/-- `known_contracts` for the claims of each function of a predicate on functions. -/
macro "member_contracts" : tactic => `(tactic| first
  | (intro _ member; cases member <;> known_contracts)
  | (intro _ _; known_contracts))

/-- A runtime with the contracts of the layer, of the arrays and of the `Nat` arithmetic, and with those of the `Int`
arithmetic, has them all. -/
theorem mapContracts_of_layers {arrays : List Contract.Entry} {runtime : Runtime.Interface}
    {ghost : MpzGhost}
    (layers : ContractLayer.IncludesOf
      (Contract.layerRegistry ++ arrays ++ Contract.NatArith.family.entries) runtime ghost)
    (ints : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost) :
    ContractLayer.IncludesOf mapContracts runtime ghost :=
  .of_each fun entry member => by
    have single {entries : List Contract.Entry} (found : entry ∈ entries) :
        ∀ ⦃listed⦄, listed ∈ [entry] → listed ∈ entries := fun _ listed => List.mem_singleton.mp listed ▸ found
    rcases List.mem_append.mp member with found | found
    · exact layers.mono (single (List.mem_append_left _ (List.mem_append_left _ found)))
    · rcases List.mem_append.mp found with found | found
      · exact layers.mono (single (List.mem_append_right _ found))
      · exact ints.mono (single found)

section Selected

variable {selection : ContractSelection} {intSelected : Bool} {natSelected : List NatArithClight.Kind}
  {arithSelected : List IntArithClight.Kind} {runtime : Runtime.Interface} {ghost : MpzGhost}

/-- The contracts of the registry, for a map with a comparison, a conversion or a kind of the arithmetic. -/
theorem selectedContracts_registry
    (contracts :
      ContractLayer.IncludesOf (selectedContracts selection intSelected natSelected arithSelected) runtime ghost)
    (some : (selection.any || !natSelected.isEmpty || !arithSelected.isEmpty) = true) :
    ContractLayer.Includes runtime ghost :=
  contracts.mono fun _ found => List.mem_append_left _ (by rw [ite_eq_left some]; exact found)

/-- The contracts of the layer, for a map with `Int.ofNat`. -/
theorem selectedContracts_layer
    (contracts : ContractLayer.IncludesOf (selectedContracts selection true natSelected arithSelected) runtime ghost) :
    ContractLayer.IncludesOf Contract.layerRegistry runtime ghost :=
  contracts.mono fun _ found =>
    List.mem_append_right _ (List.mem_append_left _ (by rw [ite_eq_left rfl]; exact found))

/-- The contracts of the `Nat` arithmetic, for a map with one of its kinds. -/
theorem selectedContracts_nat
    (contracts :
      ContractLayer.IncludesOf (selectedContracts selection intSelected natSelected arithSelected) runtime ghost)
    (some : natSelected.isEmpty = false) :
    ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost :=
  contracts.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (by rw [ite_eq_right (by simp [some])]; exact found)))

/-- The contracts of the `Int` arithmetic, for a map with one of its kinds. -/
theorem selectedContracts_int
    (contracts :
      ContractLayer.IncludesOf (selectedContracts selection intSelected natSelected arithSelected) runtime ghost)
    (some : arithSelected.isEmpty = false) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost :=
  contracts.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (by rw [ite_eq_right (by simp [some])]; exact found)))

end Selected

/-- Without a comparison and a conversion the function map of the contract route has the functions of the module and
the linked ones. -/
theorem ContractSelection.contractFunctionsTied_of_none {input : Input} {links : List (Name × Clight.Function)}
    {selection : ContractSelection} (none : selection.any = false) {intIds : NatToIntClight.Identifiers} {name : Name} :
    input.contractFunctionsTied links selection false intIds name = (input.functions name).or (links.lookup name) := by
  simp only [ContractSelection.any, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at none
  have comparisons : selection.selected = fun _ => false :=
    funext fun c => none.1 c (by cases c <;> simp [Contract.NatComparison.all])
  have conversions (kind : Source.ScalarKind) := none.2 kind (by cases kind <;> simp [Contract.OfNat.kinds])
  have unsigned : selection.ofNatSelected false = fun _ => false := funext fun kind => (conversions kind).1.1.1
  have signed : selection.ofNatSelected true = fun _ => false := funext fun kind => (conversions kind).1.1.2
  have ints : selection.ofIntSelected = fun _ => false := funext fun kind => (conversions kind).1.2
  have bits : selection.ofBitVecSelected = fun _ => false := funext fun kind => (conversions kind).2
  have never {α : Type} (found : Option α) : found.filter (fun _ => false) = .none := by cases found <;> rfl
  simp only [Input.contractFunctionsTied, Input.contractFunctions, Contract.NatComparison.functions,
    Contract.OfNat.functions, Contract.OfNat.ofIntFunctions, Contract.OfBitVec.ofBitVecFunctions, comparisons,
    unsigned, signed, ints, bits, never, Option.map_none, Option.or_none, Bool.cond_false]

namespace Input

/-- **The calls of a module without comparisons and conversions refine over every runtime**: besides its members the
map has only linked functions (`Header.ExternLink`), whose bodies call no function of the runtime. -/
theorem CalleeEntryReady.linkedPrimitivesRefineAt {input : Input} {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (own : input.CalleeEntryReady) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {selection : ContractSelection} (none : selection.any = false)
    {intIds : NatToIntClight.Identifiers} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory →
            allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
              good laterAllocation state laterMemory) :
    CallsRefineAt good input.program runtime projectionIds (members.map Input.declaration)
      (input.contractModuleFunctions members links selection false intIds) Source.Model.prims.call := by
  obtain ⟨header⟩ := input.headerCertificates.2
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun d found => by
    obtain ⟨other, member, rfl⟩ := List.mem_map.mp found
    exact notExtern other member
  intro name arguments state finalState result call function mapped
  have primitive := Source.Model.Prim.mem_primNames call.2
  have unmapped : input.functions name = .none :=
    ite_eq_right fun same : name = input.declaration.name => own.notExtern (same ▸ primitive)
  simp only [contractModuleFunctions, moduleFunctions_eq_none_of_mem_primNames notExtern primitive,
    ContractSelection.contractFunctionsTied_of_none none, unmapped, Option.none_or] at mapped
  exact Header.callsRefineAt_externLinks input.programCertificate input.program rfl header runtime projectionIds
    linked undeclared (fun _ _ _ _ _ _ relation holds extension preserved =>
      keeps relation holds extension preserved) name arguments state finalState result call function mapped

/-- **The primitive calls of a module refine over every runtime with the contracts of its own function map**
(`selectedContracts`), under the counts and every tie with the laws of the tables, at every ghost of the route: the
calls of the modeled externs over `input.contractModuleTableFunctionsNatInt … [] []`, for every selection of
comparisons, conversions, `Int.ofNat` and kinds of the arithmetic whose slices are in `input.program`. -/
theorem CalleeEntryReady.selectedPrimitivesRefineAt {input : Input} (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (contracts :
      ContractLayer.IncludesOf (selectedContracts selection intSelected natSelected arithSelected) runtime ghost)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : TableKeeps ghost entry good) :
    CallsRefineAt (WithCounts 0 good) input.program runtime projectionIds
      (members.map Input.declaration)
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected [] [])
      Source.Model.prims.call := by
  rw [contractModuleTableFunctionsNatInt_nil]
  -- The members, the linked functions, the comparisons and the conversions.
  have module : CallsRefineAt (WithCounts 0 good) input.program runtime projectionIds
      (members.map Input.declaration) (input.contractModuleFunctions members links selection false intIds)
      Source.Model.prims.call := by
    cases some : selection.any with
    | false =>
      exact linkedPrimitivesRefineAt notExtern ready links linked some
        fun _ _ _ _ _ _ relation held extension preserved =>
          laws.withCounts_keeps relation held extension preserved
    | true =>
      exact ready.countedModulePrimitivesRefineAt_of notExtern links linked isScalar
        (selectedContracts_registry contracts (by rw [some]; rfl)) sliced
        (fun _ _ _ _ _ relation held preserved =>
          (MpzTied.of_preservesExistingBlocks route.framed relation (laws.tie held)
            (BlockAllocation.Extends.refl _) preserved).2)
        fun _ _ _ _ _ _ held relation extension preserved =>
          KeepsJumpUp.keepsPreserveTarget laws.jump relation extension preserved held
  -- `Int.ofNat`.
  have ofNat : CallsRefineAt (WithCounts 0 good) input.program runtime projectionIds
      (members.map Input.declaration) (input.contractModuleFunctions members links selection intSelected intIds)
      Source.Model.prims.call := by
    cases intSelected with
    | false => exact module
    | true =>
      have maps : input.contractModuleFunctions members links selection true intIds = fun name =>
          (input.contractModuleFunctions members links selection false intIds name).or
            (Contract.IntOfNat.functions intIds name) := funext fun name => by
        simp only [contractModuleFunctions, contractFunctionsTied, Bool.cond_true, Bool.cond_false,
          Option.or_none, Option.or_assoc]
      rw [maps]
      exact module.or (laws.intOfNatCallsRefineAt (intSliced rfl) isScalar
        (selectedContracts_layer contracts) (canonical_ne_of_members notExtern (by decide +kernel)))
  -- The `Nat` arithmetic.
  have nat : CallsRefineAt (WithCounts 0 good) input.program runtime projectionIds
      (members.map Input.declaration)
      (input.contractModuleFunctionsNat members links selection intSelected intIds natSelected)
      Source.Model.prims.call := by
    refine ofNat.or ?_
    cases some : natSelected.isEmpty with
    | true =>
      obtain rfl := List.isEmpty_iff.mp some
      exact fun _ _ _ _ _ _ _ mapped => nomatch mapped
    | false =>
      have framed := route.framed
      exact CallsRefineWith.imp
        (NatArithRun.callsRefineAt_selected_withCountsAnd (tie := AtGhost ghost good) isScalar
          (selectedContracts_registry contracts (by simp [some])) (selectedContracts_nat contracts some)
          (laws.natArithKeepsNext framed) natSliced
          fun d declarationMem kind _ =>
            canonical_ne_of_members notExtern (f := (NatArithRun.kindOp kind).source)
              (by cases kind <;> decide +kernel) d declarationMem)
        fun _ _ _ _ _ _ _ run => ClightCallRunAt.of_related
          (fun _ _ _ _ held => ⟨held.1, laws.tie held.2, fun _ _ => held.2⟩)
          (fun _ _ _ relation held =>
            ⟨held.1, held.2.2 (fun _ _ => relation.heapAddressBelow) held.2.1.2⟩) run
  -- The `Int` arithmetic.
  refine nat.or ?_
  cases some : arithSelected.isEmpty with
  | true =>
    obtain rfl := List.isEmpty_iff.mp some
    exact fun _ _ _ _ _ _ _ mapped => nomatch mapped
  | false =>
    exact laws.intArithCallsRefineAt isScalar (selectedContracts_registry contracts (by simp [some]))
      (selectedContracts_int contracts some) arithSliced
      fun d declarationMem kind _ =>
        canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
          (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel) d declarationMem

end Input

end CertiLean.EndToEnd.Closing
