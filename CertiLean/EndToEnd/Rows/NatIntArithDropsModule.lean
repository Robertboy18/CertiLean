/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.IntArithTables
public import CertiLean.EndToEnd.Rows.DropsInitial

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract module route with checked drops, the Nat and the `Int` arithmetic

The routes of `CertiLean.Contract.Rows.Nat.ArithDropsModule` (the Nat arithmetic of `lean.h`),
`CertiLean.Contract.Rows.Nat.CallDropsModule` (with the table of the exported `Nat` runtime
functions) and `CertiLean.Contract.Rows.Int.ArithDropsModule` (the `Int` arithmetic) close the
calls of a module with checked drops whose `let`s pass `countedBigLetsModule` at the names
`bigResultNames` of the module, so a body may drop the result of a call of another member. Each
of them carries one arithmetic. This module joins the Nat and the `Int` arithmetic on these
routes, for every program, every module and every two selections of kinds:

* `Closing.Input.CalleeEntryReady.countedNatIntArithPrimitivesRefineAt`: the primitive calls of
  the Nat arithmetic (`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt`) and of the `Int`
  arithmetic (`IntArithRun.callsRefineAt_selected_withCountsRoute`) refine together
  (`CallsRefineAt.or`) at every base runtime with the adapted `lean_is_scalar` and every ghost of
  the route.
* `Closing.Input.CalleeEntryReady.countedDropsNatIntArithModuleCallRefinesOver_linked`: the
  members of a module with checked drops and both arithmetics refine from big arguments at every
  base runtime with the adapted `lean_is_scalar`, from `countedDropsModuleCallRefinesOver`.
* `EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines` and
  `Closing.Input.CalleeEntryReady.countedDropsNatIntArithModuleCallRefines_linked`: the claim of a
  module with checked drops and both arithmetics, its instance at `dispatcher input.program`.
* `EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines` and
  `Closing.Input.CalleeEntryReady.countedDropsNatCallIntArithModuleCallRefines_linked`: the same
  with the calls of the table of the exported `Nat` runtime functions, from
  `countedDropsModuleCallRefinesOverNats`; `BodyProfile.natCallIntArithAt`, the body profile at
  its runtime, and `Closing.Input.contractModuleTableFunctionsNatInt_natCallOp`, its premise
  `natFunctions`.
* `EndToEnd.CountedDropsNatIntArithModuleInitialRuns` and
  `EndToEnd.CountedDropsNatCallIntArithModuleInitialRuns`: the two claims from the initial memory
  and the empty source heap (`CountedDropsModuleInitialRunsAtPrims` at their arguments).

Both claims take the function map `Closing.Input.contractModuleTableFunctionsNatInt` at empty
tables, so a module has the same map and profile (`BodyProfile.natIntArithAt`) with or without
ground statics.

Every result holds for every program and every module.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

namespace Closing.Input

variable {input : Input}

/-- The function map `contractModuleTableFunctionsNatInt` at empty tables is
`input.contractModuleFunctionsNat members links selection intSelected intIds natSelected` and, at
the other names, `IntArithRun.selectedFunctions arithSelected` (by definition). -/
theorem contractModuleTableFunctionsNatInt_nil {members : List Input}
    {links : List (Name × Clight.Function)} {selection : ContractSelection} {intSelected : Bool}
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    {arithSelected : List IntArithClight.Kind} :
    input.contractModuleTableFunctionsNatInt members links selection intSelected intIds natSelected
        arithSelected [] [] =
      fun name =>
        (input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
          name).or (IntArithRun.selectedFunctions arithSelected name) :=
  rfl

/-- The function map `contractModuleTableFunctionsNatInt` at empty tables maps no operation of the
table of the exported `Nat` runtime functions when neither the declaration (`notOwn`), nor a member
(`notMember`), nor a link (`unlinked`) has the name of one, for every two selections of kinds: the
premise `natFunctions` of `CalleeEntryReady.countedDropsNatCallIntArithModuleCallRefines_linked`
(`contractModuleFunctionsNat_natCallOp`; no kind of the `Int` arithmetic is an operation of the
table, by kernel reduction over the operations and the kinds). -/
theorem contractModuleTableFunctionsNatInt_natCallOp {members : List Input}
    {links : List (Name × Clight.Function)} {selection : ContractSelection} {intSelected : Bool}
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    {arithSelected : List IntArithClight.Kind}
    (notOwn : input.declaration.name ∉ Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name)
    (notMember : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name)
    (unlinked : (Source.Model.NatCallOp.all.all fun op => (links.lookup op.name).isNone) = true)
    (op : Source.Model.NatCallOp) :
    input.contractModuleTableFunctionsNatInt members links selection intSelected intIds natSelected
      arithSelected [] [] op.name = none := by
  have arith : ∀ selected : List IntArithClight.Kind,
      IntArithRun.selectedFunctions selected op.name = none := by
    intro selected
    induction selected with
    | nil => rfl
    | cons kind rest ih =>
      change (IntArithRun.functions (IntArithRun.intOp kind) (IntArithRun.lp64Function kind)
        op.name).or (IntArithRun.selectedFunctions rest op.name) = none
      have other : Source.canonical op.name ≠ (IntArithRun.intOp kind).name := by
        cases op <;> rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel
      rw [ih]
      simp only [IntArithRun.functions, other, ↓reduceIte, Option.or_none]
  rw [contractModuleTableFunctionsNatInt_nil]
  simp only [contractModuleFunctionsNat_natCallOp notOwn notMember unlinked op, arith,
    Option.or_none]

/--
**The primitive calls of a module with count steps, the Nat and the `Int` arithmetic refine at
every ghost of the route.** For every base runtime `base` with the adapted `lean_is_scalar`
(`isScalar`), every selection of contracts, every list `natSelected` of kinds of the Nat
arithmetic and every list `arithSelected` of kinds of the `Int` arithmetic whose slices are in
`input.program` (`sliced`, `natSliced`, `arithSliced`), every selection `intSelected` of
`Int.ofNat` whose slice is in `input.program` when selected (`intSliced`), every module `members`
that declares no modeled extern (`notExtern`) and every ghost of the route `ghost` at the entry
world `entry`, the calls of the modeled externs refine under `WithCounts 0 (MpzTied ghost entry)`
at `ContractLayer.extend (NatArithRun.extend (IntArithRun.extend base ghost) ghost) ghost` over
the map `input.contractModuleTableFunctionsNatInt … [] []`
(`contractModuleTableFunctionsNatInt_nil`: `input.contractModuleFunctionsNat members links selection
intSelected intIds natSelected` and, at the other names,
`IntArithRun.selectedFunctions arithSelected`):
`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` joined with
`IntArithRun.callsRefineAt_selected_withCountsRoute` (`CallsRefineAt.or`); no declaration of the
module is an operation of a kind of the `Int` arithmetic (`canonical_ne_of_members`).
-/
theorem CalleeEntryReady.countedNatIntArithPrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry] :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
      (ContractLayer.extend (NatArithRun.extend (IntArithRun.extend base ghost) ghost) ghost)
      projectionIds (members.map Input.declaration)
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected [] [])
      Source.Model.prims.call := by
  rw [contractModuleTableFunctionsNatInt_nil]
  have lifted : IsScalarRuntimeLayer.Includes (IntArithRun.extend base ghost) := isScalar.lift _
  have family : ContractLayer.IncludesOf Contract.IntArith.family.entries
      (ContractLayer.extend (NatArithRun.extend (IntArithRun.extend base ghost) ghost) ghost)
      ghost :=
    ((ContractLayer.includesOf_union _ _ _).lift _).lift _
  exact (ready.countedNatArithIntPrimitivesRefineAt links linked lifted sliced intSliced natSliced
      notExtern (projectionIds := projectionIds) (route := route)).or
    (IntArithRun.callsRefineAt_selected_withCountsRoute (route := route) ((lifted.lift _).lift _)
      (ContractLayer.includes_extend _ _) family arithSliced fun d declarationMem kind _ =>
        canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
          (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
          d declarationMem)

/-- `CountedDropsContractModuleCallRefinesOver` at the Nat and the `Int` arithmetic over the
runtime of the closed theorems `dispatcher program` (the base runtime
`NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost`), the identifiers
`dispatcherIds` and the ghost `MpzGhost.withMalloc`: the claim of a module with checked drops and
both arithmetics. -/
def CountedDropsNatIntArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsContractModuleCallRefinesOver
    (fun ghost => NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds P function declaration code

/--
**The members of a module with checked drops, the Nat and the `Int` arithmetic refine from big
arguments, at every base runtime.** For every base runtime `base` with the adapted `lean_is_scalar`
(`isScalar`), every selection of contracts, every list `natSelected` of kinds of the Nat
arithmetic and every list `arithSelected` of kinds of the `Int` arithmetic whose slices are in
`input.program` (`sliced`, `natSliced`, `arithSliced`), every selection `intSelected` of
`Int.ofNat` whose slice is in `input.program` when selected (`intSliced`) and every module
`members` that declares no modeled extern (`notExtern`): if every declaration of the module is
certified with the counts and checked drops at the runtime
`fun ghost => NatArithRun.extend (IntArithRun.extend base ghost) ghost` over the map
`input.contractModuleTableFunctionsNatInt … [] []` (`callees`, `ContractModuleCalleesReady` at
`tails = false`), every body passes `ContractLine.checkCountedWith true excluded checked`
(`lines`) and the `let`s pass `countedBigLetsModule` at the names `bigResultNames` of the module
(`bigLets`, so a body may drop the result of a call of another member; `bigResultMembers_sound`,
`bigResultNames_members`), then the function that the map gives the name of a declaration of the
module refines its body from big arguments (`CountedDropsContractModuleCallRefinesOver`). It is
`countedDropsModuleCallRefinesOver` at the frame law `MpzGhost.withMalloc_framed`, whose primitive
calls are `CalleeEntryReady.countedNatIntArithPrimitivesRefineAt` at the headed ghost on every
precondition (`CallsRefineAt.on`). It holds for every program, every base runtime with the adapted
`lean_is_scalar` and every module.
-/
theorem CalleeEntryReady.countedDropsNatIntArithModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (callees :
      input.ContractModuleCalleesReady members
        (fun ghost =>
          NatArithRun.extend (IntArithRun.extend base ghost) ghost)
        (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
          natSelected arithSelected [] [])
        false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected [] [] declaration.name = some function) :
    CountedDropsContractModuleCallRefinesOver
      (fun ghost => NatArithRun.extend (IntArithRun.extend base ghost) ghost) MpzGhost.withMalloc
      input.program dispatcherIds (members.map Input.declaration) function declaration code :=
  countedDropsModuleCallRefinesOver
    (base := fun ghost => NatArithRun.extend (IntArithRun.extend base ghost) ghost)
    MpzGhost.withMalloc_framed
    (fun _ _ => (ready.countedNatIntArithPrimitivesRefineAt links linked isScalar sliced intSliced
      natSliced arithSliced notExtern).on)
    callees lines (bigResultMembers_sound (bigResultNames_members _)) bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    member value mapped

/-- **`CountedDropsNatIntArithModuleCallRefines` (compiler IR → C refinement under the contract scope).**
`CalleeEntryReady.countedDropsNatIntArithModuleCallRefinesOver_linked` at the base runtime
`dispatcher input.program` (`dataRuntimeIncludes_dispatcher`): the members of a module with
checked drops, the Nat and the `Int` arithmetic refine from big arguments at its premises. It holds
for every program and every module. -/
theorem CalleeEntryReady.countedDropsNatIntArithModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (callees :
      input.ContractModuleCalleesReady members
        (fun ghost =>
          NatArithRun.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
        (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
          natSelected arithSelected [] [])
        false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected [] [] declaration.name = some function) :
    CountedDropsNatIntArithModuleCallRefines input.program (members.map Input.declaration)
      function declaration code :=
  ready.countedDropsNatIntArithModuleCallRefinesOver_linked links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced arithSliced
    callees notExtern lines bigLets member value mapped

/-- `CountedDropsModuleCallRefinesAtPrims` at the source model with the calls of the table of the
exported `Nat` runtime functions over the runtime
`NatExternal.extend (IntArithRun.extend (dispatcher program) ghost) ghost` (the Nat and the `Int`
arithmetic and the contracts of the table), the identifiers `dispatcherIds` and the ghost
`MpzGhost.withMalloc`: the claim of a module with checked drops, both arithmetics and calls of the
table. -/
def CountedDropsNatCallIntArithModuleCallRefines (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls
    (fun ghost => NatExternal.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds P function declaration code

/--
**`CountedDropsNatCallIntArithModuleCallRefines` (compiler IR → C refinement under the contract scope): the
members of a module with checked drops, the Nat and the `Int` arithmetic and calls of the table of
the exported `Nat` runtime functions refine from big arguments.** At the premises of
`CalleeEntryReady.countedDropsNatIntArithModuleCallRefines_linked`, with the callees certified
over the runtime `fun ghost => NatExternal.extend (IntArithRun.extend (dispatcher input.program)
ghost) ghost`, for a program whose definitions have distinct names (`nodup`) and define the
externals of the table (`externals`), and a function map that has no name of the table
(`natFunctions`): the function that the map gives the name of a declaration of the module refines
its body over the closed calls of the module at the source primitives with the calls of the table.
It is `countedDropsModuleCallRefinesOverNats` at the frame law `MpzGhost.withMalloc_framed`: the
primitive calls are `CalleeEntryReady.countedNatIntArithPrimitivesRefineAt` over the larger
runtime (`NatExternal.callsRefineAt_extend`), and the calls of the table refine by
`NatExternal.natCallsRefineAt` at the counts beside the tie (`CallInvariant.withCounts`) and
the contracts of the table (`NatExternal.includesOf_extend`). It holds for every program and every
module.
-/
theorem CalleeEntryReady.countedDropsNatCallIntArithModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (callees :
      input.ContractModuleCalleesReady members
        (fun ghost =>
          NatExternal.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
        (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
          natSelected arithSelected [] [])
        false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals input.program)
    (natFunctions :
      ∀ op : Source.Model.NatCallOp,
        input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
          natSelected arithSelected [] [] op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected [] [] declaration.name = some function) :
    CountedDropsNatCallIntArithModuleCallRefines input.program (members.map Input.declaration)
      function declaration code :=
  countedDropsModuleCallRefinesOverNats
    (base := fun ghost =>
      NatExternal.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
    MpzGhost.withMalloc_framed
    (fun _ _ => (NatExternal.callsRefineAt_extend
      (ready.countedNatIntArithPrimitivesRefineAt links linked
        (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
        arithSliced notExtern)).on)
    callees lines (bigResultMembers_sound (bigResultNames_members _)) bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    natFunctions
    (fun _ _ _ closed _ _ =>
      NatExternal.natCallsRefineAt NatExternal.CallInvariant.withCounts
        (NatExternal.includesOf_extend _ _) (NatExternal.defines_of_externals nodup externals)
        closed)
    member value mapped

end Closing.Input

/-- `Closing.Input.CountedDropsNatIntArithModuleCallRefines` from the initial memory and the empty
source heap: `CountedDropsModuleInitialRunsAtPrims` at its arguments, the source model
`Source.Model.prims`, the Nat and the `Int` arithmetic over `dispatcher program`, the identifiers
`dispatcherIds` and the ghost `MpzGhost.withMalloc`. -/
def CountedDropsNatIntArithModuleInitialRuns (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsModuleInitialRunsAtPrims Source.Model.prims
    (fun ghost => NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds P function declaration code

/-- `Closing.Input.CountedDropsNatCallIntArithModuleCallRefines` from the initial memory and the
empty source heap: `CountedDropsModuleInitialRunsAtPrims` at its arguments, the source model with
the calls of the table of the exported `Nat` runtime functions `Source.Model.prims.withNatCalls`,
the Nat and the `Int` arithmetic with the contracts of the table over `dispatcher program`, the
identifiers `dispatcherIds` and the ghost `MpzGhost.withMalloc`. -/
def CountedDropsNatCallIntArithModuleInitialRuns (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsModuleInitialRunsAtPrims Source.Model.prims.withNatCalls
    (fun ghost => NatExternal.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds P function declaration code

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/-- The body profile of the dispatcher at the runtime of
`EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines` (the `Int` arithmetic, the
Nat arithmetic and the contracts of the table of the exported `Nat` runtime functions at the
ghost `ghost` over `dispatcher program`), for a program with distinct definition names
`definitionNamesNodup` (`BodyProfile.natCalls`): `BodyProfile.contractOver` with the data layers of
the dispatcher lifted to the four layers. -/
noncomputable def BodyProfile.natCallIntArithAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program
      (ContractLayer.extend
        (CertiLean.Tactic.Header.NatExternal.extend
          (CertiLean.Tactic.Header.IntArithRun.extend (EndToEnd.dispatcher program) ghost)
          ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals
      (((((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _).lift _).lift _) with
    natCalls := some (.all definitionNamesNodup) }

end CertiLean.CompCert.V318.Concrete.Runtime
