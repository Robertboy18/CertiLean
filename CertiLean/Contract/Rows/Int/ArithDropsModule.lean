/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.ArithCounted
public import CertiLean.Contract.Rows.Int.ArithModule
public import CertiLean.Contract.Rows.Nat.CallDropsModule

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The primitive calls of a module with count steps and the `Int` arithmetic of `lean.h`

A body that releases the result of an `Int` operation after passing it to another one
(`let y := Int.ofNat x; let z := Int.sub y w; dec y`) is certified with the drops of
`CertiLean.Contract.Counted.DropsModule`, whose tie is at the headed ghost of the entry
world, a ghost of the route (`MpzGhost.mallocHeaded_route`). The counted calls of the `Int`
arithmetic hold at every ghost of the route (`IntArithRun.callsRefineAt_selected_withCountsRoute`),
so the primitive calls of such a module refine there:
`Closing.Input.CalleeEntryReady.countedIntArithPrimitivesRefineAt`, for every program, module,
selection of kinds and selection of `Int.ofNat`, over `Closing.Input.contractModuleFunctionsInt`.

`Closing.Input.CalleeEntryReady.countedDropsIntArithModuleCallRefines_linked` gives with them the
claim `Closing.Input.CountedDropsIntArithModuleCallRefines` of every member of such a module, for
every program: if every declaration of the module is certified at `counted = true` and
`drops = true` at the headed ghost of `MpzGhost.withMalloc entry entryHeap` of every entry world
and entry heap over that map (`ContractModuleCalleesReady`), every body passes
`ContractLine.checkCountedWith true` and the `let`s pass `countedBigLetsModule`, every member
refines from big arguments under the closed calls of the module, the counts and the contracts,
those of `Contract.IntArith.family` (and `lean_nat_to_int` when selected) included.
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

/--
**The primitive calls of a module with count steps, the `Int` arithmetic and `Int.ofNat` refine at
every ghost of the route.** For every base runtime `base` with the adapted `lean_is_scalar`
(`isScalar`), every selection of contracts and list `arithSelected` of kinds, the remainders
included, whose slices are in `input.program` (`sliced`, `arithSliced`), every selection
`intSelected` of `Int.ofNat` whose slice is in `input.program` when selected (`intSliced`), every
module `members` that declares no modeled extern (`notExtern`) and every ghost of the route
`ghost` at the entry world `entry` (`MpzGhost.Route`), the calls of the modeled externs refine
over `input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected`
under `WithCounts 0 (MpzTied ghost entry)` at `ContractLayer.extend (IntArithRun.extend base
ghost) ghost`: `callsRefineAt_contractModuleFunctions_or` at
`CalleeEntryReady.countedModulePrimitivesRefineAt` joined with
`IntArithRun.callsRefineAt_selected_withCountsRoute` (`CallsRefineAt.or`) and at the calls of
`lean_nat_to_int` of `Contract.IntOfNat.callsRefineAt_prim_withCounts`; no declaration of the
module is an operation of a kind or `Int.ofNat` (`canonical_ne_of_members`).
-/
theorem CalleeEntryReady.countedIntArithPrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry] :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
      (ContractLayer.extend (IntArithRun.extend base ghost) ghost) projectionIds
      (members.map Input.declaration)
      (input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected)
      Source.Model.prims.call := by
  have lifted : IsScalarRuntimeLayer.Includes (IntArithRun.extend base ghost) := isScalar.lift _
  have family : ContractLayer.IncludesOf Contract.IntArith.family.entries
      (ContractLayer.extend (IntArithRun.extend base ghost) ghost) ghost :=
    (ContractLayer.includesOf_union _ _ _).lift _
  exact callsRefineAt_contractModuleFunctions_or
    (extra := IntArithRun.selectedFunctions arithSelected)
    ((ready.countedModulePrimitivesRefineAt notExtern links linked lifted sliced (intIds := intIds)
        route.framed).or
      (IntArithRun.callsRefineAt_selected_withCountsRoute (lifted.lift _)
        (ContractLayer.includes_extend _ _) family arithSliced fun d declarationMem kind _ =>
          canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
            (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
            d declarationMem))
    fun selected => Contract.IntOfNat.callsRefineAt_prim_withCounts (intSliced selected)
      (lifted.lift _) (ContractLayer.includesOf_extend _ _)
      (canonical_ne_of_members notExtern (f := ``Int.ofNat) (by decide +kernel))

/-- `CountedDropsContractModuleCallRefinesOver` at the `Int` arithmetic over the runtime of the
closed theorems `dispatcher program`, the identifiers `dispatcherIds` and the ghost
`MpzGhost.withMalloc`: the claim of a module with checked drops and the `Int` arithmetic. -/
def CountedDropsIntArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsContractModuleCallRefinesOver (IntArithRun.extend (dispatcher program))
    MpzGhost.withMalloc program dispatcherIds P function declaration code

/--
**`CountedDropsIntArithModuleCallRefines` (compiler IR → C refinement under the contract scope): the members of
a module with checked drops and the `Int` arithmetic refine from big arguments.** For every
selection of contracts and list `arithSelected` of kinds, the remainders included, whose slices
are in `input.program` (`sliced`, `arithSliced`), every selection `intSelected` of `Int.ofNat`
whose slice is in `input.program` when selected (`intSliced`) and every module `members` that
declares no modeled extern (`notExtern`): if every declaration of the module is certified with
the counts and checked drops over
`input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected` at the
runtime `IntArithRun.extend (dispatcher input.program)` (`callees`, `ContractModuleCalleesReady`
at `tails = false`), every body passes `ContractLine.checkCountedWith true excluded checked`
(`lines`) and the `let`s pass `countedBigLetsModule` at the names `bigResultNames` of the module
(`bigLets`; `bigResultMembers_sound`, `bigResultNames_members`), then the function that the map
gives the name of a declaration of the module refines its body from big arguments. It is
`countedDropsModuleCallRefinesOver` at the frame law `MpzGhost.withMalloc_framed`, whose primitive
calls are `CalleeEntryReady.countedIntArithPrimitivesRefineAt` at the headed ghost
(`MpzGhost.mallocHeaded_route`) on every precondition (`CallsRefineAt.on`). It holds for every
program and every module.
-/
theorem CalleeEntryReady.countedDropsIntArithModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (callees :
      input.ContractModuleCalleesReady members (IntArithRun.extend (dispatcher input.program))
        (input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected)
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
      input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected
        declaration.name = some function) :
    CountedDropsIntArithModuleCallRefines input.program (members.map Input.declaration) function
      declaration code :=
  countedDropsModuleCallRefinesOver MpzGhost.withMalloc_framed
    (fun _ _ => (ready.countedIntArithPrimitivesRefineAt links linked
      (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced arithSliced
      notExtern).on)
    callees lines (bigResultMembers_sound (bigResultNames_members _)) bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    member value mapped

end Closing.Input

end CertiLean.EndToEnd
