/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsModule
public import CertiLean.Contract.Rows.Int.OfNatCounted
public import CertiLean.Contract.Rows.Nat.ArithCountedModule

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract module route with checked drops and the Nat arithmetic of `lean.h`

A body that releases the results of calls of its module (`dec y` of a `let y := f x`, at
`drops = true`) is certified with the drops of `CertiLean.Contract.Counted.DropsModule`,
whose tie is at the headed ghost of the entry world (`MpzGhost.headed`). The headed ghost of
`MpzGhost.withMalloc` is a ghost of the route (`MpzGhost.mallocHeaded_route`), so the calls of
the Nat arithmetic of `lean.h` refine there
(`Closing.Input.CalleeEntryReady.countedNatArithPrimitivesRefineAt`), and with them the calls of
the Clight1 `lean_nat_to_int` of `Int.ofNat` when the function map selects it
(`Closing.Input.CalleeEntryReady.countedNatArithIntPrimitivesRefineAt`, at every ghost of the
route, from `Contract.IntOfNat.callsRefineAt_prim_withCounts`).

`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked` joins them, for
every module, every selection of kinds and every selection of `Int.ofNat`: for every base runtime
with the adapted `lean_is_scalar`, if every declaration of the module is certified at
`counted = true` and `drops` at the headed ghost of `MpzGhost.withMalloc entry entryHeap` of every
entry world and entry heap over `Closing.Input.contractModuleFunctionsNat`, every body passes
`ContractLine.checkCountedWith drops`, the bodies of the names `names` return big numbers
(`bigResultBody`) and the `let`s pass `countedBigLetsModule`, then every member refines from big
arguments under the closed calls of the module, the counts and the contracts, those of
`Contract.NatArith.family` (and `lean_nat_to_int` when selected) included. It holds for every
program.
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
**The calls of `lean_nat_to_int` join the function map of a module at every selection of
`Int.ofNat`.** For every function map `extra` after the contract module route, the calls that
refine over `fun name => (input.contractModuleFunctions members links selection false intIds
name).or (extra name)` (`old`), and over `Contract.IntOfNat.functions intIds` when `intSelected`
(`ints`), refine over the map at `intSelected`: a call that the map takes before `Int.ofNat` or
after it is one of `old`, and a call of `lean_nat_to_int` is one of `ints`.
-/
theorem callsRefineAt_contractModuleFunctions_or
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {members : List Input} {links : List (Name × Clight.Function)}
    {selection : ContractSelection} {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    {extra : Name → Option Clight.Function}
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (old : CallsRefineAt good program runtime projectionIds P
      (fun name => (input.contractModuleFunctions members links selection false intIds name).or
        (extra name)) calls)
    (ints : intSelected = true → CallsRefineAt good program runtime projectionIds P
      (Contract.IntOfNat.functions intIds) calls) :
    CallsRefineAt good program runtime projectionIds P
      (fun name => (input.contractModuleFunctions members links selection intSelected intIds
        name).or (extra name)) calls := by
  cases intSelected with
  | false => exact old
  | true =>
    intro name arguments state finalState result call function mapped
    have before : ∀ {found : Clight.Function},
        (((moduleFunctions members name).or (input.contractFunctions links selection name)).or
          (extra name)) = some found →
        (input.contractModuleFunctions members links selection false intIds name).or
          (extra name) = some found := by
      intro found same
      simpa only [contractModuleFunctions, contractFunctionsTied, Bool.cond_false,
        Option.or_none] using same
    have target :
        ((((moduleFunctions members name).or (input.contractFunctions links selection name)).or
          (Contract.IntOfNat.functions intIds name)).or (extra name)) = some function := by
      simpa only [contractModuleFunctions, contractFunctionsTied, Bool.cond_true,
        Option.or_assoc] using mapped
    rcases Option.or_eq_some_iff.1 target with found | ⟨unfound, found⟩
    · rcases Option.or_eq_some_iff.1 found with first | ⟨-, intFound⟩
      · exact old name arguments state finalState result call function
          (before (by rw [first]; rfl))
      · exact ints rfl name arguments state finalState result call function intFound
    · have unmapped :
          (moduleFunctions members name).or (input.contractFunctions links selection name) =
            none := by
        cases first :
            (moduleFunctions members name).or (input.contractFunctions links selection name)
        · rfl
        · rw [first] at unfound
          simp at unfound
      exact old name arguments state finalState result call function
        (before (by rw [unmapped]; exact found))

/--
**The primitive calls of a module with count steps and `Int.ofNat` refine at every ghost of the
route.** The premises of `CalleeEntryReady.countedNatArithPrimitivesRefineAt` and a selection
`intSelected` of `Int.ofNat` whose slice is in `input.program` when selected (`intSliced`) give
the calls of the modeled externs over
`input.contractModuleFunctionsNat members links selection intSelected intIds natSelected` under
`WithCounts 0 (MpzTied ghost entry)`: `callsRefineAt_contractModuleFunctions_or` at
`CalleeEntryReady.countedNatArithPrimitivesRefineAt` and the calls of `lean_nat_to_int` of
`Contract.IntOfNat.callsRefineAt_prim_withCounts`, which no declaration of the module shadows
(`canonical_ne_of_members`).
-/
theorem CalleeEntryReady.countedNatArithIntPrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry] :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
      (ContractLayer.extend (NatArithRun.extend base ghost) ghost) projectionIds
      (members.map Input.declaration)
      (input.contractModuleFunctionsNat members links selection intSelected intIds natSelected)
      Source.Model.prims.call :=
  callsRefineAt_contractModuleFunctions_or (extra := NatArithRun.selectedFunctions natSelected)
    (ready.countedNatArithPrimitivesRefineAt links linked isScalar sliced natSliced notExtern
      (intIds := intIds) (projectionIds := projectionIds) (route := route))
    fun selected => Contract.IntOfNat.callsRefineAt_prim_withCounts (intSliced selected)
      ((isScalar.lift _).lift _) (ContractLayer.includesOf_extend _ _)
      (canonical_ne_of_members notExtern (f := ``Int.ofNat) (by decide +kernel))

/--
**The members of a module with checked drops and the Nat arithmetic refine from big arguments.**
For every base runtime `base` with the adapted `lean_is_scalar` (`isScalar`), every selection of
contracts and list `natSelected` of kinds whose slices are in `input.program` (`sliced`,
`natSliced`), every selection `intSelected` of `Int.ofNat` whose slice is in `input.program` when
selected (`intSliced`; at `intSelected = false` it holds vacuously: the module without `Int.ofNat`)
and every module `members` that declares no modeled extern (`notExtern`): if at the headed ghost
of `MpzGhost.withMalloc entry entryHeap` of every entry world and entry heap every declaration of
the module has a generated callee whose body is certified at `counted = true` and `drops` over
`input.contractModuleFunctionsNat members links selection intSelected intIds natSelected`
(`callees`), every body passes `ContractLine.checkCountedWith drops excluded checked` (`lines`),
the bodies of the names `names` pass `bigResultBody` (`bodies`) and the `let`s pass
`countedBigLetsModule` (`bigLets`), then the function that the map gives the name of a declaration
of the module refines its body from big arguments
(`CountedDropsContractModuleCallRefinesOver`). It is `countedDropsModuleCallRefinesOver` at the
frame law `MpzGhost.withMalloc_framed`, whose primitive calls are
`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` at the headed ghost
(`MpzGhost.mallocHeaded_route`) on every precondition (`CallsRefineAt.on`).
-/
theorem CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind) {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed) projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected)
              callee true [] [] false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    (bigLets : countedBigLetsModule (members.map Input.declaration) names = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    CountedDropsContractModuleCallRefinesOver (NatArithRun.extend base) MpzGhost.withMalloc
      input.program projectionIds (members.map Input.declaration) function declaration code :=
  countedDropsModuleCallRefinesOver MpzGhost.withMalloc_framed
    (fun _ _ => (ready.countedNatArithIntPrimitivesRefineAt links linked isScalar sliced intSliced
      natSliced notExtern).on)
    callees lines bodies bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    member value mapped

/-- `CountedDropsContractModuleCallRefinesOver` at the Nat arithmetic over the runtime of the
closed theorems `dispatcher program`, the identifiers `dispatcherIds` and the ghost
`MpzGhost.withMalloc`: the claim of a module with checked drops and the Nat arithmetic. -/
def CountedDropsNatArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsContractModuleCallRefinesOver (NatArithRun.extend (dispatcher program))
    MpzGhost.withMalloc program dispatcherIds P function declaration code

/-- **`CountedDropsNatArithModuleCallRefines` (compiler IR → C refinement under the contract scope).**
`CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked` at `dispatcher input.program`
and `dispatcherIds`, with `Int.ofNat` selected or not, at the names `bigResultNames` of the
module, whose bodies return big numbers for every module (`bigResultMembers_sound`,
`bigResultNames_members`): what is left are the
certified callees (`callees`), the checked lines at `drops = true` (`lines`) and the Boolean test
`countedBigLetsModule` of the `let`s (`bigLets`). It holds for every program. -/
theorem CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatArithRun.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatArithRun.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected)
              callee true [] [] false true callee.code)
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
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    CountedDropsNatArithModuleCallRefines input.program (members.map Input.declaration) function
      declaration code :=
  ready.countedDropsNatArithModuleCallRefinesOver_linked links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced callees
    notExtern lines
    (bigResultMembers_sound (bigResultNames_members _)) bigLets member value mapped

end Closing.Input

end CertiLean.EndToEnd
