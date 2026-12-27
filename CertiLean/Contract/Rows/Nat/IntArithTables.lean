/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.ArithDropsModule
public import CertiLean.Contract.Rows.Nat.ArithDropsTables

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract module route with checked drops, the Nat and the `Int` arithmetic and both tables

The contract module route with checked drops over ground statics and once cells closes the calls
of a module at every runtime and ghost whose primitive calls refine
(`Closing.Input.countedDropsTablesWarm_of`). The primitive calls of the Nat arithmetic of `lean.h`
refine at every base runtime (`Closing.Input.CalleeEntryReady.countedNatArithIntPrimitivesRefineAt`)
and those of its `Int` arithmetic at every runtime with the contracts of `Contract.IntArith.family`
(`IntArithRun.callsRefineAt_selected_withCountsRoute`). This file joins them, for every program,
every module, every two selections of kinds and every two tables:

* `EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines`:
  `CountedDropsWarmModuleCallRefinesAtPrims` over the stored values of the tables at the base
  runtime `NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost`, the ghost
  `MpzGhost.withMalloc` and `dispatcherIds`, from the caller worlds of `Closing.TablesWarm`;
* `Closing.Input.contractModuleTableFunctionsNatInt`: the function map of the contract module
  route with the Nat arithmetic, then the functions of the selected kinds of the `Int`
  arithmetic, with no function at the names of the tables;
* `Closing.Input.CalleeEntryReady.countedDropsNatIntArithTablesModuleCallRefines_linked`: the
  claim for every member of a module whose bodies are certified with both tables at
  `counted = true` and `drops` over that map. It holds for every program;
* `BodyProfile.natIntArithAt`: the profile of the contract route at that runtime.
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

/-- The claim of the contract module route with checked drops, the Nat and the `Int` arithmetic of
`lean.h`, ground statics and once reads: `CountedDropsWarmModuleCallRefinesAtPrims` at the base
runtime `NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost` (the contracts
of `Contract.NatArith.family` and of `Contract.IntArith.family` at the ghost), the ghost
`MpzGhost.withMalloc` and `dispatcherIds`, over the source primitives whose calls of the names of
the table of statics `pointers` and the table of once cells `cells` return their values `value`
(`Closing.tablesStored`), from the caller worlds where the statics are placed at the direct
context of every input of `members` and the cells are warm (`Closing.TablesWarm`). -/
def CountedDropsNatIntArithTablesModuleCallRefines (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesAtPrims
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (fun ghost => NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

variable (input) in
/-- `input.contractModuleFunctionsNat members links selection intSelected intIds natSelected`
and, at the other names, the functions of the kinds `arithSelected` of the `Int` arithmetic
(`IntArithRun.selectedFunctions`), at the names other than those of the entries of the table of
statics `pointers` and of the table of once cells `cells`, and none at those: the function map of
`CalleeEntryReady.countedDropsNatIntArithTablesModuleCallRefines_linked`. -/
def contractModuleTableFunctionsNatInt (members : List Input)
    (links : List (Name × Clight.Function)) (selection : ContractSelection) (intSelected : Bool)
    (intIds : NatToIntClight.Identifiers) (natSelected : List NatArithClight.Kind)
    (arithSelected : List IntArithClight.Kind) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if pointers.any (·.1 == name) then none
    else if cells.any (·.1 == name) then none
    else (input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
      name).or (IntArithRun.selectedFunctions arithSelected name)

/--
**The members of a module with checked drops, the Nat and the `Int` arithmetic, ground statics and
once reads refine from big arguments at the dropped parameters, over the placed statics and the
warm cells (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family` and `Contract.IntArith.family`).**

The hypotheses are those of `CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked`
with the slices of the kinds `arithSelected` of the `Int` arithmetic, the remainders included
(`arithSliced`), at the runtime `ContractLayer.extend (NatArithRun.extend (IntArithRun.extend
(dispatcher input.program) ghost) ghost) ghost` of the headed ghost of
`MpzGhost.withMalloc entry entryHeap` and over the function map
`input.contractModuleTableFunctionsNatInt … natSelected arithSelected pointers cells`.

It is `Closing.Input.countedDropsTablesWarm_of` at that base runtime, the frame law
`MpzGhost.withMalloc_framed` and the primitive calls of
`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` at the base runtime
`IntArithRun.extend (dispatcher input.program) ghost` joined with
`IntArithRun.callsRefineAt_selected_withCountsRoute` (`CallsRefineAt.or`) at the headed ghost, a
ghost of the route (`MpzGhost.mallocHeaded_route`); no declaration of the module is an operation
of a kind (`canonical_ne_of_members`). It holds for every program.
-/
theorem CalleeEntryReady.countedDropsNatIntArithTablesModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind) {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatArithRun.extend
                  (IntArithRun.extend (dispatcher input.program)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctionsNatInt members links selection intSelected
                  intIds natSelected arithSelected pointers cells d.name =
                some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend
                  (NatArithRun.extend
                    (IntArithRun.extend (dispatcher input.program)
                      (MpzGhost.withMalloc entry entryHeap).headed)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctionsNatInt members links selection intSelected
                  intIds natSelected arithSelected pointers cells)
                callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (bigLets :
      warmBigLetsModule (members.map Input.declaration)
        (pointers.map (·.1) ++ cells.map (·.1)) = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected pointers cells declaration.name = some function) :
    CountedDropsNatIntArithTablesModuleCallRefines input.program members pointers cells value
      (members.map Input.declaration) function declaration code :=
  countedDropsTablesWarm_of
    (base := fun ghost =>
      NatArithRun.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
    MpzGhost.withMalloc_framed
    (functions := input.contractModuleTableFunctionsNatInt members links selection intSelected
      intIds natSelected arithSelected pointers cells)
    (fun _ => rfl) undeclared callees notExtern lines bigLets
    (fun entry entryHeap => by
      have lifted : DataRuntimeIncludes
          (IntArithRun.extend (dispatcher input.program)
            (MpzGhost.withMalloc entry entryHeap).headed) input.program dispatcherIds :=
        (dataRuntimeIncludes_dispatcher input.program).lift _
      have family : ContractLayer.IncludesOf Contract.IntArith.family.entries
          (ContractLayer.extend
            (NatArithRun.extend
              (IntArithRun.extend (dispatcher input.program)
                (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed :=
        ((ContractLayer.includesOf_union _ _ _).lift _).lift _
      exact (ready.countedNatArithIntPrimitivesRefineAt links linked lifted.isScalar sliced
          intSliced natSliced notExtern (route := MpzGhost.mallocHeaded_route entry entryHeap)).or
        (IntArithRun.callsRefineAt_selected_withCountsRoute
          (route := MpzGhost.mallocHeaded_route entry entryHeap)
          ((lifted.isScalar.lift _).lift _) (ContractLayer.includes_extend _ _) family arithSliced
          fun d declarationMem kind _ =>
            canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
              (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
              d declarationMem))
    value valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/-- The profile `BodyProfile.dispatcher program globals` at the runtime of the contracts of
`Contract.IntArith.family`, of the Nat arithmetic of `lean.h` and of the layer at the ghost
`ghost` over `dispatcher program`: `BodyProfile.contractOver` with the data layers of the
dispatcher lifted to the three. -/
noncomputable def BodyProfile.natIntArithAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) :
    BodyProfile program
      (ContractLayer.extend
        (CertiLean.Tactic.Header.NatArithRun.extend
          (CertiLean.Tactic.Header.IntArithRun.extend (EndToEnd.dispatcher program) ghost)
          ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.contractOver program globals
    ((((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _).lift _)

end CertiLean.CompCert.V318.Concrete.Runtime
