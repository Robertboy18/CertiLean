/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.DropsOnceModule
public import CertiLean.Contract.Rows.Nat.ArithDropsModule
public import CertiLean.Contract.Rows.Nat.ArithOnceModule

/-!
# The contract module route with checked drops, the Nat arithmetic and both tables

The contract module route with checked drops over ground statics and once cells
(`CertiLean.Contract.DropsOnceModule`) closes the calls of a module over the contracts
at the ghost `MpzGhost.withWord`; the route with checked drops and the Nat arithmetic of `lean.h`
(`CertiLean.Contract.Rows.Nat.ArithDropsModule`) closes them over the contracts and the Nat
arithmetic, with `lean_nat_to_int` when `Int.ofNat` is selected, at the ghost
`MpzGhost.withMalloc`. This file joins them, for every module, every selection of kinds and of
`Int.ofNat`, and every two tables:

* `EndToEnd.CountedDropsNatArithTablesModuleCallRefines`: `CountedDropsWarmModuleCallRefinesAtPrims`
  over the stored values of the tables at the base runtime `NatArithRun.extend (dispatcher
  program)`, the ghost `MpzGhost.withMalloc` and `dispatcherIds`, from the caller worlds of
  `Closing.TablesWarm`;
* `Closing.Input.contractModuleTableFunctionsNat`: the function map
  `Closing.Input.contractModuleCellFunctionsNat` with no function at the names of the ground
  statics;
* `Closing.Input.CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked`: the claim
  for every member of a module whose bodies are certified with both tables at `counted = true` and
  `drops` over that map. It holds for every program.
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

/-- The claim of the contract module route with checked drops, the Nat arithmetic of `lean.h`,
ground statics and once reads: `CountedDropsWarmModuleCallRefinesAtPrims` at the base runtime
`NatArithRun.extend (dispatcher program)`, the ghost `MpzGhost.withMalloc` and `dispatcherIds`,
over the source primitives whose calls of the names of the table of statics `pointers` and the
table of once cells `cells` return their values `value` (`Closing.tablesStored`), from the caller
worlds where the statics are placed at the direct context of every input of `members` and the
cells are warm (`Closing.TablesWarm`). -/
def CountedDropsNatArithTablesModuleCallRefines (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesAtPrims
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (NatArithRun.extend (dispatcher program)) MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

variable (input) in
/-- `input.contractModuleCellFunctionsNat members links selection intSelected intIds natSelected
cells` at the names other than those of the entries of the table of statics `pointers`, and none
at those: the function map of `CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked`,
whose members read the two tables through `Primitives.withWarmCells`. -/
def contractModuleTableFunctionsNat (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (natSelected : List NatArithClight.Kind) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if pointers.any (·.1 == name) then none
    else input.contractModuleCellFunctionsNat members links selection intSelected intIds
      natSelected cells name

/--
**The members of a module with checked drops, the Nat arithmetic of `lean.h`, ground statics and
once reads refine from big arguments at the dropped parameters, over the placed statics and the
warm cells (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family`).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
the slices of the selected contracts and kinds `natSelected` (`sliced`, `natSliced`), a selection
`intSelected` of `Int.ofNat` whose slice is in `input.program` when selected (`intSliced`), a
module `members` none of whose names is a modeled extern (`notExtern`), a table of ground statics
`pointers` and a table of once cells `cells`, none of whose names is a declaration of the module
(`undeclared`): if at the headed ghost of `MpzGhost.withMalloc entry entryHeap` of every entry
world and entry heap every declaration `d` of the module has a generated callee at
`ContractLayer.extend (NatArithRun.extend (dispatcher input.program) ghost) ghost`, emitted in the
context of the function section of `input`, whose lowered function
`input.contractModuleTableFunctionsNat … pointers cells` maps the name of `d` to, whose direct
context is that of an input of `members`, whose context calls no name of the tables as a standard
extern, with a body certified at `counted = true`, with the ground reads of `pointers`, the once
reads of `cells` and at `drops` over the top-half primitives with the partial applications at the
arities of the module (`callees`), every body passes `ContractLine.checkCountedWith drops excluded
checked` (`lines`) and the `let`s of the module pass `warmBigLetsModule` at the names of the tables
(`bigLets`), then for every value `value` of the generated type of each cell (`valueTyped`) every
member refines under the closed calls of the module, the contracts and the Nat arithmetic over the
stored values of the tables, from the caller worlds where the statics are placed with the values
`value` and the cells are warm with them, from big arguments at the parameters that it drops or
passes to a call of the module (`CountedDropsNatArithTablesModuleCallRefines`).

It is `Closing.Input.countedDropsTablesWarm_of` at the base runtime
`NatArithRun.extend (dispatcher input.program)`, the frame law `MpzGhost.withMalloc_framed` and the
primitive calls of `CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` at the headed ghost
(`MpzGhost.mallocHeaded_route`). It holds for every program.
-/
theorem CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind) {drops : Bool}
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
                (NatArithRun.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctionsNat members links selection intSelected intIds
                  natSelected pointers cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend
                  (NatArithRun.extend (dispatcher input.program)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctionsNat members links selection intSelected intIds
                  natSelected pointers cells)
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
      input.contractModuleTableFunctionsNat members links selection intSelected intIds natSelected
        pointers cells declaration.name = some function) :
    CountedDropsNatArithTablesModuleCallRefines input.program members pointers cells value
      (members.map Input.declaration) function declaration code :=
  countedDropsTablesWarm_of
    (base := NatArithRun.extend (dispatcher input.program)) MpzGhost.withMalloc_framed
    (functions := input.contractModuleTableFunctionsNat members links selection intSelected intIds
      natSelected pointers cells)
    (fun _ => rfl) undeclared callees notExtern lines bigLets
    (fun entry entryHeap =>
      ready.countedNatArithIntPrimitivesRefineAt links linked
        (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
        notExtern (route := MpzGhost.mallocHeaded_route entry entryHeap))
    value valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
