/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.DropsOnceModule
import CertiLean.Tactic.Header.NatAbsClosing
import CertiLean.Tactic.Header.NatArithDropsModule
import CertiLean.Runtime.Contract.MarkedWarm

/-!
# The contract module route with checked drops, `Int.natAbs` and both tables

The contract module route with checked drops over ground statics and once cells
(`CertiLean.Runtime.Contract.DropsOnceModule`) closes the calls of a module over the contracts
at every runtime and ghost whose primitive calls refine (`Closing.Input.countedDropsTablesWarm_of`).
The counted call route of `Int.natAbs` (`CertiLean.Tactic.Header.NatAbsClosing`) runs the Clight1
`lean_nat_abs` at every ghost of the route (`NatAbs.Targets.callsRefineAt_countedRoute`). This
file joins them, for every program, every module and every two tables:

* `EndToEnd.CountedDropsNatAbsTablesModuleCallRefines`: `CountedDropsWarmModuleCallRefinesAtPrims`
  over the stored values of the tables at the base runtime
  `NatAbs.extend (IntArithRun.extend (dispatcher program) ghost) ghost`, the ghost
  `MpzGhost.withMalloc` and `dispatcherIds`, from the caller worlds of `Closing.TablesWarm`;
* `Closing.Input.contractModuleTableFunctionsNatAbs`: the function map of the contract module
  route at a selection of `Int.ofNat`, then the Clight1 bodies of the selected kinds of the `Int`
  arithmetic of `lean.h`, then the Clight1 `lean_nat_abs` at the names of `Int.natAbs`, with no
  function at the names of the tables;
* `EndToEnd.CountedMarkedNatAbsTables`, `Closing.Input.CalleeEntryReady.countedMarkedNatAbsTables`:
  the same claim from the calls of `countedBigArgumentsAt P marks`, for every member of a module
  that passes `markedWarmModule` at the names of the tables
  (`CertiLean.Runtime.Contract.MarkedWarm`);
* `Closing.Input.CalleeEntryReady.countedDropsNatAbsTablesModuleCallRefines_linked`: the claim
  for every member of a module whose bodies are certified with both tables at `counted = true` and
  `drops` over that map, the instance of `CalleeEntryReady.countedMarkedNatAbsTables` at
  `memberMarks P` and no names (`markedWarmModule_memberMarks`,
  `countedBigArgumentsAt_memberMarks`). It holds for every program.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- The claim of the contract module route with checked drops, calls of `Int.natAbs`, ground
statics and once reads: `CountedDropsWarmModuleCallRefinesAtPrims` at the base runtime
`NatAbs.extend (IntArithRun.extend (dispatcher program) ghost) ghost` (the contracts of
`Contract.NatAbs.family` and of `Contract.IntArith.family` at the ghost), the ghost
`MpzGhost.withMalloc` and `dispatcherIds`, over the source primitives whose calls of the names of
the table of statics `pointers` and the table of once cells `cells` return their values `value`
(`Closing.tablesStored`), from the caller worlds where the statics are placed at the direct context
of every input of `members` and the cells are warm (`Closing.TablesWarm`). -/
def CountedDropsNatAbsTablesModuleCallRefines (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesAtPrims
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (fun ghost => NatAbs.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

/-- Counted calls with absolute values require numeric arguments only at
positions the body drops or passes to marked positions in a callee. -/
def CountedMarkedNatAbsTables (marks : Name → Option (List Nat)) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesOn (countedBigArgumentsAt P marks)
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (fun ghost => NatAbs.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

variable (input) in
/-- `input.contractModuleFunctions members links selection intSelected intIds` and, at the other
names, the Clight1 bodies of the kinds `arithSelected` of the `Int` arithmetic of `lean.h` at the
LP64 identifiers (`IntArithRun.selectedFunctions`), then the Clight1 `lean_nat_abs` at the
identifiers `ids` at every name whose canonical name is `Int.natAbs` (`NatAbs.functions`), at the
names other than those of the entries of the table of statics `pointers` and of the table of once
cells `cells`, and none at those: the function map of
`CalleeEntryReady.countedDropsNatAbsTablesModuleCallRefines_linked`, whose members read the two
tables through `Primitives.withWarmCells`. -/
def contractModuleTableFunctionsNatAbs (members : List Input)
    (links : List (Name × Clight.Function)) (selection : ContractSelection) (intSelected : Bool)
    (intIds : NatToIntClight.Identifiers) (arithSelected : List IntArithClight.Kind)
    (ids : NatAbsClight.Identifiers) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if pointers.any (·.1 == name) then none
    else if cells.any (·.1 == name) then none
    else (input.contractModuleFunctions members links selection intSelected intIds name).or
      ((IntArithRun.selectedFunctions arithSelected name).or
        (NatAbs.functions (NatAbsClight.function Contract.NatComparison.objectPointer ids) name))

/-- The primitive calls behind the arithmetic and absolute-value table.
The choice of marked positions affects the caller invariant, so both forms
of the module proof can use these same header calls. -/
theorem CalleeEntryReady.natAbsTableCalls
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    let ghost := (MpzGhost.withMalloc entry entryHeap).headed
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
      (ContractLayer.extend (NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost)
        ghost) ghost) dispatcherIds (members.map Input.declaration)
      (input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
        arithSelected ids [] []) Source.Model.prims.call := by
    dsimp only
    let ghost := (MpzGhost.withMalloc entry entryHeap).headed
    let base := NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost
    have lifted : DataRuntimeIncludes base input.program dispatcherIds :=
      ((dataRuntimeIncludes_dispatcher input.program).lift _).lift _
    have contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries
        (ContractLayer.extend base ghost) ghost :=
      ⟨fun call => by
        cases call with
        | entry member external_eq trace_eq rule =>
            exact Or.inl (Or.inr (.entry member external_eq trace_eq rule))⟩
    have intContracts : ContractLayer.IncludesOf Contract.IntArith.family.entries
        (ContractLayer.extend base ghost) ghost :=
      ⟨fun call => by
        cases call with
        | entry member external_eq trace_eq rule =>
            exact Or.inl (Or.inl (Or.inr (.entry member external_eq trace_eq rule)))⟩
    exact callsRefineAt_contractModuleFunctions_or
      ((ready.countedModulePrimitivesRefineAt notExtern links linked lifted.isScalar sliced
          (intIds := intIds) (MpzGhost.mallocHeaded_route entry entryHeap).framed).or
        ((IntArithRun.callsRefineAt_selected_withCountsRoute
            (route := MpzGhost.mallocHeaded_route entry entryHeap) (lifted.isScalar.lift _)
            (ContractLayer.includes_extend _ _) intContracts arithSliced
            fun d declarationMem kind _ =>
              canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
                (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
                d declarationMem).or
          (targets.callsRefineAt_countedRoute
            (route := MpzGhost.mallocHeaded_route entry entryHeap)
            (lifted.isScalar.lift _) (lifted.refCount.lift _) (ContractLayer.includes_extend _ _)
            contracts intContracts
            (canonical_ne_of_members notExtern (f := ``Int.natAbs) (by decide +kernel)))))
      fun selected => Contract.IntOfNat.callsRefineAt_prim_withCounts (intSliced selected)
        (lifted.isScalar.lift _) (route := MpzGhost.mallocHeaded_route entry entryHeap)
        (ContractLayer.includesOf_extend _ _)
        (canonical_ne_of_members notExtern (f := ``Int.ofNat) (by decide +kernel))

/-- Marked call positions account for returning a numeric helper result even
when the caller drops it and the helper reads a warmed cell. -/
theorem CalleeEntryReady.countedMarkedNatAbsTables
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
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
                (NatAbs.extend
                  (IntArithRun.extend (dispatcher input.program)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
                  arithSelected ids pointers cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend
                  (NatAbs.extend
                    (IntArithRun.extend (dispatcher input.program)
                      (MpzGhost.withMalloc entry entryHeap).headed)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
                  arithSelected ids pointers cells)
                callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name} {marks : Name → Option (List Nat)}
    (marked :
      markedWarmModule (members.map Input.declaration) (pointers.map (·.1) ++ cells.map (·.1))
        names marks = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
        arithSelected ids pointers cells declaration.name = some function) :
    CountedMarkedNatAbsTables marks input.program members pointers cells value
      (members.map Input.declaration) function declaration code :=
  have sound := markedWarmModule_sound marked
  countedDropsTablesWarmOn_of
    (base := fun ghost => NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
    MpzGhost.withMalloc_framed
    (functions := input.contractModuleTableFunctionsNatAbs members links selection intSelected
      intIds arithSelected ids pointers cells)
    (fun _ => rfl) undeclared callees notExtern lines value
    (warmBigLetsModuleAt_bigLet sound.1 sound.2.1 sound.2.2.1 sound.2.2.2
      (fun d dMember body isBody =>
        ContractLine.checkCountedWith_delFree (lines d dMember body isBody))
      fun _ => mem_names_of_tablesStored)
    (countedBigArgumentsAt_dropsPre sound.2.2.1)
    (ready.natAbsTableCalls links linked sliced intSliced targets arithSliced notExtern)
    valueTyped member isCode mapped

/--
**The members of a module with checked drops, calls of `Int.natAbs`, ground statics and once
reads refine from big arguments at the dropped parameters, over the placed statics and the warm
cells (claim level 1 under the contract scope and the contracts of `Contract.NatAbs.family` and
`Contract.IntArith.family`).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
the slices of the selected contracts (`sliced`), a selection `intSelected` of `Int.ofNat` whose
slice is in `input.program` when selected (`intSliced`), identifiers `ids` of `lean_nat_abs` with
its program facts (`targets`, `NatAbs.Targets`), a list `arithSelected` of kinds of the `Int`
arithmetic of `lean.h`, the remainders included, whose slices are in `input.program`
(`arithSliced`), a module `members` none of whose names is a modeled
extern (`notExtern`), a table of ground statics `pointers` and a table of once cells `cells`, none
of whose names is a declaration of the module (`undeclared`): if at the headed ghost of
`MpzGhost.withMalloc entry entryHeap` of every entry world and entry heap every declaration `d` of
the module has a generated callee at the runtime
`ContractLayer.extend (NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
ghost`, emitted in the context of the function section of `input`, whose lowered function
`input.contractModuleTableFunctionsNatAbs … pointers cells` maps the name of `d` to, whose
direct context is that of an input of `members`, whose context calls no name of the tables as a
standard extern, with a body certified at `counted = true`, with the ground reads of `pointers`,
the once reads of `cells` and at `drops` over the top-half primitives with the partial
applications at the arities of the module (`callees`), every body passes
`ContractLine.checkCountedWith drops excluded checked` (`lines`) and the `let`s of the module pass
`warmBigLetsModule` at the names of the tables (`bigLets`), then for every value `value` of the
generated type of each cell (`valueTyped`) every member refines under the closed calls of the
module, the contracts, the selected `Int` arithmetic and `lean_nat_abs` over the stored values of
the tables, from the caller
worlds where the statics are placed with the values `value` and the cells are warm with them, from
big arguments at the parameters that it drops or passes to a call of the module
(`CountedDropsNatAbsTablesModuleCallRefines`).

It is `CalleeEntryReady.countedMarkedNatAbsTables` at the marks `memberMarks` and no marked name
(`markedWarmModule_memberMarks`, `countedBigArgumentsAt_memberMarks`). It holds for every program.
-/
theorem CalleeEntryReady.countedDropsNatAbsTablesModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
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
                (NatAbs.extend
                  (IntArithRun.extend (dispatcher input.program)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
                  arithSelected ids pointers cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend
                  (NatAbs.extend
                    (IntArithRun.extend (dispatcher input.program)
                      (MpzGhost.withMalloc entry entryHeap).headed)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
                  arithSelected ids pointers cells)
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
      input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
        arithSelected ids pointers cells declaration.name = some function) :
    CountedDropsNatAbsTablesModuleCallRefines input.program members pointers cells value
      (members.map Input.declaration) function declaration code := by
  have claim := ready.countedMarkedNatAbsTables links linked sliced intSliced targets arithSliced
    undeclared callees notExtern lines (names := []) (marks := memberMarks _)
    ((markedWarmModule_memberMarks _ _).trans bigLets) value valueTyped member isCode mapped
  unfold CountedMarkedNatAbsTables at claim
  rw [countedBigArgumentsAt_memberMarks] at claim
  exact claim

end Closing.Input

end CertiLean.EndToEnd
