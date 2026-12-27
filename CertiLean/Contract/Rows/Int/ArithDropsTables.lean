/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.DropsOnceModule
public import CertiLean.Contract.Marked.Warm
public import CertiLean.Contract.Rows.Int.ArithDropsModule
public import CertiLean.Contract.Rows.Int.ArithOnceModule

/-!
# The contract module route with checked drops, the `Int` arithmetic and both tables

The contract module route with checked drops over ground statics and once cells
(`CertiLean.Contract.DropsOnceModule`) closes the calls of a module over the contracts
at the ghost `MpzGhost.withWord`; the route with checked drops and the `Int` arithmetic of `lean.h`
(`CertiLean.Contract.Rows.Int.ArithDropsModule`) closes them over the contracts and the `Int`
arithmetic, the remainders included, with `lean_nat_to_int` when `Int.ofNat` is selected, at the
ghost `MpzGhost.withMalloc`. This file joins them, for every module, every selection of kinds and
of `Int.ofNat`, and every two tables:

* `EndToEnd.CountedDropsIntArithTablesModuleCallRefines`: `CountedDropsWarmModuleCallRefinesAtPrims`
  over the stored values of the tables at the base runtime `IntArithRun.extend (dispatcher
  program)`, the ghost `MpzGhost.withMalloc` and `dispatcherIds`, from the caller worlds of
  `Closing.TablesWarm`, and `EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines` the same
  at the inline-closure header: the base runtime `IntArithRun.extend` of the data runtime layers
  over `dispatcherBase` at the generated-main projection identifiers;
* `Closing.Input.contractModuleTableFunctionsInt`: the function map
  `Closing.Input.contractModuleCellFunctionsInt` with no function at the names of the ground
  statics;
* `Closing.Input.IntArithTablesCallees`,
  `Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked`: the claim
  from the calls of `countedBigArgumentsAt P marks`, for every member of a module that passes
  `markedWarmModule` at the names of the tables (`CertiLean.Contract.Marked.Warm`);
* `Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`: the claim
  for every member of a module whose bodies are certified with both tables at `counted = true` and
  `drops` over that map, at every base runtime with a `lean_is_scalar` layer and all projection
  identifiers: both claims are instances. It is the instance of
  `CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked` at `memberMarks P` and no
  names (`markedWarmModule_memberMarks`, `countedBigArgumentsAt_memberMarks`). It holds for every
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

/-- The claim of the contract module route with checked drops, the `Int` arithmetic of `lean.h`,
ground statics and once reads: `CountedDropsWarmModuleCallRefinesAtPrims` at the base runtime
`IntArithRun.extend (dispatcher program)`, the ghost `MpzGhost.withMalloc` and `dispatcherIds`,
over the source primitives whose calls of the names of the table of statics `pointers` and the
table of once cells `cells` return their values `value` (`Closing.tablesStored`), from the caller
worlds where the statics are placed at the direct context of every input of `members` and the
cells are warm (`Closing.TablesWarm`). -/
def CountedDropsIntArithTablesModuleCallRefines (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesAtPrims
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (IntArithRun.extend (dispatcher program)) MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

/-- The claim of the contract module route with checked drops, the `Int` arithmetic of `lean.h`,
ground statics and once reads at the inline-closure header:
`CountedDropsWarmModuleCallRefinesAtPrims` at the base runtime `IntArithRun.extend` of the data
runtime layers over `dispatcherBase` at the generated-main projection identifiers, the ghost
`MpzGhost.withMalloc` and those identifiers, over the same primitives and caller worlds as
`CountedDropsIntArithTablesModuleCallRefines`. -/
def HeaderCountedDropsIntArithTablesModuleCallRefines (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesAtPrims
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (IntArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    MpzGhost.withMalloc program Program.GeneratedMainInlineHeader.identifiers.projection
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

variable (input) in
/-- `input.contractModuleCellFunctionsInt members links selection intSelected intIds arithSelected
cells` at the names other than those of the entries of the table of statics `pointers`, and none
at those: the function map of `CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`,
whose members read the two tables through `Primitives.withWarmCells`. -/
def contractModuleTableFunctionsInt (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Kind) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if pointers.any (·.1 == name) then none
    else input.contractModuleCellFunctionsInt members links selection intSelected intIds
      arithSelected cells name

/-- The callees of the members `members` of a module at both tables with the `Int` arithmetic,
for every entry block and heap: as in `TablesCallees`, under the contract layer over
`IntArithRun.extend base` at the ghost `MpzGhost.withMalloc`, the projection identifiers
`projectionIds` and the functions of `contractModuleTableFunctionsInt` (the premise `callees` of
`CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`). -/
def IntArithTablesCallees (input : Input) (members : List Input)
    (links : List (Name × Clight.Function)) (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (selection : ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Kind) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (drops : Bool) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ∀ d ∈ members.map Input.declaration,
      ∃ callee : GeneratedCallee input.program
          (ContractLayer.extend
            (IntArithRun.extend base
              (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed),
        callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
          input.contractModuleTableFunctionsInt members links selection intSelected intIds
              arithSelected pointers cells d.name = some callee.lowered.function ∧
          (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
          (∀ pointer ∈ pointers, ∀ info cName,
            Direct.requireFunction callee.directContext pointer.1 = .ok info →
              info.callMode ≠ .standardExtern cName) ∧
          (∀ cellEntry ∈ cells, ∀ info cName,
            Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
              info.callMode ≠ .standardExtern cName) ∧
          CalleeBodyReadyWith input.programCertificate input.program
            (ContractLayer.extend
              (IntArithRun.extend base
                (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed) projectionIds
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (input.contractModuleTableFunctionsInt members links selection intSelected intIds
              arithSelected pointers cells)
            callee true pointers cells false drops callee.code

/--
**The members of a module with checked drops, the `Int` arithmetic of `lean.h`, ground statics and
once reads refine from big arguments at the marked parameters, over the placed statics and the
warm cells (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`).**

The premises of `CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`, with the
test `warmBigLetsModule` replaced by a marking `marks` and names `names` at which the module passes
`markedWarmModule` at the names of the tables (`marked`, decided by the kernel): every member
refines under the closed calls of the module, the contracts and the `Int` arithmetic over the
stored values of the tables, from the caller worlds where the statics are placed with the values
`value` and the cells are warm with them, from the calls of `countedBigArgumentsAt P marks`
(`CountedDropsWarmModuleCallRefinesOn` at `IntArithRun.extend base`, `MpzGhost.withMalloc` and
`projectionIds`): `CountedMarkedIntArithTablesModuleCallRefines` at `dispatcher input.program`
and `dispatcherIds`, `HeaderCountedMarkedIntArithTablesModuleCallRefines` at the inline-closure
header. An argument at a position that `marks` does not give may be any value, and a
member may drop the result of a call of a name of `names`.

It is `Closing.Input.countedDropsTablesWarmOn_of` at the base runtime `IntArithRun.extend base`,
the frame law `MpzGhost.withMalloc_framed`, the precondition `countedBigArgumentsAt_dropsPre` at
the closed marking, the `let`s of `warmBigLetsModuleAt_bigLet` at the names of the entries
(`Closing.mem_names_of_tablesStored`), whose bodies have no `del`
(`ContractLine.checkCountedWith_delFree`), and the primitive calls of
`CalleeEntryReady.countedIntArithPrimitivesRefineAt` at the headed ghost
(`MpzGhost.mallocHeaded_route`). It holds for every program, base runtime and projection
identifiers.
-/
theorem CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base) {selection : ContractSelection}
    (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind) {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      input.IntArithTablesCallees members links base projectionIds selection intSelected
        intIds arithSelected pointers cells drops)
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
      input.contractModuleTableFunctionsInt members links selection intSelected intIds arithSelected
        pointers cells declaration.name = some function) :
    CountedDropsWarmModuleCallRefinesOn
      (countedBigArgumentsAt (members.map Input.declaration) marks)
      (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
      (IntArithRun.extend base) MpzGhost.withMalloc input.program projectionIds
      (Closing.TablesWarm members input.program.input pointers cells value)
      (members.map Input.declaration) function declaration code :=
  have sound := markedWarmModule_sound marked
  countedDropsTablesWarmOn_of
    (base := IntArithRun.extend base) MpzGhost.withMalloc_framed
    (functions := input.contractModuleTableFunctionsInt members links selection intSelected intIds
      arithSelected pointers cells)
    (fun _ => rfl) undeclared callees notExtern lines value
    (warmBigLetsModuleAt_bigLet sound.1 sound.2.1 sound.2.2.1 sound.2.2.2
      (fun d dMember body isBody =>
        ContractLine.checkCountedWith_delFree (lines d dMember body isBody))
      fun _ => mem_names_of_tablesStored)
    (countedBigArgumentsAt_dropsPre sound.2.2.1)
    (fun entry entryHeap =>
      ready.countedIntArithPrimitivesRefineAt links linked
        isScalar sliced intSliced arithSliced notExtern
        (route := MpzGhost.mallocHeaded_route entry entryHeap))
    valueTyped member isCode mapped

/--
**The members of a module with checked drops, the `Int` arithmetic of `lean.h`, ground statics and
once reads refine from big arguments at the dropped parameters, over the placed statics and the
warm cells (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions, a
base runtime `base` whose `lean_is_scalar` layer is `isScalar`, projection identifiers
`projectionIds`, the slices of the selected contracts and kinds `arithSelected`, the remainders
included (`sliced`, `arithSliced`), a selection `intSelected` of `Int.ofNat` whose slice is in
`input.program` when selected (`intSliced`), a module `members` none of whose names is a modeled
extern (`notExtern`), a table of ground statics `pointers` and a table of once cells `cells`, none
of whose names is a declaration of the module (`undeclared`): if at the headed ghost of
`MpzGhost.withMalloc entry entryHeap` of every entry world and entry heap every declaration `d` of
the module has a generated callee at `ContractLayer.extend (IntArithRun.extend base ghost) ghost` at
`projectionIds`, emitted in the context of the function section of `input`, whose lowered function
`input.contractModuleTableFunctionsInt … pointers cells` maps the name of `d` to, whose direct
context is that of an input of `members`, whose context calls no name of the tables as a standard
extern, with a body certified at `counted = true`, with the ground reads of `pointers`, the once
reads of `cells` and at `drops` over the top-half primitives with the partial applications at the
arities of the module (`callees`), every body passes `ContractLine.checkCountedWith drops excluded
checked` (`lines`) and the `let`s of the module pass `warmBigLetsModule` at the names of the tables
(`bigLets`), then for every value `value` of the generated type of each cell (`valueTyped`) every
member refines under the closed calls of the module, the contracts and the `Int` arithmetic over the
stored values of the tables, from the caller worlds where the statics are placed with the values
`value` and the cells are warm with them, from big arguments at the parameters that it drops or
passes to a call of the module (`CountedDropsWarmModuleCallRefinesAtPrims` at `IntArithRun.extend
base`, `MpzGhost.withMalloc` and `projectionIds`). At `dispatcher input.program`, `dispatcherIds`
and the `lean_is_scalar` layer of `dataRuntimeIncludes_dispatcher` that is
`CountedDropsIntArithTablesModuleCallRefines`; at the data runtime layers over `dispatcherBase` at
the generated-main projection identifiers and the layer `DataRuntimeIncludes.dataRuntime` it is
`HeaderCountedDropsIntArithTablesModuleCallRefines`.

It is `CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked` at the marks
`memberMarks` and no marked name (`markedWarmModule_memberMarks`,
`countedBigArgumentsAt_memberMarks`). It holds for every program, base runtime and projection
identifiers.
-/
theorem CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base) {selection : ContractSelection}
    (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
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
                (IntArithRun.extend base
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctionsInt members links selection intSelected intIds
                  arithSelected pointers cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend
                  (IntArithRun.extend base
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed) projectionIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctionsInt members links selection intSelected intIds
                  arithSelected pointers cells)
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
      input.contractModuleTableFunctionsInt members links selection intSelected intIds arithSelected
        pointers cells declaration.name = some function) :
    CountedDropsWarmModuleCallRefinesAtPrims
      (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
      (IntArithRun.extend base) MpzGhost.withMalloc input.program projectionIds
      (Closing.TablesWarm members input.program.input pointers cells value)
      (members.map Input.declaration) function declaration code := by
  have claim := ready.countedMarkedIntArithTablesModuleCallRefines_linked links linked isScalar
    sliced intSliced arithSliced undeclared callees notExtern lines (names := [])
    (marks := memberMarks _) ((markedWarmModule_memberMarks _ _).trans bigLets) value valueTyped
    member isCode mapped
  rw [countedBigArgumentsAt_memberMarks] at claim
  exact claim

end Closing.Input

end CertiLean.EndToEnd
