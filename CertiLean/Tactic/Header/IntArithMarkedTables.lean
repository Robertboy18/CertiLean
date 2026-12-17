/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.MarkedWarm
import CertiLean.Tactic.Header.IntArithDropsTables

/-!
# The contract module route with the `Int` arithmetic and both tables, at marked call positions

The contract module route with checked drops, the `Int` arithmetic of `lean.h` and both tables
(`CertiLean.Tactic.Header.IntArithDropsTables`) asks every `let` of the module to evaluate to a
big number at the locals that a body drops or passes to a call of the module
(`warmBigLetsModule`), so every argument of a member must be a big number. This file gives the
same claim at a marking of the call positions (`CertiLean.Runtime.Contract.MarkedWarm`): only the
arguments at the parameters that a body drops or passes to a call at a marked position must be big
numbers, and a body may drop the result of a call of a member whose results are big numbers.

* `EndToEnd.CountedMarkedIntArithTablesModuleCallRefines` and
  `EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines`: the claims at `dispatcher program`
  and at the inline-closure header;
* `Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked`: every
  member of a module that passes `markedWarmModule` at the names of the tables refines from the
  calls of `countedBigArgumentsAt`, at every base runtime with a `lean_is_scalar` layer and all
  projection identifiers. It holds for every program.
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

/-- `CountedDropsIntArithTablesModuleCallRefines` from the calls of `countedBigArgumentsAt P marks`
(`CountedDropsWarmModuleCallRefinesOn`): the arguments are big numbers at the parameters that the
body of the declaration of `P` named `declaration.name` drops or passes to a call at a position
that `marks` gives; every other argument is any value. -/
def CountedMarkedIntArithTablesModuleCallRefines (marks : Name → Option (List Nat))
    (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesOn (countedBigArgumentsAt P marks)
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (IntArithRun.extend (dispatcher program)) MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

/-- `HeaderCountedDropsIntArithTablesModuleCallRefines` from the calls of
`countedBigArgumentsAt P marks`: the same as `CountedMarkedIntArithTablesModuleCallRefines` at the
inline-closure header, the base runtime `IntArithRun.extend` of the data runtime layers over
`dispatcherBase` at the generated-main projection identifiers. -/
def HeaderCountedMarkedIntArithTablesModuleCallRefines (marks : Name → Option (List Nat))
    (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesOn (countedBigArgumentsAt P marks)
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (IntArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    MpzGhost.withMalloc program Program.GeneratedMainInlineHeader.identifiers.projection
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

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
warm cells (claim level 1 under the contract scope and the contracts of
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

end Closing.Input

end CertiLean.EndToEnd
