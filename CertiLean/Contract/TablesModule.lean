/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.OnceModule
public import CertiLean.EndToEnd.Closing.Warm.Tables

/-!
# The contract module route with ground statics and once reads

The contract module route with once reads (`ContractOnceModuleCallRefines`,
Contract/OnceModule.lean) runs the members of a module whose bodies read closed terms
through their once cells. A body that reads a ground static (a simple ground declaration that the
C file stores as a static, `StaticValues`) beside the contracts is not on it. This file states the
contract module route at one table of ground statics `pointers` and one table of once cells
`cells` for every member, from the caller worlds where the statics are placed at the direct context
of every member and the cells are warm (`Closing.TablesWarm`):

* `EndToEnd.ContractTablesModuleCallRefines`: the claim, `ContractWarmModuleCallRefinesOver false`
  at the base runtime `dispatcher program` of every ghost over the stored values of the tables
  (`Closing.tablesStored`) from the caller worlds of `Closing.TablesWarm`.
* `Closing.Input.contractModuleTableFunctions`: the function map of the contract module route
  without the names of the entries of the two tables.
* `Closing.Input.CalleeEntryReady.tablesModuleCallee`: the callee of a member certified with the
  reads of the two tables, whose context calls no name of the tables as a standard extern
  (`Closing.Input.staticTableCheck`, `Closing.Input.onceCellsCheck`).
* `Closing.Input.CalleeEntryReady.contractTablesModuleCallRefines_linked`: the claim at the runtime
  of the closed theorems `dispatcher input.program`, from
  `contractWarmModuleCallRefinesOver_of_ready` with the primitive calls of the contract module
  route (`CalleeEntryReady.contractModulePrimitivesRefineAt`).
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

/-- The claim of the contract module route with ground statics and once reads:
`ContractWarmModuleCallRefinesOver false` at the base runtime `dispatcher program` of every ghost
and `dispatcherIds`, whose runs are in `clightModel program (contractRuntime program entry
entryHeap)` over the stored values of the table of statics `pointers` and the table of once cells
`cells` with the values `value` (`Closing.tablesStored`), from the caller worlds where the statics
are placed at the direct context of every input of `members` and the cells are warm
(`Closing.TablesWarm`). -/
def ContractTablesModuleCallRefines (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractWarmModuleCallRefinesOver false (fun _ => dispatcher program) program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value)
    (Closing.tablesStored pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/-- A member of a module among the inputs `members`, certified with the ground reads of a table
`pointers` and the once reads of a table `cells`, gives the premise `callees` of
`CalleeEntryReady.contractTablesModuleCallRefines_linked` (at `drops = false`) and of
`CalleeEntryReady.countedDropsTablesModuleCallRefines_linked` at its declaration: the callee
`CalleeEntryReady.calleeWith` of the input, as in `CalleeEntryReady.onceCallee`, whose direct
context is that of an input of `members`, whose body is certified at the two tables at `counted`
and `drops` (`bodyReady`) over a function map that maps the declaration to the function of the
input (`lookup`), and whose context calls no name of the tables as a standard extern
(`Closing.Input.of_staticTableCheck`, `Closing.Input.of_onceCellsCheck`). -/
theorem CalleeEntryReady.tablesModuleCallee (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {members : List Input} (mem : input ∈ members)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {counted drops : Bool}
    (lookup : functions input.declaration.name = some input.function)
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) counted pointers
        cells false drops input.code) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      functions input.declaration.name = some callee.lowered.function ∧
      (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
      (∀ pointer ∈ pointers, ∀ info cName,
        Direct.requireFunction callee.directContext pointer.1 = .ok info →
          info.callMode ≠ .standardExtern cName) ∧
      (∀ cellEntry ∈ cells, ∀ info cName,
        Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
          info.callMode ≠ .standardExtern cName) ∧
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions callee counted pointers cells false drops callee.code :=
  ⟨ready.calleeWith body program runtime partialApplicationsReady, rfl, rfl, lookup,
    ⟨input, mem, rfl⟩, (of_staticTableCheck staticChecked).2, (of_onceCellsCheck cellsChecked).2,
    bodyReady⟩

variable (input) in
/-- `input.contractModuleCellFunctions members links selection intSelected intIds cells` at the
names other than those of the entries of the table of statics `pointers`, and none at those: the
function map of `CalleeEntryReady.contractTablesModuleCallRefines_linked`, whose members read the
two tables through `Primitives.withWarmCells`. -/
def contractModuleTableFunctions (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if pointers.any (·.1 == name) then none
    else input.contractModuleCellFunctions members links selection intSelected intIds cells name

/--
**The members of a module with ground statics and once reads refine under its closed calls and
the contracts over the placed statics and the warm cells (compiler IR → C refinement under the contract scope).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
the slices of the selected contracts, a module `members` none of whose names is a modeled extern
(`notExtern`), a table of ground statics `pointers` and a table of once cells `cells`, none of
whose names is a declaration of the module (`undeclared`, which `Closing.of_tablesApart` gives): if
at every entry world and entry heap every declaration `d` of the module has a generated callee at
`contractRuntime input.program entry entryHeap`, emitted in the context of the function section of
`input`, whose lowered function `input.contractModuleTableFunctions … pointers cells` maps the
name of `d` to, whose direct context is that of an input of `members`, whose context calls no name
of the tables as a standard extern, with a body certified with the ground reads of `pointers` and
the once reads of `cells` over the top-half primitives with the partial applications at the
arities of the module (`callees`), and every body passes `ContractLine.check excluded []`
(`lines`), then for every value `value` of the generated type of each cell (`valueTyped`) every
member refines under the closed calls of the module and the contracts over the stored values of
the tables, from the caller worlds where the statics are placed with the values `value` and the
cells are warm with them (`ContractTablesModuleCallRefines`).

`contractWarmModuleCallRefinesOver_of_ready` at the base runtime `dispatcher input.program`, whose
`lean_is_scalar` layer is `dataRuntimeIncludes_dispatcher`, at `Closing.TablesWarm`
(`Closing.tablesWarm_transport`, `Closing.tablesWarm_mono`), whose first part places the statics
at the direct context of each member and whose second warms the cells, over
`Closing.tablesStored` (`Closing.tablesStored_of_static`, `Closing.tablesStored_of_cell`), whose
names are those of the entries (`Closing.exists_mem_of_tablesStored`), and at the primitive calls
of `CalleeEntryReady.contractModulePrimitivesRefineAt`, which refine at the map without the
tables since it maps a name only where `input.contractModuleFunctions` maps it to the same
function.
-/
theorem CalleeEntryReady.contractTablesModuleCallRefines_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program (contractRuntime input.program entry entryHeap),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctions members links selection intSelected intIds
                  pointers cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (contractRuntime input.program entry entryHeap) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctions members links selection intSelected intIds
                  pointers cells)
                callee false pointers cells false false callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctions members links selection intSelected intIds pointers
        cells declaration.name = some function) :
    ContractTablesModuleCallRefines input.program members pointers cells value
      (members.map Input.declaration) function declaration code := by
  have restricts : ∀ name function,
      input.contractModuleTableFunctions members links selection intSelected intIds pointers cells
          name = some function →
        input.contractModuleFunctions members links selection intSelected intIds name =
          some function := by
    intro name function mapped
    unfold contractModuleTableFunctions contractModuleCellFunctions at mapped
    split at mapped
    · cases mapped
    · split at mapped
      · cases mapped
      · exact mapped
  have unmapped : ∀ name,
      (tablesStored pointers cells value name).isSome = true →
        input.contractModuleTableFunctions members links selection intSelected intIds pointers
          cells name = none := by
    intro name found
    rcases exists_mem_of_tablesStored found with
      ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
    · have named : (pointers.any fun other => other.1 == pointer.1) = true :=
        List.any_eq_true.mpr ⟨pointer, pointerMember, beq_self_eq_true pointer.1⟩
      simp only [contractModuleTableFunctions, named, ↓reduceIte]
    · have named : (cells.any fun other => other.1 == cellEntry.1) = true :=
        List.any_eq_true.mpr ⟨cellEntry, cellMember, beq_self_eq_true cellEntry.1⟩
      simp only [contractModuleTableFunctions, contractModuleCellFunctions, named, ↓reduceIte,
        ite_self]
  exact contractWarmModuleCallRefinesOver_of_ready (base := fun _ => dispatcher input.program)
    (program := input.program) (projectionIds := dispatcherIds)
    (P := members.map Input.declaration) (counted := false) rfl
    (tablesWarm_transport members _ pointers cells value)
    (tablesWarm_mono members _ pointers cells value) value
    (fun _ pointerMember => tablesStored_of_static pointerMember)
    (fun _ cellMember => tablesStored_of_cell cellMember)
    (fun name found d dMember => by
      rcases exists_mem_of_tablesStored found with
        ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
      · exact (undeclared d dMember).1 pointer pointerMember
      · exact (undeclared d dMember).2 cellEntry cellMember)
    unmapped (fun _ _ _ holds => holds.2)
    (fun entry entryHeap d dMember => by
      obtain ⟨callee, named, baseContext_eq, functionLookup, ⟨holder, holderMember, context_eq⟩,
        staticExterns, cellExterns, bodyReady⟩ := callees entry entryHeap d dMember
      refine ⟨callee, named, baseContext_eq, functionLookup, ?_, ?_, bodyReady⟩
      · intro name found info cName required
        rcases exists_mem_of_tablesStored found with
          ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
        · exact staticExterns pointer pointerMember info cName required
        · exact cellExterns cellEntry cellMember info cName required
      · intro _ _ _ holds
        rw [context_eq]
        exact holds.1 holder holderMember)
    lines
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    (fun entry entryHeap name arguments state finalState result typed function found =>
      ready.contractModulePrimitivesRefineAt notExtern links linked
        (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced
        (MpzGhost.withWord_framed entry entryHeap) (fun _ => ⟨entryHeap, rfl⟩) name arguments
        state finalState result typed function (restricts name function found))
    valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
