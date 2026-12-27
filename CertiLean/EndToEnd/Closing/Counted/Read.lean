/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted
public import CertiLean.EndToEnd.Closing.Warm.Tables
public import CertiLean.Simulation.Concrete.Heap.Counted.Read

/-!
# Modules of counted bodies that read statics and once cells

The counted route (`Closing.moduleEntryCountedRefinesWith_linked`) certifies modules of bodies
with nonpersistent increments and partial applications, but without reads of statics or once
cells; the warm module route (`Closing.warmModuleCallRefines_linked_at`) certifies modules of
bodies that read them, but without counts. This module joins both, for every program, module,
premise and pair of tables:

* `Closing.WarmModuleCountedRefinesAt warm program runtime projectionIds globals stored P function
  declaration code`: in the model of the top-half primitives that answer the names with a stored
  value by the warm read, with the calls of `P` closed and the partial applications at the arities
  `globals`, every terminating run of `code` entered with typed arguments is a counted run of
  `function` from headroom `0` to headroom `0` from every caller world that satisfies `warm`.
* `Closing.warmModuleCountedRefines_linked`: the members of a module linked with header-table
  functions whose bodies are certified after reads of the tables (`CalleeBodyReadyWith … counted
  pointers cells false false`), with the tables placed and warm in every caller world of `warm`,
  refine so (compiler IR → C refinement under the premise `warm` and the counts).
* `Closing.Input.CalleeEntryReady.exists_tablesCallee`: the generated callee of a member whose body
  is certified after reads of one table of statics and one table of once cells, which its context
  calls as no standard extern (`Closing.Input.staticTableCheck`, `Closing.Input.onceCellsCheck`),
  over a function map that maps no name of the tables (`Closing.tablesUnmapped`), is a callee of
  `warmModuleCountedRefines_linked` at `Closing.TablesWarm`.
* `Closing.tablesCountedRefines_linked`: `warmModuleCountedRefines_linked` at the premise
  `Closing.TablesWarm` and the stored values `Closing.tablesStored` of the two tables.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` under the closed calls of the module `P` over the stored
values `stored`, with the partial applications at the arities `globals`, from the caller worlds
that satisfy `warm` and the counts, in the runtime interface `runtime` at the projection
identifiers `projectionIds`: in the model of the top-half primitives whose calls of the names with
a stored value return it (`Primitives.withWarmCells stored`) and whose calls of the declarations
of `P` run their bodies (`Primitives.closeCallsAt globals P`), every terminating run of `code`
entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a `CountedClightCallRunAbove warm` of
`function` from headroom `0` to headroom `0`, from `state` to `Source.Model.leave state bodyState`
with `result`, which has the generated type of the result type of `declaration`: a run from every
caller world that satisfies `warm` whose memory has `CountsReady 0`.
-/
def WarmModuleCountedRefinesAt (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (stored : Name → Option SourceValue) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
        .empty entryState code (.returned result bodyState) →
    CountedClightCallRunAbove warm (fun _ _ _ => True) program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0 arguments state
      (Source.Model.leave state bodyState) result

/--
**The members of a module of counted bodies that read statics and once cells, linked with
header-table functions, refine under its closed calls from the caller worlds of a premise with the
counts, for all programs (compiler IR → C refinement under the premise `warm`).**

Let `members` be inputs of C definitions whose programs and program certificates are those of
`input`, with distinct declaration names (`nodup`), none named by a modeled extern (`notExtern`),
`links` a list of extern names with Clight functions, each a `Header.ExternLink`, and `warm` a
premise of the caller world that passes to later worlds and to larger sets of reserved blocks
(`transport`, `mono`). Let every member have a generated callee over a checked program assembled
from the program certificate of `input` (`checkedProgramInput`), emitted in the context of the
function section, whose lowered function `moduleLinkedFunctions members links` maps the member's
name to, whose body is certified after reads of the statics `pointers` and the once cells `cells`
(`CalleeBodyReadyWith … counted pointers cells false false`, for either value of `counted`) over the
top-half primitives that answer the stored names by the warm read, with the partial applications at
the arities `globals`, and whose tables `warm` places and warms (`callees`). Let the map map no
name with a stored value (`unmapped`), every read name have its value stored (`storedPointers`,
`storedCells`) and every cell's value have the IR type of its entry (`valueTyped`). Then for every
member `member` whose declaration has the body `member.code` (`value_eq`) and whose name the map
takes to its Clight function (`lookup`), that function refines the body under the closed calls of
the module over `stored` from every caller world that satisfies `warm` with `CountsReady 0`
(`WarmModuleCountedRefinesAt`).

The primitive calls are the header-row and conversion runs of
`Header.countedCallsRefine_externLinks` under the warm reads (`CallsRefineWith.withWarmCells` at
the counted runs), from every caller world (`CountedCallsRefine.above`); a call of a stored name
returns the stored value (`Primitives.withWarmCells_call_eq`) and names no member, as the map maps
the members and no stored name. So the members make a `CountedReadModule`
(`CountedReadModule.exists_of_callees`), and the body of `member` is its counted call
(`CountedReadModule.callReturnAbove` at headroom `0`), from the caller's continuation
(`CountedClightCallReturnAt.callRunAbove`).
-/
theorem warmModuleCountedRefines_linked {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo} {stored : Name → Option SourceValue}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate program runtime projectionIds
                (members.map Input.declaration)
                ((Source.Model.prims.withWarmCells stored).withPartialApply globals)
                (moduleLinkedFunctions members links) callee counted pointers cells false false
                callee.code ∧
              ∀ reserved allocation memory, warm reserved allocation memory →
                (StaticValues.mk pointers value).PlacedAt callee.directContext program.input
                    reserved allocation memory ∧
                  (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
                    program.input reserved allocation memory)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (unmapped :
      ∀ name value, stored name = some value → moduleLinkedFunctions members links name = none)
    (storedPointers : ∀ entry ∈ pointers, stored entry.1 = some (value entry.1))
    (storedCells : ∀ entry ∈ cells, stored entry.1 = some (value entry.1))
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (guarded :
      counted = true → CertiLean.Runtime.declsGuarded true (members.map Input.declaration) = true)
    {member : Input} (mem : member ∈ members)
    (value_eq : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    WarmModuleCountedRefinesAt warm program runtime projectionIds globals stored
      (members.map Input.declaration) member.function member.declaration member.code := by
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  have storedFree :
      ∀ name stage, stored name = some stage →
        ∀ other ∈ members, other.declaration.name ≠ name := by
    intro name stage found other otherMem named
    obtain ⟨_, _, _, calleeLookup, _⟩ := callees other otherMem
    have none_eq := unmapped name stage found
    rw [← named, calleeLookup] at none_eq
    cases none_eq
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [moduleLinkedFunctions_eq_or] at callees lookup unmapped
  have primitiveRuns :
      ∀ headroom, HeadroomFits headroom →
        CountedCallsRefineAbove warm program runtime projectionIds (members.map Input.declaration)
          (fun name => (moduleFunctions members name).or (links.lookup name)) headroom
          ((Source.Model.prims.withWarmCells stored).withPartialApply globals).call := by
    intro headroom _
    have refines :
        CountedCallsRefine program runtime projectionIds (members.map Input.declaration)
          (fun name => (moduleFunctions members name).or (links.lookup name)) headroom
          Source.Model.prims.call :=
      Header.countedCallsRefine_externLinks input.programCertificate program checkedProgramInput
        header runtime projectionIds linked undeclared (fun _ _ _ _ _ call => call)
        fun _ _ _ _ _ primitive =>
          moduleFunctions_eq_none_of_mem_primNames notExtern
            (Source.Model.Prim.mem_primNames primitive)
    have warmRefines :
        CountedCallsRefine program runtime projectionIds (members.map Input.declaration)
          (fun name => (moduleFunctions members name).or (links.lookup name)) headroom
          (Source.Model.prims.withWarmCells stored).call :=
      CallsRefineWith.withWarmCells
        (run := fun _ function resultTyped arguments state finalState result =>
          CountedClightCallRun program runtime projectionIds function resultTyped headroom
            headroom arguments state finalState result)
        refines unmapped
    exact warmRefines.above
  have outside :
      ∀ name arguments state finalState result,
        ((Source.Model.prims.withWarmCells stored).withPartialApply globals).call name arguments
            state finalState result →
          ∀ d ∈ members.map Input.declaration, d.name ≠ name := by
    intro name arguments state finalState result call d declarationMem named
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    cases found : stored name with
    | some stage => exact storedFree name stage found other otherMem named
    | none =>
        have primitive : Source.Model.prims.call name arguments state finalState result := by
          rw [← CertiLean.Runtime.Primitives.withWarmCells_call_other found]
          exact call
        exact notExtern other otherMem (named ▸ Source.Model.Prim.mem_primNames primitive)
  obtain ⟨_, module⟩ :=
    CountedReadModule.exists_of_callees (certified := input.programCertificate)
      (primitives := (Source.Model.prims.withWarmCells stored).withPartialApply globals)
      (functions := fun name => (moduleFunctions members name).or (links.lookup name))
      (above := warm) (counted := counted) checkedProgramInput
      (fun d declarationMem => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
        exact callees other otherMem)
      (by rw [List.map_map]; exact nodup) outside primitiveRuns transport mono valueTyped
      (fun entry entryMem {_ _ _ _} call =>
        CertiLean.Runtime.Primitives.withWarmCells_call_eq (primitives := Source.Model.prims)
          (storedPointers entry entryMem) call)
      (fun entry entryMem {_ _ _ _} call =>
        CertiLean.Runtime.Primitives.withWarmCells_call_eq (primitives := Source.Model.prims)
          (storedCells entry entryMem) call)
      (fun d declarationMem => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
        exact ⟨fun entry entryMem named =>
            storedFree _ _ (storedPointers entry entryMem) other otherMem named.symm,
          fun entry entryMem named =>
            storedFree _ _ (storedCells entry entryMem) other otherMem named.symm⟩)
      (fun _ => (Source.Model.prims_keepsCounted.withWarmCells stored).withPartialApply globals)
      (fun allowed => CertiLean.Runtime.setsGuarded_of_declsGuarded (guarded allowed))
  intro arguments state entryState result bodyState typed bound execution
  obtain ⟨callee, declaration_eq, baseContext_eq, calleeLookup, bodyReady, tables⟩ :=
    callees member mem
  have code_eq : callee.code = member.code := by
    have calleeValue := callee.value
    rw [declaration_eq, value_eq] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  rw [lookup] at calleeLookup
  rw [Option.some.inj calleeLookup, ← declaration_eq]
  rw [← declaration_eq] at typed bound
  rw [← code_eq] at execution
  exact (module.callReturnAbove (DeclaredNonvoid.of_outside outside) baseContext_eq bodyReady
    (fun allowed => by
      rw [code_eq]
      exact CertiLean.Runtime.setsGuarded_of_declsGuarded (guarded allowed) _
        (List.mem_map_of_mem mem) _ value_eq)
    tables (show 1 + 0 < 2 ^ 31 by decide) (fun _ => rfl) typed bound execution).callRunAbove
    fun _ _ _ holds valid => ⟨holds, valid⟩


namespace Input

variable {input : Input}

/--
**The callee of a member that reads the two tables, for all programs.** For an input whose
`CalleeEntryReady` holds, among the inputs `members` (`mem`), with the facts `body` of its body, a
function map `functions` that maps its name to its Clight function (`lookup`) and no name of the
table of statics `pointers` and of the table of once cells `cells` (`unmapped`), a body certified
after reads of the two tables over the generated callee `ready.callee body` (`bodyReady`, at either
value of `counted`), whose context calls no name of the tables as a standard extern
(`staticChecked`, `cellsChecked`): for every map `value`, that callee is a generated callee of its
declaration, emitted in the context of the function section, whose lowered function `functions`
maps its name to, whose body is certified over the primitives that answer the names with a stored
value by the warm read (`CalleeBodyReadyWith.withWarmCells` at `tablesStored pointers cells
value`), and whose tables every caller world of `TablesWarm members` places and warms.
-/
theorem CalleeEntryReady.exists_tablesCallee (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {members : List Input} (mem : input ∈ members)
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function} {counted : Bool}
    (lookup : functions input.declaration.name = some input.function)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (unmapped : tablesUnmapped functions pointers cells = true)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds P primitives functions
        (ready.callee body input.program (dispatcher input.program))
        counted pointers cells false false input.code)
    (value : Name → SourceValue) :
    ∃ callee : GeneratedCallee input.program (dispatcher input.program),
      callee.declaration = input.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        functions input.declaration.name = some callee.lowered.function ∧
        CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
            dispatcherIds P (primitives.withWarmCells (tablesStored pointers cells value))
            functions callee counted pointers cells false false callee.code ∧
          ∀ reserved allocation memory,
            TablesWarm members input.program.input pointers cells value reserved allocation
                memory →
              (StaticValues.mk pointers value).PlacedAt callee.directContext input.program.input
                  reserved allocation memory ∧
                (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
                  input.program.input reserved allocation memory :=
  have staticExterns := (of_staticTableCheck staticChecked).2
  have cellExterns := (of_onceCellsCheck cellsChecked).2
  ⟨ready.callee body input.program (dispatcher input.program), rfl, rfl, lookup,
    CalleeBodyReadyWith.withWarmCells
      (fun name info cName found required => by
        rcases exists_mem_of_tablesStored found with ⟨entry, member, rfl⟩ | ⟨entry, member, rfl⟩
        · exact staticExterns entry member info cName required
        · exact cellExterns entry member info cName required)
      (fun _ found => by
        obtain ⟨stored, found⟩ := Option.isSome_iff_exists.mp found
        exact of_tablesUnmapped unmapped found)
      bodyReady,
    fun _ _ _ holds => ⟨holds.1 input mem, holds.2⟩⟩

end Input

/--
**The members of a module of counted bodies that read one table of statics and once cells, linked
with header-table functions, refine under its closed calls from the caller worlds where the tables
are placed and warm, for all programs (compiler IR → C refinement under `TablesWarm` and the counts).**

`warmModuleCountedRefines_linked` at the premise `TablesWarm members program.input pointers cells
value` (which passes to later worlds and to larger sets of reserved blocks, `tablesWarm_transport`,
`tablesWarm_mono`) and the stored values `tablesStored pointers cells value` (the value of every
entry, `tablesStored_of_static`, `tablesStored_of_cell`), when every member has a callee of that
theorem at them (`callees`, for instance `Input.CalleeEntryReady.exists_tablesCallee`) and the
function map maps no name of the tables by a Boolean check (`unmapped`, `of_tablesUnmapped`).
-/
theorem tablesCountedRefines_linked {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} (value : Name → SourceValue)
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate program runtime projectionIds
                (members.map Input.declaration)
                ((Source.Model.prims.withWarmCells
                    (tablesStored pointers cells value)).withPartialApply globals)
                (moduleLinkedFunctions members links) callee counted pointers cells false false
                callee.code ∧
              ∀ reserved allocation memory,
                TablesWarm members program.input pointers cells value reserved allocation memory →
                  (StaticValues.mk pointers value).PlacedAt callee.directContext program.input
                      reserved allocation memory ∧
                    (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
                      program.input reserved allocation memory)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (unmapped : tablesUnmapped (moduleLinkedFunctions members links) pointers cells = true)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (guarded :
      counted = true → CertiLean.Runtime.declsGuarded true (members.map Input.declaration) = true)
    {member : Input} (mem : member ∈ members)
    (value_eq : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    WarmModuleCountedRefinesAt (TablesWarm members program.input pointers cells value) program
      runtime projectionIds globals (tablesStored pointers cells value)
      (members.map Input.declaration) member.function member.declaration member.code :=
  warmModuleCountedRefines_linked checkedProgramInput links linked
    (tablesWarm_transport members _ pointers cells value)
    (tablesWarm_mono members _ pointers cells value) callees notExtern nodup
    (fun _ _ found => of_tablesUnmapped unmapped found)
    (fun _ entryMem => tablesStored_of_static entryMem)
    (fun _ entryMem => tablesStored_of_cell entryMem) valueTyped guarded mem value_eq lookup

end CertiLean.EndToEnd.Closing
