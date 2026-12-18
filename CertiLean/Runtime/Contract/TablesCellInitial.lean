/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.TablesInitial
import CertiLean.EndToEnd.Closing.CountedInitial
import CertiLean.EndToEnd.Closing.WarmCellInitial

/-!
# The contract module route with ground statics and once cells, at the initial memory

`ContractTablesModuleCallRefines.tablesValueInitialRuns` (Runtime/Contract/TablesInitial.lean)
discharges the caller premises of the contract module route at the world of the initial memory
whose objects are the string and constructor objects of the ground statics, when the module reads
no once cell. This file does the same for a module that reads once cells too, at the memory of
`Closing.Input.cellsInitialWorld` (Closing/WarmCellInitial.lean): the initial memory with the
value of each cell stored into its slot and the state 1 into its cell, where the cells are warm,
the statics stay placed at the values of the cells, the world stays related to its source state
and every reserved block (`Closing.groundCellReserved`) is valid. The ghost `MpzGhost.withWord` of
that world and its heap ties it there (`MpzGhost.withWord_ties`).

* `ContractWarmCellInitialRunsOver`, `ContractTablesCellInitialRuns`: the run from the world of
  the initial memory with the values of the cells stored, from the source state of the objects of
  the statics, over a base runtime of every ghost and over `dispatcher program`.
* `ContractWarmModuleCallRefinesOver.cellInitialRuns`: the kernel's checks of the statics and the
  cells and the claim `ContractWarmModuleCallRefinesOver false base` at the tables at every map of
  values of the types of the cells give `ContractWarmCellInitialRunsOver`;
  `ContractTablesModuleCallRefines.cellInitialRuns` is its instance at `dispatcher program`.
* `ContractOnceModuleCallRefinesOver.tables`: the claim of the contract route with once reads is
  the claim with ground statics and once reads at the empty table of statics.
* `ContractOnceModuleCallRefinesOver.cellInitialRuns`: so it gives `ContractWarmCellInitialRunsOver`
  at the empty table of statics from the checks of the cells alone.

## Scope

Every program, every module, every table of ground statics, every table of once cells whose
values have words in every world, and every body: the theorems are not about one example. They
state a call from one world, not the startup of the whole program: no theorem here identifies
the memory with the cells stored with a run of the program's initializers.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The run of a member of a module of the contract route over the base runtime `base` of every ghost
that reads ground statics and once cells, at the initial memory of the program with the values of
the cells stored: `program` has an
initial memory `memory`; for some source addresses `address` of the names of `pointers`, world
`allocation` and objects `objects` the facts of the world of the initial memory with these objects
hold (`GroundValueInitialWorld`); and some memory `warmMemory` with the frontier of `memory`, which
agrees with it at every block that is no slot or cell block of the table (`OnceStatics.CellBlock`)
and where the table of cells with the values `cellValue` is warm (`OnceStatics.Warm`), is a memory
from which the Clight function `function` runs the body `code` of `declaration` with the
contracts over the stored values of both tables (`Closing.groundCellValue`) and the closed calls
of the module `P`, with the pointer blocks of the statics and the slot and cell blocks of the
cells as the reserved set (`Closing.groundCellReserved`), from the world `allocation` and the
source state `GroundStatics.initialSourceOf` of the objects (`ContractTablesCallRefinesFromOver`):
no premise about the caller world is left.
-/
def ContractWarmCellInitialRunsOver (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (cellValue : Name → SourceValue) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects ∧
        ∃ warmMemory : Memory.State, warmMemory.nextBlock = memory.nextBlock ∧
          (∀ block, ¬ OnceStatics.CellBlock program.input
              (cells.map fun entry => (entry.1, entry.2.2)) block →
            memory.AgreesAt warmMemory block) ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2))
              (Closing.groundCellValue pointers address cellValue)).Warm program.input
            (Closing.groundCellReserved program.input pointers address cells) allocation
            warmMemory ∧
          ContractTablesCallRefinesFromOver base program pointers cells
            (Closing.groundCellValue pointers address cellValue)
            (Closing.groundCellReserved program.input pointers address cells) allocation
            warmMemory (GroundStatics.initialSourceOf allocation.sourceNext objects) P function
            declaration code

/-- `ContractWarmCellInitialRunsOver` at the base runtime `dispatcher program` of every ghost: the
run of a member of a module of the contract route with ground statics and once cells
(`ContractTablesModuleCallRefines`) from the initial memory with the values of the cells stored. -/
def ContractTablesCellInitialRuns (program : CheckedProgram)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (cellValue : Name → SourceValue) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractWarmCellInitialRunsOver (fun _ => dispatcher program) program declarations pointers
    strings cells cellValue P function declaration code

/-- **The contract module route with ground statics and once cells, at the initial memory with the
values of the cells stored.** For a base runtime `base` of every ghost, the table `pointers` of the
names `names` with their LP64 Clight identifiers that passes the kernel's checks
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck`, members whose direct contexts
give each name of the table only functions at an object type (`objectsChecked`), a table of once
cells `cells` that passes `OnceStatics.cellsDefinedCheck` at chunks `chunk` at least as wide as the
slot chunks of the values `cellValue` (`fits`), whose slot and cell identifiers are pairwise
distinct (`distinct`) and apart from the statics (`apartChecked`), whose values have words in every
world that read back at their slot chunk (`targets`) and the types of the cells (`typed`), and a
claim `ContractWarmModuleCallRefinesOver false base` at `Closing.TablesWarm` and
`Closing.tablesStored` at every map of values of the types of the cells,
`ContractWarmCellInitialRunsOver` holds: at the memory of `Closing.Input.cellsInitialWorld` the
statics are placed at the signatures of every member, the cells are warm, the world is related to
its source state, every reserved block is valid and the ghost of the world ties it. -/
theorem ContractWarmModuleCallRefinesOver.cellInitialRuns
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {pointers : List (Name × Clight.Ident)} {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {cellValue : Name → SourceValue}
    {chunk : Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ cells,
      Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (apartChecked : input.cellsApartCheck names cells = true)
    (targets : ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target)
    (typed : ∀ entry ∈ cells, GeneratedValueType (cellValue entry.1) entry.2.1)
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
      ContractWarmModuleCallRefinesOver false base input.program dispatcherIds
        (Closing.TablesWarm members input.program.input pointers cells value)
        (Closing.tablesStored pointers cells value) P function declaration code) :
    ContractWarmCellInitialRunsOver base input.program
      input.recording.internalized.declarations.toList pointers strings cells cellValue P function
      declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, world, cellValueEq, warmMemory,
    warmNext, agrees, warm, placed, warmRelation, valid⟩ :=
    Closing.Input.cellsInitialWorld table read checked fits cellsChecked distinct apartChecked
      targets
  refine ⟨memory, initialized, address, allocation, objects, world, warmMemory, warmNext, agrees,
    warm, ?_⟩
  intro arguments entryState result bodyState typedArguments bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  have tied : MpzTied (MpzGhost.withWord allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)
      allocation allocation (GroundStatics.initialSourceOf allocation.sourceNext objects)
      warmMemory :=
    And.intro (BlockAllocation.Extends.refl allocation) (MpzGhost.withWord_ties _ _ warmMemory)
  exact refines _ (fun entry member => by rw [cellValueEq entry member]; exact typed entry member)
    allocation _ arguments _ entryState result bodyState typedArguments bound execution _
    allocation warmMemory argumentValues caller callerLocals callerTemps continuation temporary
    warmRelation tied valid
    ⟨fun member memberIn => placed.placedAt
      (Closing.Input.of_tableObjectsCheck objectsChecked member memberIn), warm⟩ related casted

/-- `ContractWarmModuleCallRefinesOver.cellInitialRuns` at the base runtime `dispatcher program`:
the claim `ContractTablesModuleCallRefines` at every map of values of the types of the cells gives
`ContractTablesCellInitialRuns`. -/
theorem ContractTablesModuleCallRefines.cellInitialRuns {input : Closing.Input}
    {pointers : List (Name × Clight.Ident)} {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {cellValue : Name → SourceValue}
    {chunk : Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ cells,
      Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (apartChecked : input.cellsApartCheck names cells = true)
    (targets : ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target)
    (typed : ∀ entry ∈ cells, GeneratedValueType (cellValue entry.1) entry.2.1)
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
      ContractTablesModuleCallRefines input.program members pointers cells value P function
        declaration code) :
    ContractTablesCellInitialRuns input.program input.recording.internalized.declarations.toList
      pointers strings cells cellValue P function declaration code :=
  ContractWarmModuleCallRefinesOver.cellInitialRuns table read checked objectsChecked fits
    cellsChecked distinct apartChecked targets typed refines

/-- A claim of the contract module route with once reads (`ContractOnceModuleCallRefinesOver`) at
the table of once cells `cells` with the values `value` is the claim with ground statics and once
reads at the empty table of statics, for every count flag, base runtime, projection identifiers
and list of members: the stored values of the two tables are those of the cells, and the premise
`Closing.TablesWarm` on the caller world gives that the cells are warm. -/
theorem ContractOnceModuleCallRefinesOver.tables {counted : Bool}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ContractOnceModuleCallRefinesOver counted base program projectionIds
      (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value) P function declaration
      code) :
    ContractWarmModuleCallRefinesOver counted base program projectionIds
      (Closing.TablesWarm members program.input [] cells value)
      (Closing.tablesStored [] cells value) P function declaration code := by
  have stored : Closing.tablesStored [] cells value =
      (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).stored := by
    funext _
    rfl
  intro entry entryHeap arguments state entryState result bodyState typedArguments bound
    execution reserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary relation holds valid warm related casted
  rw [stored] at bound execution
  exact refines entry entryHeap arguments state entryState result bodyState typedArguments bound
    execution reserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary relation holds valid warm.2 related casted

/-- **The contract module route with once reads, at the initial memory with the values of the
cells stored.** `ContractWarmModuleCallRefinesOver.cellInitialRuns` at the empty table of statics,
through `ContractOnceModuleCallRefinesOver.tables`, for every base runtime `base` of every ghost
(`ContractOnceModuleCallRefines` at `dispatcher program`, `IntArithOnceModuleCallRefines` at the
`Int` arithmetic over it): the kernel's checks of the statics hold there by computation, and the
premises left are those of the cells. -/
theorem ContractOnceModuleCallRefinesOver.cellInitialRuns {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {cellValue : Name → SourceValue} {chunk : Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ cells,
      Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (targets : ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target)
    (typed : ∀ entry ∈ cells, GeneratedValueType (cellValue entry.1) entry.2.1)
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
      ContractOnceModuleCallRefinesOver false base input.program dispatcherIds
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value) P function
        declaration code) :
    ContractWarmCellInitialRunsOver base input.program
      input.recording.internalized.declarations.toList [] [] cells cellValue P function
      declaration code :=
  ContractWarmModuleCallRefinesOver.cellInitialRuns (names := []) (members := []) rfl rfl rfl rfl
    fits cellsChecked distinct (List.all_eq_true.mpr fun _ _ => rfl) targets typed
    fun value valueTyped => (refines value valueTyped).tables

/-- A contract call with any projection identifiers can use the initial-world lemmas at
`dispatcherIds`. Only the heap relation mentions them. All pointer fields are LP64 words. -/
theorem ContractOnceModuleCallRefinesOver.atDispatcherIds
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {statics : OnceStatics}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (h : ContractOnceModuleCallRefinesOver false base program ids statics P function declaration
      code) :
    ContractOnceModuleCallRefinesOver false base program dispatcherIds statics P function
      declaration code := by
  intro entry heap args state entered result final typed bound ran reserved allocation memory
    values caller locals temps k temp world good valid warm related casted
  obtain ⟨v, m, a, traces, steps, grows, keeps, world', rest⟩ :=
    h entry heap args state entered result final typed bound ran reserved allocation memory
      values caller locals temps k temp (world.withIds ids) good valid warm related casted
  exact ⟨v, m, a, traces, steps, grows, keeps, world'.withIds dispatcherIds, rest⟩

/-- The contract call from the initial world with its slots filled. Each slot value is
certified separately by a call of its initializer in the same program. -/
def ContractOnceClosedCellRuns (program : CheckedProgram) (base : MpzGhost → Runtime.Interface)
    (declarations : List (Decl .impure)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractWarmCellInitialRunsOver base program declarations [] [] cells cellValue P function
      declaration code ∧
    ∀ entry ∈ cells, ∃ init initFunction, inits.lookup entry.1 = some init ∧
      (init, .function (.internal initFunction)) ∈ program.input.definitions ∧
      OnceInitRefines program initFunction (cellValue entry.1)

end CertiLean.EndToEnd
