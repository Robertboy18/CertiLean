/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.StaticReached
public import CertiLean.EndToEnd.Closing.Warm.CellInitial

/-!
# The warm tables at a memory reached from an initial world with statics

The counted warm claims at reached memories (`EndToEnd/Closing/Warm/StaticReached.lean`) run a
function from every memory reached from an initial world with statics (`ClosureStaticReached`)
that meets a caller premise, such as the warm tables `Closing.TablesWarm`. This module gives such
a memory: the stores of the values of the once cells into their slots and of the state 1 into
their cells, at the initial memory (`Closing.Input.cellStores`), are a step of
`ClosureStaticReached` at the pointer blocks of the statics and the slot and cell blocks
(`Closing.groundCellReserved`), and at the stored memory the tables are warm:

* `Closing.Input.cellStaticReached`: for every certify input, table of ground statics that
  passes the kernel's checks, members whose direct contexts give each name of the table only
  functions at an object type, and table of once cells that passes the checks of
  `Closing.WarmModuleCallRefinesAt.cellInitialRuns`, there is a world and a memory reached from
  the initial world with statics at every code map where `Closing.TablesWarm` holds.

So the caller premise `Closing.TablesWarm` of the counted warm claims holds at a reached memory
for every such program; it is no premise that only an empty table of cells meets.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **The warm tables at a reached memory.** For the table `pointers` of the names `names` with
their LP64 Clight identifiers that passes the kernel's checks `Closing.Input.groundReadCheck` and
`Closing.Input.groundValueCheck`, members whose direct contexts give each name of the table only
functions at an object type (`objectsChecked`), and a table of once cells `cells` that passes
`OnceStatics.cellsDefinedCheck` at chunks `chunk` at least as wide as the slot chunks of the
values `cellValue` (`fits`), whose slot and cell identifiers are pairwise distinct (`distinct`)
and apart from the statics (`apartChecked`), and whose values have words in every world that read
back at their slot chunk (`targets`): there are addresses of the statics, a world and objects
where every cell has its own value (`groundCellValue`), and a memory reached at every code map
from the initial world with statics by the stores of the cells (`ClosureStaticReached.store`
after `ClosureStaticReached.initial`) at the pointer blocks of the statics and the slot and cell
blocks (`groundCellReserved`), at which the tables are warm (`Closing.TablesWarm`). For every
certify input and every table of statics and cells that passes the checks. -/
theorem Input.cellStaticReached {input : Input} {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    {members : List Input} (objectsChecked : Input.tableObjectsCheck members pointers = true)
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
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target) :
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject) (memory : Memory.State),
      (∀ entry ∈ cells, groundCellValue pointers address cellValue entry.1 = cellValue entry.1) ∧
        (∀ code, ClosureStaticReached input.program code
          (groundCellReserved input.program.input pointers address cells) allocation
          (GroundStatics.initialSourceOf allocation.sourceNext objects) memory) ∧
        TablesWarm members input.program.input pointers cells
          (groundCellValue pointers address cellValue)
          (groundCellReserved input.program.input pointers address cells) allocation memory := by
  subst table
  obtain ⟨memory, initialized, address, allocation, objects, world, cellValueEq, objectNotCell,
    cellsValid, warmMemory, warmNext, agrees, warm, placed⟩ :=
    Input.cellStores rfl read checked fits cellsChecked distinct apartChecked targets
  refine ⟨address, allocation, objects, warmMemory, cellValueEq, fun code => ?_,
    fun member memberIn => placed.placedAt (Input.of_tableObjectsCheck objectsChecked member
      memberIn), warm⟩
  refine .store (ClosureStaticReached.initial initialized world fun block inside => ?_) warmNext
    fun block outside => agrees block fun cell => outside (Or.inr cell)
  refine inside.imp_right fun cell => ⟨cellsValid block cell, fun source below same => ?_⟩
  exact objectNotCell source below (same ▸ cell)

end CertiLean.EndToEnd.Closing
