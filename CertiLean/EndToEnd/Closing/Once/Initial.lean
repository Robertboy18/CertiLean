/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing
public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.EndToEnd.Closing.Once.Cold
public import CertiLean.Simulation.Concrete.HeapImage

/-!
# The cold claim of a body that reads once cells, at the initial memory of the program

`OnceColdCallRefines` (EndToEnd/Closing/Once/Cold.lean) is the claim of a body that reads once cells
from every caller world whose cells are cold or warm (`OnceStatics.ColdOrWarm`). At the initial
memory of a program every once cell is cold: both words of each cell load 0
(`OnceStatics.coldOrWarm_initialMemory`). This module instantiates the claim there:

* `Closing.Input.onceInitialWorld`: for every certify input and its initial memory
  (`Closing.Input.initialMemory_exists` gives one), with the blocks of all global symbols as the
  reserved set, the initial source state with no object is related to the memory in the world
  `BlockAllocation.entry` of that memory, and every table of once cells that passes the kernel's
  check `OnceStatics.cellsDefinedCheck` on the lowered definitions, at a chunk of each cell at
  least as wide as the slot chunk of its stored value, is cold or warm with every source cell
  empty, in every world;
* `OnceInitialWith program table claim`: the claim `claim` at the initial memory of `program`,
  where the table `table` is cold or warm with every source cell empty, at valid reserved blocks
  that hold every global symbol; `OnceInitialWith.of_cellsDefinedCheck` gives it for every certify
  input and every claim that holds, when the table passes the check;
* `OnceInitialRefines program statics function declaration code`: `OnceInitialWith` at the claim
  `OnceColdCallRefines`, the analog of `GroundInitialRefines` (EndToEnd/Closing/Ground.lean) for
  once cells;
* `OnceColdCallRefines.initial`: `OnceColdCallRefines` and the check give `OnceInitialRefines`, for
  every certify input.
* `OnceColdCallRefines.initial_of_reads`: the same at the scalar once reads at the head of a body
  (`Closing.Input.ScalarColdRead`), at the chunks of their kinds
  (`Closing.Input.ScalarColdRead.slotChunk`), each the slot chunk of the value of its read
  (`Closing.Input.ScalarColdRead.slotChunk_eq_of_mem`).

The concrete instance is `coldChar_initial` in `tests/CertiLeanTest/Certify/OnceInit.lean`: the
claim of a real Lean definition from the initial memory of its program, with no premise left.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- **The entry state of the once claims at the initial memory `memory` of a certify input.** The
initial source state with no object is related to `memory` in the world `BlockAllocation.entry`
at its frontier, at every table of digits, with the blocks of all global symbols as the reserved set
(`AllocationStateRelation.ofInitialSource`), and every table of once cells `statics` that passes
`OnceStatics.cellsDefinedCheck` on the lowered definitions at the chunks `chunk`, each at least
as wide as the slot chunk of the stored value of its cell (`fits`), is cold or warm with every
source cell empty, in every world (`OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck`). -/
theorem onceInitialWorld (input : Input) {memory : Memory.State}
    (initialized : Global.initialMemory input.program.input = some memory) :
    (∀ digits, AllocationStateRelation dispatcherIds
        (fun block => ∃ identifier,
          (Global.ofProgram input.program.input).findSymbol identifier = some block)
        (BlockAllocation.entry memory.nextBlock digits)
        (GroundStatics.initialSource 0 fun _ => "") memory) ∧
      ∀ {statics : OnceStatics} {chunk : Lean.Name → Clight.MemoryChunk}
        (allocation : BlockAllocation),
        (∀ entry ∈ statics.cells, Memory.chunkSize (OnceStatics.slotChunk (statics.value entry.1)) ≤
          Memory.chunkSize (chunk entry.1)) →
        OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions statics.cells chunk =
          true →
        statics.ColdOrWarm input.program.input (fun _ => none)
          (fun block => ∃ identifier,
            (Global.ofProgram input.program.input).findSymbol identifier = some block)
          allocation memory :=
  ⟨fun _ => AllocationStateRelation.ofInitialSource (fun _ below => absurd below (Nat.not_lt_zero _)) rfl _,
    fun _ fits checked => OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck initialized
      input.programCertificate.definitionNamesNodup (fun identifier _ found => ⟨identifier, found⟩)
      fits (fun _ _ found final => input.lowered_mem found (.inl final)) checked⟩

namespace ScalarColdRead

variable {input : Input}

/-- The chunk of the slot of the closed term `name` at the scalar once reads `reads`: the chunk of
the kind of the first read of `name` (`ScalarOnceKind.chunk`), `int64` at a name that no read
reads. -/
def slotChunk : List (ScalarColdRead input) → Lean.Name → Clight.MemoryChunk
  | [], _ => .int64
  | read :: reads, name => if read.name = name then read.kind.chunk else slotChunk reads name

/-- At a value map whose value at each read has the IR type of its `let`, the slot of each read
holds a value of the chunk `slotChunk reads` of its name
(`GeneratedValueType.slotChunk_eq_chunk`). -/
theorem slotChunk_eq_of_mem {value : Lean.Name → CertiLean.Runtime.Value} :
    ∀ {reads : List (ScalarColdRead input)},
      (∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type) →
      ∀ read ∈ reads, OnceStatics.slotChunk (value read.name) = slotChunk reads read.name
  | [], _, _, member => absurd member List.not_mem_nil
  | first :: reads, typed, read, member => by
      unfold slotChunk
      split
      · next same =>
          rw [← same]
          exact (typed first List.mem_cons_self).slotChunk_eq_chunk first.surfaceEmission
      · next other =>
          cases List.mem_cons.mp member with
          | inl equal => exact absurd (congrArg ScalarColdRead.name equal).symm other
          | inr rest =>
              exact slotChunk_eq_of_mem (fun read member => typed read
                (List.mem_cons_of_mem _ member)) read rest

end ScalarColdRead

end CertiLean.EndToEnd.Closing.Input

namespace CertiLean.EndToEnd

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/--
A claim `claim` at the initial memory of the program with the once cells `table`: `program` has an
initial memory `memory` with a world `allocation` at its frontier and a reserved set of valid
blocks that holds the block of every global symbol, such that some source state is in
`AllocationStateRelation` with the world and `memory`, the table is cold or warm there with every
source cell empty, and `claim` holds.
-/
def OnceInitialWith (program : CheckedProgram) (table : OnceStatics) (claim : Prop) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (reserved : Block → Prop) (allocation : BlockAllocation),
      (∀ block, reserved block → memory.validBlock block) ∧
        (∀ identifier block,
          (Global.ofProgram program.input).findSymbol identifier = some block → reserved block) ∧
        allocation.targetNext = memory.nextBlock ∧
        (∃ state, AllocationStateRelation dispatcherIds reserved allocation state memory) ∧
        table.ColdOrWarm program.input (fun _ => none) reserved allocation memory ∧
        claim

/--
The cold claim of a body that reads the once cells `statics`, at the initial memory of the
program (`OnceInitialWith`): the Clight function `function` refines the body `code` of
`declaration` over the table from every caller world in which the table is cold or warm
(`OnceColdCallRefines`).
-/
def OnceInitialRefines (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  OnceInitialWith program statics (OnceColdCallRefines program statics function declaration code)

/-- **A claim at the initial memory.** For a certify input, every claim `claim` that holds, over
a table of once cells that passes `OnceStatics.cellsDefinedCheck` on the lowered definitions at
the chunks `chunk`, each at least as wide as the slot chunk of the stored value of its cell
(`fits`), holds at the initial memory of the program (`OnceInitialWith`), with the blocks of all
global symbols as the reserved set and the world `BlockAllocation.entry`
(`Closing.Input.onceInitialWorld`). -/
theorem OnceInitialWith.of_cellsDefinedCheck {input : Closing.Input} {table : OnceStatics}
    {chunk : Lean.Name → Clight.MemoryChunk} {claim : Prop}
    (fits : ∀ entry ∈ table.cells,
      Memory.chunkSize (OnceStatics.slotChunk (table.value entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (checked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions table.cells chunk = true)
    (holds : claim) :
    OnceInitialWith input.program table claim := by
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨relation, cold⟩ := input.onceInitialWorld initialized
  exact ⟨memory, initialized, _, BlockAllocation.entry memory.nextBlock,
    fun _ ⟨_, symbol⟩ => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup initialized symbol,
    fun identifier _ found => ⟨identifier, found⟩, rfl, ⟨_, relation _⟩, cold _ fits checked,
    holds⟩

/-- **The cold claim at the initial memory.** For a certify input, the cold claim of a body over a
table of once cells that passes `OnceStatics.cellsDefinedCheck` on the lowered definitions at the
chunks `chunk`, each at least as wide as the slot chunk of the stored value of its cell (`fits`),
holds at the initial memory of the program, with the blocks of all global symbols as the reserved
set and the world `BlockAllocation.entry` (`Closing.Input.onceInitialWorld`). -/
theorem OnceColdCallRefines.initial {input : Closing.Input} {statics : OnceStatics}
    {chunk : Lean.Name → Clight.MemoryChunk} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (fits : ∀ entry ∈ statics.cells,
      Memory.chunkSize (OnceStatics.slotChunk (statics.value entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (checked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions statics.cells chunk =
        true)
    (refines : OnceColdCallRefines input.program statics function declaration code) :
    OnceInitialRefines input.program statics function declaration code :=
  OnceInitialWith.of_cellsDefinedCheck fits checked refines

/-- **The cold claim of scalar once reads at the initial memory.** The cold claim of a body over
the once cells of the scalar once reads `reads`, at a value map whose value at each read has the
IR type of its `let` (`typed`), holds at the initial memory of the program when the cells pass
`OnceStatics.cellsDefinedCheck` at the chunks of the kinds of the reads
(`Closing.Input.ScalarColdRead.slotChunk`, `OnceColdCallRefines.initial`). -/
theorem OnceColdCallRefines.initial_of_reads {input : Closing.Input}
    {reads : List (Closing.Input.ScalarColdRead input)}
    {value : Lean.Name → CertiLean.Runtime.Value} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (typed : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (reads.map Closing.Input.ScalarColdRead.entry)
      (Closing.Input.ScalarColdRead.slotChunk reads) = true)
    (refines : OnceColdCallRefines input.program
      ⟨reads.map Closing.Input.ScalarColdRead.entry, value⟩ function declaration code) :
    OnceInitialRefines input.program ⟨reads.map Closing.Input.ScalarColdRead.entry, value⟩
      function declaration code :=
  OnceColdCallRefines.initial (fun _ member => by
      obtain ⟨read, readMember, rfl⟩ := List.mem_map.mp member
      exact Nat.le_of_eq (congrArg Memory.chunkSize
        (Closing.Input.ScalarColdRead.slotChunk_eq_of_mem typed read readMember)))
    checked refines

end CertiLean.EndToEnd
