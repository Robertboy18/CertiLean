/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceInitReadLet
import CertiLean.EndToEnd.Closing.OnceInitial

/-!
# Initializer runs with a chosen final fact

`OnceInitReadsRefines` asks of an initializer that reads once cells that the cells are cold or
warm after its run. The claim of a function body (`OnceColdCallRefinesAt`) states nothing on the
cells after the call: its simulation keeps the blocks of a fixed root frame, and a cell written by
a read leaves them. `OnceInitRunsWith` (in `CertiLean.EndToEnd.Closing.OnceInitReads`) is the
premise with that final fact a parameter `after`.

* `OnceInitRunsWith.of_callRefinesAt`: an initializer that is the generated function of a
  declaration without parameters whose claim `OnceColdCallRefinesAt` holds at depth `depth`, and
  whose body returns `value` from every source state without changing it, meets
  `OnceInitRunsWith` at depth `depth` with no final fact.
* `OnceInitRunsWith.of_initRefines`: an initializer meeting `OnceInitRefines` meets
  `OnceInitRunsWith` at depth 0 on a table with no cell;
* `OnceInitialRefinesAt` and `OnceColdCallRefinesAt.initial`: the claim at depth `depth` at the
  initial memory of the program, where every once cell is cold;
* `Closing.Input.CalleeEntryReady.onceInitRuns`: the premise one depth up, for the function of a
  declaration whose body starts with scalar once reads whose initializers meet `OnceInitRunsWith`
  at depth `depth`;
* `Closing.Input.CalleeEntryReady.onceInitialRefinesAt`: the claim of such a function one depth up
  at the initial memory of the program.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- **The initializer from the claim of its body.** An initializer `initFunction` without
parameters that is the generated function of a declaration `declaration` without parameters,
whose claim `OnceColdCallRefinesAt program depth statics table` holds on its body `code`, and
whose body returns `value` from every source state, leaving the state as it was
(`Source.Model.leave`), meets `OnceInitRunsWith program depth table` with no final fact: its call
from every world in which `table` is cold or warm is the call of the claim at no argument. -/
theorem OnceInitRunsWith.of_callRefinesAt {program : CheckedProgram} {depth : Nat}
    {statics table : OnceStatics} {initFunction : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {value : CertiLean.Runtime.Value}
    (parameters : initFunction.parameters = [])
    (noParams : declaration.params.toList = [])
    (refines : OnceColdCallRefinesAt program depth statics table initFunction declaration code)
    (run : ∀ state, ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty (Source.Model.enter state) code (.returned value bodyState) ∧
      Source.Model.leave state bodyState = state) :
    OnceInitRunsWith program depth table (fun _ _ _ => True) initFunction value := by
  refine ⟨parameters, fun state reserved allocation memory cells caller callerLocals callerTemps
    continuation temporary related valid coldOrWarm filled => ?_⟩
  obtain ⟨bodyState, execution, left⟩ := run state
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, valueRelated, -⟩ :=
    refines [] state (Source.Model.enter state) value bodyState (by rw [noParams]; exact .nil)
      (by rw [noParams]; rfl) execution reserved allocation memory cells [] caller callerLocals
      callerTemps continuation temporary related valid coldOrWarm filled .nil
      (by rw [parameters]; exact .nil)
  rw [left] at finalRelated
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, trivial, valueRelated⟩


/-- The cold claim at depth `depth` of a body that reads the once cells `statics`, from caller
worlds in which the table `table` is cold or warm, at the initial memory of the program: the
statement of `OnceInitialRefines` with `table` cold or warm at the initial memory and
`OnceColdCallRefinesAt program depth statics table` in place of `OnceColdCallRefines`. -/
def OnceInitialRefinesAt (program : CheckedProgram) (depth : Nat) (statics table : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (reserved : Block → Prop) (allocation : BlockAllocation),
      (∀ block, reserved block → memory.validBlock block) ∧
        allocation.targetNext = memory.nextBlock ∧
        (∃ state, AllocationStateRelation dispatcherIds reserved allocation state memory) ∧
        table.ColdOrWarm program.input (fun _ => none) reserved allocation memory ∧
        OnceColdCallRefinesAt program depth statics table function declaration code

/-- At depth 1 over the table of the reads, `OnceInitialRefinesAt` is `OnceInitialRefines`. -/
theorem onceInitialRefinesAt_one {program : CheckedProgram} {statics : OnceStatics}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure} :
    OnceInitialRefinesAt program 1 statics statics function declaration code =
      OnceInitialRefines program statics function declaration code := rfl

/-- **The cold claim at depth `depth` at the initial memory.** For a certify input, the claim
`OnceColdCallRefinesAt program depth statics table` holds at the initial memory of the program
when the table `table` of the caller worlds passes `OnceStatics.cellsDefinedCheck` on the lowered
definitions at the chunks `chunk`, each at least as wide as the slot chunk of the stored value of
its cell (`fits`), with the blocks of all global symbols as the reserved set and the world
`BlockAllocation.entry` (`Closing.Input.onceInitialWorld`). -/
theorem OnceColdCallRefinesAt.initial {input : Closing.Input} {depth : Nat}
    {statics table : OnceStatics} {chunk : Lean.Name → Clight.MemoryChunk}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (fits : ∀ entry ∈ table.cells,
      Memory.chunkSize (OnceStatics.slotChunk (table.value entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (checked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions table.cells chunk = true)
    (refines : OnceColdCallRefinesAt input.program depth statics table function declaration code) :
    OnceInitialRefinesAt input.program depth statics table function declaration code := by
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨relation, cold⟩ := input.onceInitialWorld initialized
  exact ⟨memory, initialized, _, BlockAllocation.entry memory.nextBlock,
    fun _ ⟨_, symbol⟩ => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup initialized symbol,
    rfl, ⟨_, relation⟩, cold _ fits checked, refines⟩

/-- **Depth 0, no final fact.** The premise `OnceInitRefines` of an initializer meets
`OnceInitRunsWith` at depth 0 with no final fact for a table with no cell
(`OnceInitReadsRefines.of_initRefines`). -/
theorem OnceInitRunsWith.of_initRefines {program : CheckedProgram} {inner : OnceStatics}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (empty : inner.cells = []) (initRefines : OnceInitRefines program initFunction value) :
    OnceInitRunsWith program 0 inner (fun _ _ _ => True) initFunction value :=
  (OnceInitReadsRefines.of_initRefines empty initRefines).runsWith.mono fun _ _ _ _ => trivial

namespace Closing.Input

variable {input : Input}

/-- **The initializer premise one depth up.** The function of a declaration without parameters
whose body starts with scalar once reads of distinct cells, the initializer of each read `read`
meeting `OnceInitRunsWith` at depth `depth` on the cells `inner read` with no final fact, and
whose body returns `result` from every source state without changing it, meets
`OnceInitRunsWith` at depth `depth + 1` on the table of the reads followed by the cells of their
initializers, with no final fact: `CalleeEntryReady.onceInitRunsCallRefines` and
`OnceInitRunsWith.of_callRefinesAt`. -/
theorem CalleeEntryReady.onceInitRuns (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    {reads : List (ScalarColdRead input)} {next : Code .impure}
    (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = ScalarColdRead.chain reads next)
    (apart : reads.Pairwise (ScalarColdRead.ApartWith inner))
    (ownApart : ∀ read ∈ reads, ∀ entry ∈ inner read, ScalarColdRead.EntriesApart read.entry entry)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initReads :
      ∀ read ∈ reads,
        OnceInitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)
          read.initFunction (value read.name))
    (parameters : input.function.parameters = [])
    (noParams : input.declaration.params.toList = [])
    {result : SourceValue}
    (run : ∀ state, ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells
            (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
            [input.declaration]))
        .empty (Source.Model.enter state) input.code (.returned result bodyState) ∧
      Source.Model.leave state bodyState = state) :
    OnceInitRunsWith input.program (depth + 1)
      ⟨reads.map ScalarColdRead.entry ++ reads.flatMap inner, value⟩ (fun _ _ _ => True)
      input.function result :=
  OnceInitRunsWith.of_callRefinesAt parameters noParams
    (ready.onceInitRunsCallRefines body links linked inner shape apart ownApart unlinked bodyReady
      value valueTyped initReads)
    run

/-- **The cold claim one depth up at the initial memory.** The claim of
`CalleeEntryReady.onceInitRunsCallRefines` at depth `depth + 1`, at the initial memory of the
program (`OnceColdCallRefinesAt.initial`), when the cells of the reads followed by the cells of
their initializers pass `OnceStatics.cellsDefinedCheck` at the chunks `chunk`, each at least as wide
as the slot chunk of the stored value of its cell (`fits`). -/
theorem CalleeEntryReady.onceInitialRefinesAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    {reads : List (ScalarColdRead input)} {next : Code .impure}
    (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = ScalarColdRead.chain reads next)
    (apart : reads.Pairwise (ScalarColdRead.ApartWith inner))
    (ownApart : ∀ read ∈ reads, ∀ entry ∈ inner read, ScalarColdRead.EntriesApart read.entry entry)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initReads :
      ∀ read ∈ reads,
        OnceInitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)
          read.initFunction (value read.name))
    {chunk : Lean.Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ reads.map ScalarColdRead.entry ++ reads.flatMap inner,
      Memory.chunkSize (OnceStatics.slotChunk (value entry.1)) ≤ Memory.chunkSize (chunk entry.1))
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (reads.map ScalarColdRead.entry ++ reads.flatMap inner) chunk = true) :
    OnceInitialRefinesAt input.program (depth + 1) ⟨reads.map ScalarColdRead.entry, value⟩
      ⟨reads.map ScalarColdRead.entry ++ reads.flatMap inner, value⟩ input.function
      input.declaration input.code :=
  OnceColdCallRefinesAt.initial fits checked
    (ready.onceInitRunsCallRefines body links linked inner shape apart ownApart unlinked bodyReady
      value valueTyped initReads)

end Closing.Input

end CertiLean.EndToEnd
