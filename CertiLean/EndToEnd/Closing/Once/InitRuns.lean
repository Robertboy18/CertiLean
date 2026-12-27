/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.InitReadLet
public import CertiLean.EndToEnd.Closing.Once.Initial

/-!
# Initializer runs with a chosen final fact

`OnceInitReadsRefines` asks of an initializer that reads once cells that the cells are cold or
warm after its run. The claim of a function body (`OnceColdCallRefinesAt`) states nothing on the
cells after the call: its simulation keeps the blocks of a fixed root frame, and a cell written by
a read leaves them. `OnceInitRunsWith` (in `CertiLean.EndToEnd.Closing.Once.InitReads`) is the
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
  at the initial memory of the program;
* `dataRuntimeIncludes_onceColdDispatcherAt`, `closureRuntimeIncludes_onceColdDispatcherAt` and
  `BodyProfile.onceColdAt`: the data and closure layers at every depth, and the profile
  `BodyProfile.onceCold` at depth `depth`, under which the body after the reads of a function one
  depth up is validated.

Both theorems one depth up keep the tables apart: the cells of the reads are pairwise distinct and
distinct from the cells their initializers read, and the cells of two initializers are distinct
(`apart`, `ownApart`). Two initializers that read the same cell, or an initializer that reads the
cell of another read of the same body, are outside them: shared initialization dependencies are
not covered. Certify applies them to every function whose head read's initializer itself starts
with a scalar once read (`f.certified.refines_initial_nested`, depth 2 for one nested cell), with
every obligation, the source run of each initializer and the distinctness of the cells included,
discharged by the kernel's check.
-/

@[expose] public section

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
worlds in which the table `table` is cold or warm, at the initial memory of the program:
`OnceInitialWith` at the table `table` and the claim
`OnceColdCallRefinesAt program depth statics table`. -/
def OnceInitialRefinesAt (program : CheckedProgram) (depth : Nat) (statics table : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  OnceInitialWith program table
    (OnceColdCallRefinesAt program depth statics table function declaration code)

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
    OnceInitialRefinesAt input.program depth statics table function declaration code :=
  OnceInitialWith.of_cellsDefinedCheck fits checked refines

/-- **Depth 0, no final fact.** The premise `OnceInitRefines` of an initializer meets
`OnceInitRunsWith` at depth 0 with no final fact for a table with no cell
(`OnceInitReadsRefines.of_initRefines`). -/
theorem OnceInitRunsWith.of_initRefines {program : CheckedProgram} {inner : OnceStatics}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (empty : inner.cells = []) (initRefines : OnceInitRefines program initFunction value) :
    OnceInitRunsWith program 0 inner (fun _ _ _ => True) initFunction value :=
  (OnceInitReadsRefines.of_initRefines empty initRefines).runsWith.mono fun _ _ _ _ => trivial

/-- Every rule of the five data layers is a call of the runtime of every depth: depth 0 is the
dispatcher (`dataRuntimeIncludes_dispatcher`), and each depth adds rules (`DataRuntimeIncludes.lift`). -/
theorem dataRuntimeIncludes_onceColdDispatcherAt (program : CheckedProgram) :
    ∀ depth, DataRuntimeIncludes (onceColdDispatcherAt program depth) program dispatcherIds
  | 0 => dataRuntimeIncludes_dispatcher program
  | depth + 1 => (dataRuntimeIncludes_onceColdDispatcherAt program depth).lift _

/-- Every closure rule is a call of the runtime of every depth
(`closureRuntimeIncludes_dispatcher`, `ClosureRuntimeLayer.Includes.lift`). -/
theorem closureRuntimeIncludes_onceColdDispatcherAt (program : CheckedProgram) :
    ∀ depth, ClosureRuntimeLayer.Includes (onceColdDispatcherAt program depth)
  | 0 => closureRuntimeIncludes_dispatcher program
  | depth + 1 => (closureRuntimeIncludes_onceColdDispatcherAt program depth).lift _

namespace Closing.Input

variable {input : Input}

/-- **The initializer premise one depth up.** The function of a declaration without parameters
whose body starts with scalar once reads of distinct cells, the initializer of each read `read`
meeting `OnceInitRunsWith` at depth `depth` on the cells `inner read` with no final fact, and
whose body returns `result` from every source state without changing it, meets
`OnceInitRunsWith` at depth `depth + 1` on the table of the reads followed by the cells of their
initializers, with no final fact: `CalleeEntryReady.onceInitRunsCallRefines` and
`OnceInitRunsWith.of_callRefinesAt`. The tables stay apart (`apart`, `ownApart`): no two reads and
no two initializers share a cell, so shared initialization dependencies are outside the theorem. -/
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

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws

/--
The profile `BodyProfile.onceCold program globals` at the runtime of the once reads of depth
`depth`, `EndToEnd.onceColdDispatcherAt program depth`: the same facts, with the data layers by
`EndToEnd.dataRuntimeIncludes_onceColdDispatcherAt` and the closure layer by
`EndToEnd.closureRuntimeIncludes_onceColdDispatcherAt`. At depth `depth + 1` it validates the body
after the reads of a function whose initializers read once cells to the depth `depth`
(`Closing.Input.CalleeEntryReady.onceInitRuns`, `onceInitialRefinesAt`).
-/
noncomputable def BodyProfile.onceColdAt (program : CheckedProgram) (depth : Nat)
    (globals : GlobalInfo) :
    BodyProfile program (EndToEnd.onceColdDispatcherAt program depth) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.withLP64Header
    { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
      boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
      littleEndian := some ⟨rfl⟩
      scalarBoxingLayer :=
        some ⟨(EndToEnd.dataRuntimeIncludes_onceColdDispatcherAt program depth).scalarBoxing⟩
      constructorLayer :=
        some ⟨(EndToEnd.dataRuntimeIncludes_onceColdDispatcherAt program depth).constructor⟩
      setterLayer :=
        some ⟨(EndToEnd.dataRuntimeIncludes_onceColdDispatcherAt program depth).scalarSet⟩
      externCalls := some ⟨fun _ _ _ _ _ call => call⟩
      decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
      counts :=
        some ⟨⟨(EndToEnd.dataRuntimeIncludes_onceColdDispatcherAt program depth).refCount,
          EndToEnd.lp64OwnershipHeader⟩⟩
      closure :=
        some ⟨⟨EndToEnd.closureRuntimeIncludes_onceColdDispatcherAt program depth,
          Clight1.RuntimeHeader.partialApplicationCertificate_of_build _ _ _
            EndToEnd.Config.lp64Facts.header_eq⟩⟩
      partialApplications :=
        some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
          CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩ }

end CertiLean.CompCert.V318.Concrete.Runtime
