/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.ObjectNested

/-!
# Object once reads in the arms of byte `cases`, from the initial memory

The cold claim of a body that is a tree of `cases` on byte locals whose leaves start with object
once reads, at depth 1 for initializers that refine their source runs
(`Closing.Input.CalleeEntryReady.onceObjectInitCasesCallRefinesAt`), from the initial memory:

* `Closing.Input.CalleeEntryReady.onceObjectInitCasesNestedRefines`: `OnceObjectNestedRefines` at
  depth 1 over the cells of the reads at every stored object, with the initializers looked up in a
  list and the kernel's check `OnceStatics.cellsDefinedCheck` of the cells.

This holds for every program certify accepts.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

namespace Closing.Input

variable {input : Input}

/--
**The object cold claim at byte cases trees of reads, from the initial memory.** With the
initializers of the reads looked up in the list `runs` (whose names are the names of the reads),
each satisfying `ObjectInitRefines` at its source runs, and the check
`OnceStatics.cellsDefinedCheck` of the cells of the reads at the 64-bit chunk,
`onceObjectInitCasesCallRefinesAt` gives `OnceObjectNestedRefines` at depth 1 over the cells of the
reads with their IR types: no premise is left beyond the stored values at the cells being objects
of their IR types. This holds for every program certify accepts.
-/
theorem CalleeEntryReady.onceObjectInitCasesNestedRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (reads : List (ObjectColdRead input))
    (tree :
      ByteCasesTree input.directContext (ready.ObjectReadsLeaf body links 0 reads (fun _ => []))
        input.code)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (runs : List (Name ×
      (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)))
    (names : runs.map Prod.fst = reads.map ObjectColdRead.name)
    (initRun :
      ObjectColdRead input → CertiLean.Runtime.State → CertiLean.Runtime.State →
        SourceValue → Prop)
    (initFound : ∀ read ∈ reads, runs.lookup read.name = some (initRun read))
    (init : ∀ read ∈ reads,
      ObjectInitRefines input.program read.initFunction (initRun read) read.declaration.type)
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (reads.map (fun read => (read.name, read.slot, read.cell))) (fun _ => .int64) = true) :
    OnceObjectNestedRefines input.program 1
      (reads.map (fun read => (read.name, read.declaration.type)))
      (reads.map (fun read => (read.name, read.slot, read.cell)))
      (reads.map (fun read => (read.name, read.slot, read.cell)))
      (fun _ name => runs.lookup name) input.function input.declaration input.code :=
  OnceObjectNestedRefines.of_cellsDefinedCheck checked fun value facts =>
    ready.onceObjectInitCasesCallRefinesAt body links linked reads tree unlinked value
      (fun _ member => facts _ (List.mem_map_of_mem member)) initRun initFound
      (ObjectColdRead.lookup_initsAt names) init

end Closing.Input

end CertiLean.EndToEnd
