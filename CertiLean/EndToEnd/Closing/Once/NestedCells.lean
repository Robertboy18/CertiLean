/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.NestedCellInitial
public import CertiLean.EndToEnd.Closing.Published

/-!
# Readers of the once route whose cells read other once cells

The once route states the claim of a reader of once cells under the premise that the cells are
warm in the caller world (`OnceCallRefines`, `OnceStatics.Warm`). Here that premise is discharged
at the initial memory with the values of the cells stored, and each stored value is tied to its
initializer, which may read cells in turn:

* `OnceCellInitialRuns`: the run of the reader from the initial memory of the program with the
  values of its cells stored and no ground static (`OnceRunsAt` at that memory, the run of
  `Closing.CellInitialRunsWith`);
* `OnceCallRefines.cellInitialRuns`: the claim of the once route at every map of values of the
  types of the cells gives it, at the memory of `Closing.Input.cellsInitialWorld`;
* `OnceNestedCellRuns`: that run with each cell in a closure whose initializers return the values
  of their cells from the reached memories where the cells they read are warm
  (`CellsInitializedReachedAt`, each initializer at the runtime map of its own claim).

## Scope

Every program and every table of cells. The claim starts from the initial memory with the cells
already stored: it does not prove the first call, which runs the initializers on the cold path
(`lean_obj_once_cold`), nor the startup of the whole program.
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

/-- The run of a reader of the once route from the initial memory of the program with the values
`cellValue` of its once cells `cells` stored and no ground static (`Closing.CellInitialRunsWith`
with no static, where the stored value `groundCellValue [] address cellValue` of each cell is its
value under `cellValue`): the Clight function `function` runs the body `code` of `declaration` over
the stored values of the cells (`OnceRunsAt`). -/
def OnceCellInitialRuns (program : CheckedProgram) (declarations : List (Decl .impure))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (cellValue : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  Closing.CellInitialRunsWith program declarations [] [] cells cellValue
    fun stored reserved allocation state memory =>
      OnceRunsAt program (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) stored)
        function declaration code reserved allocation state memory

/-- **The once route at the initial memory with the values of the cells stored.** For a table of
once cells `cells` that passes `OnceStatics.cellsDefinedCheck` at chunks `chunk` at least as wide as
the slot chunks of the values `cellValue` (`fits`), whose slot and cell identifiers are pairwise
distinct (`distinct`) and apart from the empty table of statics (`read`, `checked`,
`apartChecked`), whose values have words in every world that read back at their slot chunk
(`targets`) and the types of the cells (`typed`), and the claim `OnceCallRefines` of the once route
at every map of values of the types of the cells, `OnceCellInitialRuns` holds: at the memory of
`Closing.Input.cellsInitialWorld` with no ground static the cells are warm, the world is related to
its source state at the reserved blocks, and every reserved block is valid. -/
theorem OnceCallRefines.cellInitialRuns {input : Closing.Input}
    (read : input.groundReadCheck [] = true) (checked : input.groundValueCheck [] [] = true)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {cellValue : Name → SourceValue}
    {chunk : Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ cells,
      Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (apartChecked : input.cellsApartCheck [] cells = true)
    (targets : ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target)
    (typed : ∀ entry ∈ cells, GeneratedValueType (cellValue entry.1) entry.2.1)
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
      OnceCallRefines input.program (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2))
        value) function declaration code) :
    OnceCellInitialRuns input.program input.recording.internalized.declarations.toList cells
      cellValue function declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, world, -, warmMemory, warmNext,
    agrees, warm, -, warmRelation, valid⟩ :=
    Closing.Input.cellsInitialWorld (pointers := []) (names := []) rfl read checked fits
      cellsChecked distinct apartChecked targets
  exact ⟨memory, initialized, address, allocation, objects, world, warmMemory, warmNext, agrees,
    warm, (refines cellValue typed).atWarm warmRelation valid warm⟩

/-- `OnceCellInitialRuns` with each cell of `cells` in the closure `closure`, whose initializers
`inits` return the values `cellValue` from the reached memories where the cells they read are warm
(`CellsInitializedReachedAt` at the runtime maps `initRuntime` and the projection identifiers
`initIds` of the cells, those of the claims of their initializers): the value stored in each cell
is the value its initializer computes from the cells it reads, and no premise about the caller
world is left. -/
def OnceNestedCellRuns (program : CheckedProgram) (declarations : List (Decl .impure))
    (initRuntime : Name → BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (initIds : Name → ProjectionHeaderClight.Identifiers)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (closure :
      List ((Name × Clight.Ident × Clight.Ident) × List (Name × Clight.Ident × Clight.Ident)))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  OnceCellInitialRuns program declarations cells cellValue function declaration code ∧
    (∀ entry ∈ cells, (entry.1, entry.2.2) ∈ closure.map Prod.fst) ∧
    CellsInitializedReachedAt program initRuntime initIds closure inits cellValue

end CertiLean.EndToEnd
