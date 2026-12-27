/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.CellStaticReached
public import CertiLean.EndToEnd.Closing.Counted.StaticReached
public import CertiLean.EndToEnd.Contract.TablesCellInitial

/-!
# The counted claims with table reads at a reached memory with the once cells stored

The counted drops claims of the modules that read a table of ground statics or once cells give
`f.certified.refines_reached`: for every map `value` of values of the IR types of the cells,
`CountedStaticReachedRuns` at the caller premise `Closing.TablesWarm` with the values `value`, the
run from every memory reached from an initial world with statics where the tables are warm. This
module discharges that caller premise at one reached memory:

* `CountedCellInitialRuns`: some reached memory, at every code map, where each cell has its value
  and the tables are warm, together with the run from every reached memory where they are warm, at
  the values of the cells and the heap values of the statics (`Closing.groundCellValue`);
* `CountedStaticReachedRuns.cellInitialRuns`: the kernel's checks of the statics and the cells
  (those of `Closing.Input.cellStaticReached`) and the reached claim at every map of values of the
  types of the cells give `CountedCellInitialRuns`;
* `OnceInitRefinesAt`, `CellsInitializedAt`: the initializers of the cells return the stored
  values at the runtime interfaces of the claim, from a `Computes` run of each
  (`OnceInitRefinesAt.of_computes`, its scalar and tagged instances);
* `CountedClosedCellRuns`: `CountedCellInitialRuns` together with the initializers of the cells,
  which return the stored values (`CellsInitializedAt`);
* `ContractOnceClosedCellRunsAt`: the run of the contract or `Int` arithmetic once route from the
  initial memory with the cells stored (`ContractWarmCellInitialRunsOver`) together with the
  initializers, which return the stored values at the runtime interfaces of that claim
  (`CellsInitializedAt`), as `ContractOnceClosedCellRuns` states them at the dispatcher.

## Scope

Every program, every module, every table of ground statics and once cells that passes the checks,
and every body: the theorems are not about one example. They state a call from a reached memory,
not the startup of the whole program; `CountedClosedCellRuns` relates the stored values to the
initializers only through their calls (`OnceInitRefinesAt`), each of which returns the value
stored in its cell.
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

/--
The run of a member of a module with checked drops and reads of the table of ground statics
`pointers` and the table of once cells `cells` with the values `cellValue`, from a reached memory
where the tables are warm: for some source addresses `address` of the statics, world `allocation`,
objects `objects` and memory `memory`, every cell has its own value at the stored values
`Closing.groundCellValue pointers address cellValue`; at every code map `memory` is reached from an
initial world with statics (`ClosureStaticReached`) at the source state
`GroundStatics.initialSourceOf` of the objects and the reserved blocks
`Closing.groundCellReserved`; the tables are warm there (`Closing.TablesWarm` over the direct
contexts of `members`); and `CountedStaticReachedRuns` holds at those stored values, over the
source primitives `primitives` of them, at the caller premise `Closing.TablesWarm` and the
premise `pre` on the arguments. So the caller premise of that run holds at `memory`, and the
premise left is `pre`.
-/
def CountedCellInitialRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (cellValue : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
    (objects : SourceAddress → CertiLean.Runtime.HeapObject) (memory : Memory.State),
    (∀ entry ∈ cells,
      Closing.groundCellValue pointers address cellValue entry.1 = cellValue entry.1) ∧
      (∀ codeMap, ClosureStaticReached program codeMap
        (Closing.groundCellReserved program.input pointers address cells) allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects) memory) ∧
      Closing.TablesWarm members program.input pointers cells
        (Closing.groundCellValue pointers address cellValue)
        (Closing.groundCellReserved program.input pointers address cells) allocation memory ∧
      CountedStaticReachedRuns program runtime projectionIds
        (primitives (Closing.groundCellValue pointers address cellValue)) entries
        (Closing.TablesWarm members program.input pointers cells
          (Closing.groundCellValue pointers address cellValue))
        function declaration code pre

/-- **The counted claims with table reads at a reached memory with the cells stored.** For the
table `pointers` of the names `names` with their LP64 Clight identifiers and a table of once cells
`cells` with the values `cellValue` that pass the checks of `Closing.Input.cellStaticReached`
(`table`, `read`, `checked`, `objectsChecked`, `fits`, `cellsChecked`, `distinct`,
`apartChecked`, `targets`), values of the types of the cells (`typed`), and a reached claim at
`Closing.TablesWarm` at every map of values of the types of the cells (`reached`, the form of
`f.certified.refines_reached` of the counted drops claims with table reads),
`CountedCellInitialRuns` holds: the memory of `Closing.Input.cellStaticReached`, at whose stored
values the cells keep their values, so the reached claim applies at them. For every certify
input, tables that pass the checks, runtime map, primitives, premise and body. -/
theorem CountedStaticReachedRuns.cellInitialRuns {input : Closing.Input}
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
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (reached : ∀ value : Name → SourceValue,
      (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
      CountedStaticReachedRuns input.program runtime projectionIds (primitives value) entries
        (Closing.TablesWarm members input.program.input pointers cells value) function
        declaration code pre) :
    CountedCellInitialRuns input.program runtime projectionIds primitives entries members pointers
      cells cellValue function declaration code pre := by
  obtain ⟨address, allocation, objects, memory, cellValueEq, isReached, warm⟩ :=
    Closing.Input.cellStaticReached table read checked objectsChecked fits cellsChecked distinct
      apartChecked targets
  exact ⟨address, allocation, objects, memory, cellValueEq, isReached, warm,
    reached _ fun entry member => by rw [cellValueEq entry member]; exact typed entry member⟩

/-- The initializer `initFunction` of a once cell that stores `value` at the runtime map
`runtime` of a counted claim: `initFunction` has no parameter, and at every entry world `entry`
and source heap `entryHeap`, its call in `clightModel program (runtime entry entryHeap)` refines,
from every source state, a run that returns `value` and leaves the state unchanged
(`ClightCallRun` at `dispatcherIds`). It is `OnceInitRefines` with the runtime interfaces of the
claim in place of the dispatcher, whose contracts the initializers under the LP64 header call
(the header's external `lean_unbox` of `lean_nat_to_int`). -/
def OnceInitRefinesAt (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (initFunction : Clight.Function) (value : CertiLean.Runtime.Value) : Prop :=
  initFunction.parameters = [] ∧
    ∀ entry entryHeap state, ClightCallRun program (runtime entry entryHeap) dispatcherIds
      initFunction (fun _ => True) [] state state value

/-- **`OnceInitRefinesAt` of an initializer that computes.** An initializer `initFunction`
without parameters that computes (`Computes`), in `clightModel program (runtime entry entryHeap)`
at every `entry` and `entryHeap` from no argument, a word `word` related to `value` in every
world, meets `OnceInitRefinesAt program runtime initFunction value`
(`Header.ClightCallRun.of_computes`). -/
theorem OnceInitRefinesAt.of_computes {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value} {word : Value}
    (parameters : initFunction.parameters = [])
    (computes : ∀ entry entryHeap,
      CertiLean.Runtime.Header.Inline.Computes program (runtime entry entryHeap) initFunction []
        word)
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation value word) :
    OnceInitRefinesAt program runtime initFunction value :=
  ⟨parameters, fun entry entryHeap _ => Header.ClightCallRun.of_computes
    (fun _ _ arguments => by
      cases arguments
      exact ⟨word, computes entry entryHeap, related⟩)
    trivial⟩

/-- `OnceInitRefinesAt.of_computes` at the Clight value `scalarValue scalar` of a scalar, with the
stored value `.scalar scalar` (`valueRelation_scalarValue`). -/
theorem OnceInitRefinesAt.of_computes_scalar {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {initFunction : Clight.Function} {scalar : CertiLean.Runtime.Scalar}
    (parameters : initFunction.parameters = [])
    (computes : ∀ entry entryHeap,
      CertiLean.Runtime.Header.Inline.Computes program (runtime entry entryHeap) initFunction []
        (scalarValue scalar)) :
    OnceInitRefinesAt program runtime initFunction (.scalar scalar) :=
  .of_computes parameters computes fun _ => ⟨valueRelation_scalarValue _ scalar, trivial⟩

/-- `OnceInitRefinesAt.of_computes` at the tagged word `taggedWord payload` of `lean_box(payload)`
with `payload` below the small-number bound of the 64-bit runtime, with the stored value
`.tagged payload` (`ValueRelation.tagged`). -/
theorem OnceInitRefinesAt.of_computes_tagged {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {initFunction : Clight.Function} {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (parameters : initFunction.parameters = [])
    (computes : ∀ entry entryHeap,
      CertiLean.Runtime.Header.Inline.Computes program (runtime entry entryHeap) initFunction []
        (.long (taggedWord payload))) :
    OnceInitRefinesAt program runtime initFunction (.tagged payload) :=
  .of_computes parameters computes fun _ => ⟨.tagged payload fits, trivial⟩

/-- The initializers of the once cells `cells` return their values `cellValue` at the runtime
map `runtime`: for each cell `(c, _, _, _)`, the identifier `init` of `c` in `inits`, a function
`initFunction` defined at `init` in the program, and `OnceInitRefinesAt program runtime
initFunction (cellValue c)`. -/
def CellsInitializedAt (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue) : Prop :=
  ∀ entry ∈ cells, ∃ init initFunction, inits.lookup entry.1 = some init ∧
    (init, .function (.internal initFunction)) ∈ program.input.definitions ∧
    OnceInitRefinesAt program runtime initFunction (cellValue entry.1)

/-- `CountedCellInitialRuns` together with the initializers `inits` of the cells, which return
their values `cellValue` at the runtime interfaces of the claim (`CellsInitializedAt`): the value
stored in each cell of the reached memory is the value its initializer returns, and the premise
left is `pre`. -/
def CountedClosedCellRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  CountedCellInitialRuns program runtime projectionIds primitives entries members pointers cells
      cellValue function declaration code pre ∧
    CellsInitializedAt program runtime cells inits cellValue

/-- The run of a member of a module of the contract or `Int` arithmetic once route over the base
runtime `base` of every ghost from the initial memory of the program with the values `cellValue` of
the once cells `cells` stored and no ground static (`ContractWarmCellInitialRunsOver` at the empty
table of statics), together with the initializers `inits` of the cells, which return those values
at the runtime interfaces of the claim (`CellsInitializedAt` at `ContractLayer.extend (base ghost)
ghost` of the ghost `MpzGhost.withWord entry entryHeap`, the runtime of
`ContractWarmModuleCallRefinesOver`). It is `ContractOnceClosedCellRuns` with the initializers run
at the contracts of the claim in place of the dispatcher, whose contracts the initializers under
the LP64 header call (the header's external `lean_unbox` of `lean_nat_to_int`): the value stored
in each cell is the value its initializer returns, and no premise about the caller world is
left. -/
def ContractOnceClosedCellRunsAt (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (declarations : List (Decl .impure)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractWarmCellInitialRunsOver base program declarations [] [] cells cellValue P function
      declaration code ∧
    CellsInitializedAt program
      (fun entry entryHeap => ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) cells inits cellValue

end CertiLean.EndToEnd
