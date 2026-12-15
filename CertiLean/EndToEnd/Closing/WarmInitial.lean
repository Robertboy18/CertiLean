/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.WarmTables
import CertiLean.Runtime.Contract.TablesInitial

/-!
# The warm module route with ground statics, at the initial memory

`Closing.WarmModuleCallRefinesAt` at the premise `Closing.TablesWarm` (Closing/WarmTables.lean)
states the run of a member of a module that reads a table of ground statics and a table of once
cells from every caller world where the statics are placed at the direct context of every member
and the cells are warm. With no once cells, at the world of the initial memory whose objects are the
string and constructor objects of the statics (`GroundValueInitialWorld`), that premise holds: the
statics are placed there (`GroundStatics.Placed`), so they are placed at the signatures of every
direct context that gives their names only object types (`StaticValues.Placed.placedAt`), and the
empty table of cells is warm (`OnceStatics.warm_nil`). The world is related to the initial source
state with the objects of the statics and its pointer blocks are valid, so the claim needs no
premise about the caller world. It is a call refinement, not the startup of the whole program: from
that world, memory and source state, every terminating source run of the body from arguments of
the parameter types gives, for argument values related to those arguments and cast to the parameter
types of the C function, a Clight run of the call. No theorem here identifies that world with a run
of the program's initializers, nor gives a source run or arguments for a call.

* `Closing.WarmModuleCallRefinesFrom`: the conclusion of `Closing.WarmModuleCallRefinesAt` from one
  caller world, memory and source state, with no premise on that world.
* `Closing.WarmModuleValueInitialRuns`: the run from the world of the initial memory with string
  and constructor statics and its initial source state.
* `Closing.WarmModuleCallRefinesAt.valueInitialRuns`: a world of the initial memory, the kernel's
  check `Closing.Input.tableObjectsCheck` of the members and the claim at `Closing.TablesWarm` with
  no once cells at every map of values give `Closing.WarmModuleValueInitialRuns`.

## Scope

Every program, every runtime interface, every module, every table of ground statics and every
body: the theorems are not about one example.
-/

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`WarmModuleCallRefinesAt` from one caller world: in the model of the top-half primitives whose
calls of the names with a stored value in `stored` return it and whose calls of the declarations of
the module `P` run their bodies, every terminating run of the body `code` of `declaration` entered
with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState`, gives for every argument values that
`allocation` relates to the arguments and that are cast to the parameter types of `function` the
run of the call of `function` in `clightModel program runtime` from `memory`, with the reserved
blocks `reserved`: the final world extends `allocation`, the reserved blocks are preserved, the
final world is related to `Source.Model.leave state bodyState` and the final memory at the
projection identifiers `dispatcherIds`, and the returned value is related to `result`, which has the
generated type of the result type of `declaration`.
-/
def WarmModuleCallRefinesFrom (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (stored : Name → Option SourceValue) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) (state : CertiLean.Runtime.State) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
        .empty entryState code (.returned result bodyState) →
    ∀ (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/--
The run of a member of a module of the warm module route that reads string and constructor statics
and no once cell, at the initial memory of the program: `program` has an initial memory `memory`,
and for some source addresses `address` of the names of `pointers`, world `allocation` and objects
`objects` the facts of the world of the initial memory with these objects hold
(`GroundValueInitialWorld`), and the Clight function `function` runs the body `code` of
`declaration` over the heap values of the statics at those addresses (`tablesStored pointers []`)
with the closed calls of the module `P` from that world, in the runtime interface `runtime`, with
the pointer blocks of the table as the reserved set, and the source state
`GroundStatics.initialSourceOf` of those objects (`WarmModuleCallRefinesFrom`): no premise about
the caller world is left.
-/
def WarmModuleValueInitialRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects ∧
        WarmModuleCallRefinesFrom program runtime
          (tablesStored pointers [] fun name => .heap (address name))
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          (GroundStatics.initialSourceOf allocation.sourceNext objects) P function declaration code

/-- **The warm module route with ground statics and no once cells, at the initial memory.** For a
world of the initial memory with the string and constructor objects of the statics of the table
`pointers` (`found`, for instance `Closing.Input.groundValueInitialWorld`), members whose direct
contexts give each name of the table only functions at an object type (`objectsChecked`,
`Closing.Input.of_tableObjectsCheck`) and a claim `WarmModuleCallRefinesAt` at `TablesWarm` with
no once cells at every map of values (whose typing premise on the values of the cells is vacuous),
`WarmModuleValueInitialRuns` holds: at the world of `found`, its source state and its memory, the
world is related to the state, the pointer blocks are valid, the statics are placed at the
signatures of every member (`GroundStatics.placed_iff`, `StaticValues.Placed.placedAt`) and the
empty table of cells is warm (`OnceStatics.warm_nil`). -/
theorem WarmModuleCallRefinesAt.valueInitialRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {declarations : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects, GroundValueInitialWorld program declarations pointers strings
        memory address allocation objects)
    {members : List Input} (objectsChecked : Input.tableObjectsCheck members pointers = true)
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ ([] : List (Name × Expr × Clight.Ident × Clight.Ident)),
        GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCallRefinesAt (TablesWarm members program.input pointers [] value) program
        runtime dispatcherIds (tablesStored pointers [] value) P function declaration code) :
    WarmModuleValueInitialRuns program runtime declarations pointers strings P function
      declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines _ (fun _ member => nomatch member) arguments _ entryState result bodyState typed
    bound execution _ allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary world.2.2.2.2.1
    ⟨fun member memberIn => (GroundStatics.placed_iff.mp world.1).placedAt
      (Input.of_tableObjectsCheck objectsChecked member memberIn),
      OnceStatics.warm_nil _ _ _ _ _⟩ world.2.1 related casted

end CertiLean.EndToEnd.Closing
