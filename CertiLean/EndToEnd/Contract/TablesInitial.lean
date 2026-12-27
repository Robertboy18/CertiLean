/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.TablesModule
public import CertiLean.EndToEnd.Closing.Ground.ValueWorld

/-!
# The contract module route with ground statics, at the initial memory

`ContractTablesModuleCallRefines` (Contract/TablesModule.lean) states the run of a member
of a module that reads a table of ground statics and a table of once cells from every caller world
where the statics are placed at the direct context of every member and the cells are warm
(`Closing.TablesWarm`), at every entry world and entry heap whose ghost ties the caller's memory
(`MpzTied`). With no once cells, at the world of the initial memory whose objects are the string and
constructor objects of the statics (`GroundValueInitialWorld`), these premises hold: the statics
are placed there (`GroundStatics.Placed`), so they are placed at the signatures of every direct
context that gives their names only object types (`StaticValues.Placed.placedAt`), the empty table
of cells is warm (`OnceStatics.warm_nil`), and the ghost `MpzGhost.withWord` of that world and its
heap ties it (`MpzGhost.withWord_ties`). The claim then needs no premise about the caller world.
It is a call refinement, not the startup of the whole program: from that world, memory and source
state, every terminating source run of the body from arguments of the parameter types gives, for
argument values related to those arguments and cast to the parameter types of the C function, a
Clight run of the call. No theorem here identifies that world with a run of the program's
initializers, nor gives a source run or arguments for a call.

* `ContractTablesCallRefinesFromOver`, `ContractTablesCallRefinesFrom`: the conclusion of
  `ContractWarmModuleCallRefinesOver false base` at the tables, and of
  `ContractTablesModuleCallRefines`, from one caller world, memory and source state, at the entry
  world and entry heap of that world and state, for the tables of statics and of once cells.
* `ContractTablesValueInitialRuns`: the run from the world of the initial memory with string and
  constructor statics and its initial source state.
* `ContractTablesModuleCallRefines.tablesValueInitialRuns`: the claim with no once cells at the
  heap values of the addresses of such a world gives `ContractTablesValueInitialRuns`.
* `Closing.Input.tableObjectsCheck`: the kernel's check that the direct context of every member
  gives each name of the table only functions at an object type (`of_tableObjectsCheck`).
* `Closing.Input.contractTablesValueInitialRuns_of_refines`: a table that passes
  `groundReadCheck`, `groundValueCheck` and `tableObjectsCheck`, at a member whose claim holds at
  every map of values, gives `ContractTablesValueInitialRuns`.

## Scope

Every program, every module, every table of ground statics and every body: the theorems are not
about one example.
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
open CertiLean.EmitC.Simulation

/--
The conclusion of `ContractWarmModuleCallRefinesOver false base` at the tables of statics and of
once cells (`Closing.tablesStored`) from one caller world: at the entry world
`allocation` and the entry heap of `state`, with the ghost `g = MpzGhost.withWord allocation
state.heap`, in the model of the top-half primitives whose calls of the names of the table of
statics `pointers` and of the once cells `cells` return their values `value`
(`Closing.tablesStored pointers cells value`) and whose calls
of the declarations of the module `P` run their bodies, every terminating run of the body `code` of
`declaration` entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState`, gives for every argument values that
`allocation` relates to the arguments and that are cast to the parameter types of `function` the
run of the call of `function` in `clightModel program (ContractLayer.extend (base g) g)` from
`memory`, with the reserved blocks `reserved`: the final world extends `allocation`, the
reserved blocks are preserved, the final world is related to `Source.Model.leave state bodyState`
and the final memory at the projection identifiers `dispatcherIds`, the ghost ties it there
(`MpzTied g allocation`), and the returned value is related to `result`, which has the generated
type of the result type of `declaration`.
-/
def ContractTablesCallRefinesFromOver (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (state : CertiLean.Runtime.State) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value)).closeCalls
            P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value)).closeCalls
            P))
        .empty entryState code (.returned result bodyState) →
    ∀ (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program
        (ContractLayer.extend (base (MpzGhost.withWord allocation state.heap))
          (MpzGhost.withWord allocation state.heap))))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program
        (ContractLayer.extend (base (MpzGhost.withWord allocation state.heap))
          (MpzGhost.withWord allocation state.heap))))
      (continuation : ClightSemantics.Continuation (clightModel program
        (ContractLayer.extend (base (MpzGhost.withWord allocation state.heap))
          (MpzGhost.withWord allocation state.heap))))
      (temporary : Clight.Ident),
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program
          (ContractLayer.extend (base (MpzGhost.withWord allocation state.heap))
            (MpzGhost.withWord allocation state.heap))
          memory (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program
            (ContractLayer.extend (base (MpzGhost.withWord allocation state.heap))
              (MpzGhost.withWord allocation state.heap)))
          (Clight1FunctionEntry program
            (ContractLayer.extend (base (MpzGhost.withWord allocation state.heap))
              (MpzGhost.withWord allocation state.heap)))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        MpzTied (MpzGhost.withWord allocation state.heap) allocation finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- `ContractTablesCallRefinesFromOver` at the base runtime `dispatcher program` of every ghost:
the conclusion of `ContractTablesModuleCallRefines` from one caller world. -/
def ContractTablesCallRefinesFrom (program : CheckedProgram)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (state : CertiLean.Runtime.State) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractTablesCallRefinesFromOver (fun _ => dispatcher program) program pointers cells value
    reserved allocation memory state P function declaration code

/--
The run of a member of a module of the contract route that reads string and constructor statics
and no once cell, at the initial memory of the program: `program` has an initial memory `memory`,
and for some source addresses `address` of the names of `pointers`, world `allocation` and objects
`objects` the facts of the world of the initial memory with these objects hold
(`GroundValueInitialWorld`), and the Clight function `function` runs the body `code` of
`declaration` over the heap values of the statics at those addresses with the contracts and the
closed calls of the module `P` from that world, with the pointer blocks of the table as the
reserved set, and the source state `GroundStatics.initialSourceOf` of those objects
(`ContractTablesCallRefinesFrom`): no premise about the caller world is left.
-/
def ContractTablesValueInitialRuns (program : CheckedProgram)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects ∧
        ContractTablesCallRefinesFrom program pointers [] (fun name => .heap (address name))
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          (GroundStatics.initialSourceOf allocation.sourceNext objects) P function declaration code

/-- **The contract module route with ground statics and no once cells, at the initial memory.**
`ContractTablesModuleCallRefines` with no once cells at the heap values of the source addresses
`address` of a world `allocation` of the initial memory `memory` (`GroundValueInitialWorld`), for
members whose direct contexts give each name of the table only functions at an object type
(`objectTyped`), gives `ContractTablesValueInitialRuns`: at the entry world `allocation` and the
heap of the initial source state, the world is related to that state, the ghost ties it
(`MpzGhost.withWord_ties`), the pointer blocks are valid, the statics are placed at the
signatures of every member (`GroundStatics.placed_iff`, `StaticValues.Placed.placedAt`) and the
empty table of cells is warm (`OnceStatics.warm_nil`). -/
theorem ContractTablesModuleCallRefines.tablesValueInitialRuns {program : CheckedProgram}
    {members : List Closing.Input} {declarations : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (initialized : Global.initialMemory program.input = some memory)
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    (objectTyped :
      ∀ member ∈ members, ∀ entry ∈ pointers, ∀ info,
        Direct.requireFunction member.directContext entry.1 = .ok info →
          Direct.isObjectType info.signature.type = true)
    (refines : ContractTablesModuleCallRefines program members pointers []
      (fun name => .heap (address name)) P function declaration code) :
    ContractTablesValueInitialRuns program declarations pointers strings P function declaration
      code := by
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  have tied : MpzTied (MpzGhost.withWord allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)
      allocation allocation (GroundStatics.initialSourceOf allocation.sourceNext objects) memory :=
    And.intro (BlockAllocation.Extends.refl allocation) (MpzGhost.withWord_ties _ _ memory)
  have warm : Closing.TablesWarm members program.input pointers []
      (fun name => .heap (address name))
      ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory :=
    And.intro
      (fun member memberIn =>
        (GroundStatics.placed_iff.mp world.1).placedAt (objectTyped member memberIn))
      (OnceStatics.warm_nil _ _ _ _ _)
  exact refines allocation _ arguments _ entryState result bodyState typed bound execution _
    allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    world.2.2.2.2.1 tied world.2.1 warm related casted

namespace Closing.Input

variable {input : Input}

/-- The kernel's check that the direct context of every input of `members` gives each name of the
table `pointers` only functions at an object type. -/
def tableObjectsCheck (members : List Input) (pointers : List (Name × Clight.Ident)) : Bool :=
  members.all fun member => pointers.all fun entry =>
    match Direct.requireFunction member.directContext entry.1 with
    | .ok info => Direct.isObjectType info.signature.type
    | .error _ => true

/-- `tableObjectsCheck` is sound: the direct context of every input of `members` gives each name
of the table only functions at an object type. -/
theorem of_tableObjectsCheck {members : List Input} {pointers : List (Name × Clight.Ident)}
    (checked : tableObjectsCheck members pointers = true) :
    ∀ member ∈ members, ∀ entry ∈ pointers, ∀ info,
      Direct.requireFunction member.directContext entry.1 = .ok info →
        Direct.isObjectType info.signature.type = true := by
  intro member memberIn entry entryIn info required
  have := List.all_eq_true.mp (List.all_eq_true.mp checked member memberIn) entry entryIn
  rw [required] at this
  exact this

/-- **The run from the initial memory of a member of the contract route at string and
constructor statics.** For the table `pointers` of the names `names` with their LP64 Clight
identifiers, whose pointer globals pass `groundReadCheck`, whose statics pass `groundValueCheck`
with the strings `strings` and whose names the direct context of every input of `members` gives
only object types (`tableObjectsCheck`), a member whose claim `ContractTablesModuleCallRefines`
with no once cells holds at every map of values runs from the initial memory of the program and
the initial source state of the world `groundValueInitialWorld`
(`ContractTablesValueInitialRuns`). The claim's typing premise on the values of the cells is
vacuous with no cells. -/
theorem contractTablesValueInitialRuns_of_refines {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (values : input.groundValueCheck names strings = true) {members : List Input}
    (objectsChecked : tableObjectsCheck members pointers = true) {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ ([] : List (Name × Expr × Clight.Ident × Clight.Ident)),
        GeneratedValueType (value entry.1) entry.2.1) →
      ContractTablesModuleCallRefines input.program members pointers [] value P function
        declaration code) :
    ContractTablesValueInitialRuns input.program input.recording.internalized.declarations.toList
      pointers strings P function declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ :=
    groundValueInitialWorld table read values
  exact ContractTablesModuleCallRefines.tablesValueInitialRuns initialized world
    (of_tableObjectsCheck objectsChecked) (refines _ fun _ member => nomatch member)

end Closing.Input

end CertiLean.EndToEnd
