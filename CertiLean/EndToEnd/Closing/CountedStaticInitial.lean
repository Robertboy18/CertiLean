/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.CountedInitial

/-!
# The counted claims from the initial memory with its statics

`EntryCountedInitialRuns` states the run of a counted claim from the initial memory of the
program and the empty source heap: the world of no statics. Its object arguments are addresses
with no object. Here the world is that of any table of ground statics: `GroundValueInitialWorld`
at the declarations `declarations`, the table `pointers` and the strings `strings`, whose source
heap holds the uncounted objects of the string and constructor statics of the table. The counted
claim `EntryCountedRefines` at any headroom gives the run from that world
(`EntryCountedRefines.staticInitialRuns`): the counts hold at every such world
(`GroundValueInitialWorld.countsReady`), and the world gives `AllocationStateRelation` and the
validity of the pointer blocks. So an object argument of these runs may be the address of a static
of the table, with the object, header and count that the world gives it.

At the empty table the statement is `EntryCountedInitialRuns`
(`entryCountedStaticInitialRuns_nil`), whose world every closing input has
(`Closing.Input.emptyInitialWorld`). A table that passes `Closing.Input.groundReadCheck` and
`Closing.Input.groundValueCheck` has its world at the initial memory
(`Closing.Input.groundValueInitialWorld`). The module claims have the same form
(`ModuleEntryCountedStaticInitialRunsWith`, `ModuleEntryCountedRefinesWith.staticInitialRuns`).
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

/--
`EntryCountedStaticInitialRuns program function declaration code declarations pointers strings
globals`: the Clight function `function` of the checked program `program` refines the impure LCNF
body `code` of the declaration `declaration` from the initial memory of the program and the source
heap of the statics of the table `pointers`. The program has an initial memory `memory` with a
world `GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the
strings `strings` at some source addresses `address`, world `allocation` and objects `objects`.
Every terminating run of `code`, in the model of `EntryCountedRefines` at the arities `globals`,
entered with arguments of the parameter types of `declaration` bound in the frame
`Source.Model.enter` of the source state `GroundStatics.initialSourceOf` of that world, to `result`
in `bodyState`, gives, from argument values related to the arguments that are not void and cast to
the parameter types of `function`, and from every caller frame, a run of the call of `function` in
`clightModel program (dispatcher program)` from `memory` to the caller's frame with the result in
the temporary, in a memory with the contents and permissions of the pointer blocks of the table,
related to `Source.Model.leave` of the state in a world extending `allocation`, with the result
value related to `result`, which has the generated type of the result type of `declaration`.

The source heap of that world holds the objects of the statics of the table, so an object argument
of such a run may be the address of a static.
-/
def EntryCountedStaticInitialRuns (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (globals : GlobalInfo := GlobalInfo.ofDecls [declaration]) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams
            (CertiLean.Runtime.model
              ((Source.Model.prims.withPartialApply globals).withApplyClosure
                Source.Model.prims.applyClosure))
            declaration.params.toList arguments
            (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
          some entryState →
        Exec
            (CertiLean.Runtime.model
              ((Source.Model.prims.withPartialApply globals).withApplyClosure
                Source.Model.prims.applyClosure))
            .empty entryState code (.returned result bodyState) →
        ∀ (argumentValues : List Value) (caller : Clight.Function)
          (callerLocals :
            ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
          (continuation :
            ClightSemantics.Continuation (clightModel program (dispatcher program)))
          (temporary : Clight.Ident),
          allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
            argumentValues →
          ArgumentsCasted program (dispatcher program) memory
            (function.parameters.map Prod.snd) argumentValues →
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel program (dispatcher program))
              (Clight1FunctionEntry program (dispatcher program))
              (.calling (.internal function) argumentValues
                (.call (some temporary) caller callerLocals callerTemps continuation) memory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set temporary resultValue) finalMemory) ∧
            allocation.Extends finalAllocation ∧
            memory.PreservesReservedBlocks
              ((GroundStatics.mk pointers address).PointerBlock program.input) finalMemory ∧
            AllocationStateRelation dispatcherIds
              ((GroundStatics.mk pointers address).PointerBlock program.input) finalAllocation
              (Source.Model.leave (GroundStatics.initialSourceOf allocation.sourceNext objects)
                bodyState) finalMemory ∧
            finalAllocation.ValueRelation result resultValue ∧
            GeneratedValueType result declaration.type

/-- At the empty table of statics, with no declarations and no strings,
`EntryCountedStaticInitialRuns` is `EntryCountedInitialRuns`, the claim from the initial memory
and the empty source heap. -/
theorem entryCountedStaticInitialRuns_nil {program : CheckedProgram} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {globals : GlobalInfo} :
    EntryCountedStaticInitialRuns program function declaration code [] [] [] globals ↔
      EntryCountedInitialRuns program function declaration code globals :=
  Iff.rfl

/-- **A counted claim holds from the initial memory with the statics of any table.** From a world
`GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the strings
`strings` at the initial memory of the program, `EntryCountedRefines` at any headroom gives
`EntryCountedStaticInitialRuns` at that table: the world gives `AllocationStateRelation` and the
validity of its pointer blocks, and its source heap of uncounted static objects is `CountsReady`
at the headroom (`GroundValueInitialWorld.countsReady`). With
`Closing.Input.groundValueInitialWorld` the world exists for every table that passes
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck`; at the empty table this is
`EntryCountedRefines.initialRuns` (`entryCountedStaticInitialRuns_nil`). -/
theorem EntryCountedRefines.staticInitialRuns {program : CheckedProgram}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {headroom : Nat} {globals : GlobalInfo} {declarations : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects)
    (refines : EntryCountedRefines program function declaration code headroom globals) :
    EntryCountedStaticInitialRuns program function declaration code declarations pointers strings
      globals := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines arguments _ entryState result bodyState typed bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary world.2.2.2.2.1
    (world.countsReady headroom) world.2.1 related casted

/--
`ModuleEntryCountedStaticInitialRunsWith program runtime projectionIds globals P function
declaration code declarations pointers strings`: the module form of
`EntryCountedStaticInitialRuns`. The program has an initial memory `memory` with a world
`GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the strings
`strings`; every terminating run of `code` in the model with the calls of the module `P` closed at
the arities `globals`, entered with arguments of the parameter types bound in the frame of the
source state of that world, gives, from related argument values cast to the parameter types of
`function` and from every caller frame, a run of the call of `function` in
`clightModel program runtime` from `memory`, related at `projectionIds` to the state after the
body in a world extending that of the statics, with the result related.

Its runs are those of `ModuleEntryCountedRefinesWith` at that world. At the empty table it is
`ModuleEntryCountedInitialRunsWith` (`moduleEntryCountedStaticInitialRunsWith_nil`).
-/
def ModuleEntryCountedStaticInitialRunsWith (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String)) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCallsAt globals P))
            declaration.params.toList arguments
            (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
          some entryState →
        Exec (CertiLean.Runtime.model (Source.Model.prims.closeCallsAt globals P)) .empty
            entryState code (.returned result bodyState) →
        ∀ (argumentValues : List Value) (caller : Clight.Function)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (temporary : Clight.Ident),
          allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
            argumentValues →
          ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
            argumentValues →
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel program runtime)
              (Clight1FunctionEntry program runtime)
              (.calling (.internal function) argumentValues
                (.call (some temporary) caller callerLocals callerTemps continuation) memory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set temporary resultValue) finalMemory) ∧
            allocation.Extends finalAllocation ∧
            memory.PreservesReservedBlocks
              ((GroundStatics.mk pointers address).PointerBlock program.input) finalMemory ∧
            AllocationStateRelation projectionIds
              ((GroundStatics.mk pointers address).PointerBlock program.input) finalAllocation
              (Source.Model.leave (GroundStatics.initialSourceOf allocation.sourceNext objects)
                bodyState) finalMemory ∧
            finalAllocation.ValueRelation result resultValue ∧
            GeneratedValueType result declaration.type

/-- At the empty table of statics, with no declarations and no strings,
`ModuleEntryCountedStaticInitialRunsWith` is `ModuleEntryCountedInitialRunsWith`, the module claim
from the initial memory and the empty source heap. -/
theorem moduleEntryCountedStaticInitialRunsWith_nil {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} :
    ModuleEntryCountedStaticInitialRunsWith program runtime projectionIds globals P function
        declaration code [] [] [] ↔
      ModuleEntryCountedInitialRunsWith program runtime projectionIds globals P function
        declaration code :=
  Iff.rfl

/-- **A module counted claim holds from the initial memory with the statics of any table.** From
a world `GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the
strings `strings` at the initial memory of the program, `ModuleEntryCountedRefinesWith` at any
runtime, projection identifiers and headroom gives `ModuleEntryCountedStaticInitialRunsWith` at
that table: the world gives `AllocationStateRelation` at the projection identifiers
(`GroundValueInitialWorld.allocationStateRelation_ids`) and the validity of the pointer blocks, and
its source heap of uncounted static objects is `CountsReady` at the headroom
(`GroundValueInitialWorld.countsReady`). `ModuleEntryCountedRefinesAt` and
`ModuleEntryCountedRefines` are this claim at `GlobalInfo.ofDecls P` (and at the dispatcher) by
definition, so the theorem applies to them as it stands. -/
theorem ModuleEntryCountedRefinesWith.staticInitialRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {headroom : Nat}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects)
    (refines : ModuleEntryCountedRefinesWith program runtime projectionIds globals P function
      declaration code headroom) :
    ModuleEntryCountedStaticInitialRunsWith program runtime projectionIds globals P function
      declaration code declarations pointers strings := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines arguments _ entryState result bodyState typed bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary
    (world.allocationStateRelation_ids projectionIds) (world.countsReady headroom) world.2.1
    related casted

end CertiLean.EndToEnd
