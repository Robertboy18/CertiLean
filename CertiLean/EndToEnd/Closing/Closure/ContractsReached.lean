/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Contracts
public import CertiLean.EndToEnd.Closing.Closure.Reached

/-!
# The closure claim with contract calls at reached memories

The claim of a closure body whose arms call the functions of a contract map
(`ModuleEntryClosureContractsRefines`) concludes, for every entry world `entry` and entry heap
`entryHeap`, a `CountedClightCallRunAboveTo` at the runtime `runtime entry entryHeap` whose caller
conditions are the counts at headroom 0, the closure heap relation (`EmbeddedClosureHeapRelation`)
and the tie of the caller's world to the ghost `MpzGhost.withWord entry entryHeap` (`MpzTied`),
beside the premises on the arguments and `CountsFit room`. At a memory reached from the initial
memory by emitted closure placements and constructor objects (`ClosureEntryReached`), with the
entry world the caller's world and the entry heap the caller's source heap, all of them hold: the
counts and the closure heap relation by `ClosureEntryReached.ready`, the tie by
`MpzGhost.withWord_mpzTied` (every world is tied to the ghost of its own heap), and
`CountsFit room` by `ClosureEntryReached.countsFit` when `1 + room < 2 ^ 31`.

* `ClosureContractsReachedRun`: the run from every reached memory, at the runtime of the caller's
  world and heap, with no further premise on that memory, back to a memory related to the final
  source state with the counts at headroom 0;
* `ModuleEntryClosureContractsReachedRefines`: the claim, and that run at the actual arguments and
  source state;
* `ModuleEntryClosureContractsRefines.reachedRefines`: the claim gives the stronger claim at every
  room with `1 + room < 2 ^ 31`, for every program, runtime map, function and body.

As for the other closure claims at reached memories (`ModuleEntryClosureSpinesReachedRefines`), the
premises on the arguments (`ArgumentsReady`, the tag discriminants, `SharedValues` and
`ParametersSpines`) stay premises, and memories reached through other emitted code are not covered:
from them the claim, under its caller conditions, is the statement.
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
`ClosureContractsReachedRun program runtime projectionIds code function resultTyped arguments state
finalState result`: the Clight call of `function` from every world and memory reached with the
source state `state` from the initial memory by emitted closure placements and constructor objects
(`ClosureEntryReached` at `code`), at the runtime `runtime allocation state.heap` of that world and
source heap, with the arguments `arguments` related in that world and cast to the parameter types,
from every caller frame back to the caller, in an extended world whose final memory is related to
`finalState` with the counts at headroom 0, with the result `result` related and `resultTyped`.
-/
def ClosureContractsReachedRun (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (function : Clight.Function) (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (allocation : BlockAllocation) (memory : Memory.State) (argumentValues : List Value),
    ClosureEntryReached program code allocation state memory →
    allocation.ArgumentsRelation arguments
      argumentValues →
    ArgumentsCasted program (runtime allocation state.heap) memory
      (function.parameters.map Prod.snd) argumentValues →
    ∀ (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment
        (clightModel program (runtime allocation state.heap)))
      (callerTemps : ClightSemantics.TempEnvironment
        (clightModel program (runtime allocation state.heap)))
      (continuation : ClightSemantics.Continuation
        (clightModel program (runtime allocation state.heap)))
      (temporary : Clight.Ident),
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (runtime allocation state.heap))
          (Clight1FunctionEntry program (runtime allocation state.heap))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        AllocationStateRelation projectionIds (fun _ => False) finalAllocation
          finalState finalMemory ∧
        CountsReady 0 finalAllocation finalState finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        resultTyped result

/--
`ModuleEntryClosureContractsReachedRefines program runtime projectionIds globals P function
declaration body code keep tagged shared spines room closures applyClosure`: the closure claim
with contract calls (`ModuleEntryClosureContractsRefines`), and, at every source run of `body` that
meets the source premises of the claim on its arguments, the Clight call of `function` from every
world and memory reached with the source state from the initial memory by emitted closure
placements and constructor objects (`ClosureEntryReached` at `code`), at the runtime
`runtime allocation state.heap` of that world and source heap, with the arguments related in that
world and cast to the parameter types, from every caller frame back to the caller, in an extended
world whose final memory is related to the final source state with the counts at headroom 0, with
the result related and of the generated type of the declaration's result type. It has no further
premise on that memory, on the counts of the source state or on the tie of the world.
-/
def ModuleEntryClosureContractsReachedRefines (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (body : Code .impure) (code : Name → Value) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureContractsRefines program runtime projectionIds globals P function declaration
      body code keep tagged shared spines room closures applyClosure ∧
    ∀ arguments state entryState result bodyState,
      CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList arguments)
          state closures →
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersSpines spines state declaration.params.toList arguments →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureContractsReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result

/-- **The closure claim with contract calls at reached memories.**
`ModuleEntryClosureContractsRefines` gives `ModuleEntryClosureContractsReachedRefines` at every
room with `1 + room < 2 ^ 31`: at a reached world, source state and memory, the claim at the entry
world `allocation` and the entry heap `state.heap` runs from no reserved block, with the relation,
the counts and the closure heap relation of `ClosureEntryReached.ready`, the tie of
`MpzGhost.withWord_mpzTied` and the room of `ClosureEntryReached.countsFit`. For every program,
runtime map, function and body. -/
theorem ModuleEntryClosureContractsRefines.reachedRefines {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
    {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : ModuleEntryClosureContractsRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (fits : 1 + room < 2 ^ 31) :
    ModuleEntryClosureContractsReachedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure := by
  refine ⟨refines, ?_⟩
  intro arguments state entryState result bodyState ready discriminants sharedValues spinesReady
    typed bound execution allocation memory argumentValues reached related casted caller
    callerLocals callerTemps continuation temporary
  obtain ⟨relation, counts, closuresRelated⟩ := reached.ready projectionIds
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, finalRelation,
      finalCounts, -, value, resultTyped⟩ :=
    refines allocation state.heap arguments state entryState result bodyState ready
      (reached.countsFit fits) discriminants sharedValues spinesReady typed bound execution
      (fun _ => False) allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary trivial relation counts
      ⟨closuresRelated, fun premise listed => by
        rw [List.mem_singleton] at listed
        subst listed
        exact MpzGhost.withWord_mpzTied allocation state memory⟩
      (fun _ => False.elim) related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, finalRelation,
    finalCounts, value, resultTyped⟩

end CertiLean.EndToEnd
