/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ContractsReached
public import CertiLean.EndToEnd.Closing.Closure.SharedReached

/-!
# Calling closure contracts from shared heaps

For a generated `ModuleEntryClosureContractsLayoutRefines` certificate `h`, use
`h.1.1.sharedRun` when the caller has retained aliases of the kept arguments.
The bound covers both the increments already performed and the space needed
by the callee. The argument types, tags, sharing and spine conditions still apply.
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

variable {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
  {code : Name → Value} {closures : Bool} {increments room : Nat}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- Shared histories supply the count words. Their increment bound supplies the
remaining room required by a counted call. -/
theorem ClosureSharedReached.countsReady {roots : List CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots)
    (fits : 1 + increments + room < 2 ^ 31) :
    CountsReady room allocation state memory :=
  CountsReady.of_zero reached.ready.2.1 (reached.countsFit fits)

variable {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
  {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
  {declaration : Decl .impure} {body : Code .impure}
  {keep tagged shared : Param .impure → Bool} {spines : List (FVarId × List Nat)}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
  {arguments : List CertiLean.Runtime.Value} {entryState bodyState : CertiLean.Runtime.State}
  {result : CertiLean.Runtime.Value} {argumentValues : List Value}

/-- A closure body with contract calls runs from a shared history holding its kept
arguments. The history supplies ownership and count readiness. The MPZ ghost is
tied to the caller's own world and heap. The return preserves counts at room zero. -/
theorem ModuleEntryClosureContractsRefines.sharedRun
    (refines : ModuleEntryClosureContractsRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory
      (keptArguments keep declaration.params.toList arguments))
    (fits : 1 + increments + room < 2 ^ 31)
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program (runtime allocation state.heap) memory
      (function.parameters.map Prod.snd) argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment
      (clightModel program (runtime allocation state.heap)))
    (callerTemps : ClightSemantics.TempEnvironment
      (clightModel program (runtime allocation state.heap)))
    (continuation : ClightSemantics.Continuation
      (clightModel program (runtime allocation state.heap)))
    (temporary : Clight.Ident) :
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
        (Source.Model.leave state bodyState) finalMemory ∧
      CountsReady 0 finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type := by
  obtain ⟨relation, counts, closuresRelated⟩ := reached.ready
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, finalRelation,
      finalCounts, -, value, resultTyped⟩ :=
    refines allocation state.heap arguments state entryState result bodyState
      reached.argumentsReady (reached.countsFit fits) tags sharedValues spined typed
      bound execution (fun _ => False) allocation memory argumentValues caller callerLocals
      callerTemps continuation temporary trivial relation counts
      ⟨closuresRelated, fun premise listed => by
        rw [List.mem_singleton] at listed
        subst listed
        exact MpzGhost.withWord_mpzTied allocation state memory⟩
      (fun _ => False.elim) argumentsRelated casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, finalRelation,
    finalCounts, value, resultTyped⟩

end CertiLean.EndToEnd
