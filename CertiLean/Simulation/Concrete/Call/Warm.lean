/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.Ground
import CertiLean.Simulation.Concrete.Call.Module

/-!
# Calls from warm caller worlds

The claims of bodies that read statics or once cells hold from the caller worlds that satisfy a
premise at their reserved blocks: the statics are placed (`StaticValues.PlacedAt`) and the cells are
warm (`OnceStatics.Warm`). This module states the call contracts at such a premise, for a caller
whose calls reach these bodies:

* `WarmTransport warm`: the premise `warm` passes to every extension of the world and every memory
  that preserves the reserved blocks; `StaticValues.PlacedAt.warmTransport` and
  `OnceStatics.Warm.warmTransport` are its instances, and `WarmTransport.and` gives it for a
  conjunction;
* `ClightCallRunWarm warm`: `ClightCallRun` from the caller worlds that satisfy `warm`, of which
  every `ClightCallRun` is an instance (`ClightCallRun.warm`);
* `ModuleCallRunWarm warm` and `CallsRefineWarm warm`: `ModuleCallRun` and `CallsRefine` at
  `ClightCallRunWarm warm`, with `CallsRefine.warm`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The premise `warm` of caller worlds, at their reserved blocks `reserved`, passes to every
allocation that extends the world's and to every memory that preserves the `reserved` blocks. -/
def WarmTransport (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) : Prop :=
  ∀ (reserved : Block → Prop) (allocation laterAllocation : BlockAllocation)
    (memory laterMemory : Memory.State),
    warm reserved allocation memory → allocation.Extends laterAllocation →
      memory.PreservesReservedBlocks reserved laterMemory →
        warm reserved laterAllocation laterMemory

/-- `WarmTransport` of two premises gives it for their conjunction. -/
theorem WarmTransport.and {first second : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (firstTransport : WarmTransport first) (secondTransport : WarmTransport second) :
    WarmTransport fun reserved allocation memory =>
      first reserved allocation memory ∧ second reserved allocation memory :=
  fun reserved allocation laterAllocation memory laterMemory holds extends_ preserves =>
    ⟨firstTransport reserved allocation laterAllocation memory laterMemory holds.1 extends_
        preserves,
      secondTransport reserved allocation laterAllocation memory laterMemory holds.2 extends_
        preserves⟩

/-- The placement of a table of statics at the signatures of a direct context passes to later
worlds (`StaticValues.PlacedAt.transport`). -/
theorem StaticValues.PlacedAt.warmTransport (context : EmitC.Direct.Context)
    (input : Clight.ProgramInput) (statics : StaticValues) :
    WarmTransport (statics.PlacedAt context input) :=
  fun _ _ _ _ _ placed extends_ preserves => placed.transport extends_ preserves

/-- Warm once cells stay warm in later worlds (`OnceStatics.Warm.transport`). -/
theorem OnceStatics.Warm.warmTransport (input : Clight.ProgramInput) (statics : OnceStatics) :
    WarmTransport (statics.Warm input) :=
  fun _ _ _ _ _ warm extends_ preserves => warm.transport extends_ preserves

/--
`ClightCallRun` from the caller worlds that satisfy `warm` at their reserved blocks: the call of
`function` runs as `ClightCallRun` states from every caller world related to `state` in which
`warm reserved allocation memory` holds. When `warm` passes to later worlds (`WarmTransport`), it
holds again at the final world, which extends the caller's and preserves its reserved blocks.
-/
def ClightCallRunWarm (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    warm reserved allocation memory →
    (∀ block, reserved block → memory.validBlock block) →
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
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- A `ClightCallRun` runs from every caller world, so from the worlds that satisfy any premise
`warm`. -/
theorem ClightCallRun.warm {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (run : ClightCallRun program runtime projectionIds function resultTyped arguments state
      finalState result) :
    ClightCallRunWarm warm program runtime projectionIds function resultTyped arguments state
      finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation _ valid related casted =>
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation valid related casted

/-- `ModuleCallRun` at `ClightCallRunWarm warm`: a source call of `name` that `functions` maps to
a Clight function keeps every local read of the caller, and the mapped function runs it from the
caller worlds that satisfy `warm`, with a result of the type of a declaration of `P` named `name`
(`ModuleResultTyped`): `ModuleCallRunWith` at `ClightCallRunWarm warm`. -/
def ModuleCallRunWarm (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function) (name : Name)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ModuleCallRunWith (fun _ => ClightCallRunWarm warm program runtime projectionIds) P functions name
    arguments state finalState result

/-- `CallsRefine` at `ClightCallRunWarm warm`: every typed call of the call relation `calls` for
the module `P` (`typedCalls P calls`) is a `ModuleCallRunWarm warm` for `functions`:
`CallsRefineWith` at `ClightCallRunWarm warm`. -/
def CallsRefineWarm (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  CallsRefineWith (fun _ => ClightCallRunWarm warm program runtime projectionIds) P functions calls

/-- Calls that refine from every caller world refine from the worlds that satisfy any premise
`warm` (`ClightCallRun.warm` at each call, `CallsRefineWith.imp`). -/
theorem CallsRefine.warm {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (refined : CallsRefine program runtime projectionIds P functions calls) :
    CallsRefineWarm warm program runtime projectionIds P functions calls :=
  CallsRefineWith.imp refined fun _ _ _ _ _ _ _ run => ClightCallRun.warm warm run

end CertiLean.CompCert.V318.Concrete.Runtime
