/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.External
public import CertiLean.Simulation.Concrete.Heap.Counted.Steps
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication
public import CertiLean.Simulation.Main.RuntimeExtension

/-!
# Counted calls over added external calls

The concrete model `clightModel program runtime` reads three fields of `runtime`: its trace type,
its empty trace and its external calls. The allocator (`allocator`) and the function entry
(`Clight1FunctionEntry`) read none of them, and the casts read neither the program nor the runtime
(`ArgumentsCasted.transfer`). The interface `externalUnion runtime added` has the traces of
`runtime` and more external calls, so every Clight run over `runtime` is one over it, with each
continuation of the run mapped by `State.withGlobals` (`Steps.ofRuntimeExtension`). This module
carries the counted call facts over, for every program, runtime and set of added rules:

* `ClightCallRunBetween.withExternalCall`: a call run from `pre` to `post` over `runtime` is one
  over `runtime.withExternalCall externalCall` for every relation `externalCall` including the
  external calls of `runtime`;
* `ClightCallRunBetween.externalUnion`: the instance at `externalUnion runtime added`, for the
  counted call runs (`CountedClightCallRun`) and the call runs at an invariant `good` of the world,
  the source state and the memory (`ClightCallRunAt`, the invariant `MpzTied` of the contract
  route among them);
* `CountedCallsRefine.externalUnion` and `CallsRefineAt.externalUnion`: the same for the counted
  call refinements and the call refinements at an invariant `good` of a module;
* `CountedCallsRefine.closureApplication`: the instance at the closure-application runtime
  `ClosureApplicationRuntimeLayer.extend program base`, whose `lean_apply_n` rules run the closure's
  code over `base`.

All results are operational refinement statements (compiler IR → C refinement), with no premise beyond the
run or the refinement over `runtime`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- A call run from `pre` to `post` over `runtime` is one over `runtime.withExternalCall
externalCall` for every relation `externalCall` that includes the external calls of `runtime`
(`includes`): the Clight run moves by `Steps.ofRuntimeExtension`, at the caller continuation
restricted to the model over `runtime`. -/
theorem ClightCallRunBetween.withExternalCall
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      ClightCallRunBetween pre post program runtime projectionIds function resultTyped arguments
        state finalState result)
    (externalCall :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop)
    (includes :
      ∀ {external arguments memory trace result memory'},
        runtime.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory') :
    ClightCallRunBetween pre post program (runtime.withExternalCall externalCall) projectionIds
      function resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary related entry valid argumentsRelated casted
  let globals := clightGlobals program runtime program.input externalCall
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps
      (continuation.restrict globals) temporary related entry valid argumentsRelated
      casted.transfer
  refine ⟨resultValue, finalMemory, finalAllocation, traces, ?_, rest⟩
  rw [← ClightSemantics.Continuation.withGlobals_restrict (globals := globals) continuation]
  exact Steps.ofRuntimeExtension (base := runtime) (externalCall := externalCall) includes steps

/-- A call run from `pre` to `post` over `runtime` is one over `externalUnion runtime added`
(`ClightCallRunBetween.withExternalCall` at the calls of the union). -/
theorem ClightCallRunBetween.externalUnion
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      ClightCallRunBetween pre post program runtime projectionIds function resultTyped arguments
        state finalState result)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop) :
    ClightCallRunBetween pre post program (externalUnion runtime added) projectionIds function
      resultTyped arguments state finalState result :=
  run.withExternalCall (Runtime.externalUnion runtime added).externalCall Or.inl

/-- The counted refinement of the calls of a module over `runtime` is one over
`externalUnion runtime added` (`ClightCallRunBetween.externalUnion` at each call). -/
theorem CountedCallsRefine.externalUnion
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (refines : CountedCallsRefine program runtime projectionIds P functions headroom calls)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop) :
    CountedCallsRefine program (externalUnion runtime added) projectionIds P functions headroom
      calls := by
  intro name arguments state finalState result call function mapped
  obtain ⟨keeps, run⟩ := refines name arguments state finalState result call function mapped
  exact ⟨keeps, run.externalUnion added⟩

/-- The counted refinement of the calls of a module over `base` is one over the
closure-application runtime `ClosureApplicationRuntimeLayer.extend program base`. -/
theorem CountedCallsRefine.closureApplication
    {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (refines : CountedCallsRefine program base projectionIds P functions headroom calls) :
    CountedCallsRefine program (ClosureApplicationRuntimeLayer.extend program base) projectionIds
      P functions headroom calls :=
  refines.externalUnion (ClosureApplicationRuntimeLayer.Call program base)

/-- The refinement of the calls of a module at an invariant `good` over `runtime` is one over
`externalUnion runtime added` (`ClightCallRunBetween.externalUnion` at each call). -/
theorem CallsRefineAt.externalUnion
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (refines : CallsRefineAt good program runtime projectionIds P functions calls)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop) :
    CallsRefineAt good program (externalUnion runtime added) projectionIds P functions calls := by
  intro name arguments state finalState result call function mapped
  obtain ⟨keeps, run⟩ := refines name arguments state finalState result call function mapped
  exact ⟨keeps, run.externalUnion added⟩

end CertiLean.CompCert.V318.Concrete.Runtime
