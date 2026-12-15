/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Simulation.Concrete.Call.External
import CertiLean.Simulation.Concrete.Layers.ClosureApplication
import CertiLean.Simulation.Main.RuntimeExtension

/-!
# Counted calls over added external calls

The concrete model `clightModel program runtime` reads three fields of `runtime`: its trace type,
its empty trace and its external calls. The allocator (`allocator`) and the function entry
(`Clight1FunctionEntry`) read none of them, and the casts read neither the program nor the runtime
(`ArgumentsCasted.transfer`). The interface `externalUnion runtime added` has the traces of
`runtime` and more external calls, so every Clight run over `runtime` is one over it, with each
continuation of the run mapped by `State.withGlobals` (`Steps.ofRuntimeExtension`). This module
carries the counted call facts over, for every program, runtime and set of added rules:

* `CountedClightCallRun.externalUnion`: a counted call run over `runtime` is one over
  `externalUnion runtime added`;
* `CountedCallsRefine.externalUnion`: the counted refinement of the calls of a module over
  `runtime` is one over `externalUnion runtime added`;
* `CountedCallsRefine.closureApplication`: the instance at the closure-application runtime
  `ClosureApplicationRuntimeLayer.extend program base`, whose `lean_apply_n` rules run the closure's
  code over `base`.
* `ClightCallRunAt.withExternalCall`: a call run at an invariant `good` over `runtime` is one over
  `runtime.withExternalCall externalCall` for every relation `externalCall` including the external
  calls of `runtime`;
* `ClightCallRunAt.externalUnion` and `CallsRefineAt.externalUnion`: the same for the call runs
  and the call refinements at an invariant `good` of the world, the source state and the memory
  (the invariant `MpzTied` of the contract route among them).

All results are operational refinement statements (claim level (1)), with no premise beyond the
run or the refinement over `runtime`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- A counted call run over `runtime` is a counted call run over `externalUnion runtime added`:
the Clight run moves by `Steps.ofRuntimeExtension`, at the caller continuation restricted to the
model over `runtime`. -/
theorem CountedClightCallRun.externalUnion
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop) :
    CountedClightCallRun program (externalUnion runtime added) projectionIds function
      resultTyped headroom finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary related counts valid argumentsRelated casted
  let globals :=
    clightGlobals program runtime program.input (Runtime.externalUnion runtime added).externalCall
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps
      (continuation.restrict globals) temporary related counts valid argumentsRelated
      casted.transfer
  refine ⟨resultValue, finalMemory, finalAllocation, traces, ?_, rest⟩
  rw [← ClightSemantics.Continuation.withGlobals_restrict (globals := globals) continuation]
  exact Steps.ofRuntimeExtension (base := runtime)
    (externalCall := (Runtime.externalUnion runtime added).externalCall) Or.inl steps

/-- The counted refinement of the calls of a module over `runtime` is one over
`externalUnion runtime added` (`CountedClightCallRun.externalUnion` at each call). -/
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

/-- A call run at an invariant `good` over `runtime` is one over `runtime.withExternalCall
externalCall` for every relation `externalCall` that includes the external calls of `runtime`
(`includes`): the Clight run moves by `Steps.ofRuntimeExtension`, at the caller continuation
restricted to the model over `runtime`. -/
theorem ClightCallRunAt.withExternalCall
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result)
    (externalCall :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop)
    (includes :
      ∀ {external arguments memory trace result memory'},
        runtime.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory') :
    ClightCallRunAt good program (runtime.withExternalCall externalCall) projectionIds function
      resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary related goodNow valid argumentsRelated casted
  let globals := clightGlobals program runtime program.input externalCall
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps
      (continuation.restrict globals) temporary related goodNow valid argumentsRelated
      casted.transfer
  refine ⟨resultValue, finalMemory, finalAllocation, traces, ?_, rest⟩
  rw [← ClightSemantics.Continuation.withGlobals_restrict (globals := globals) continuation]
  exact Steps.ofRuntimeExtension (base := runtime) (externalCall := externalCall) includes steps

/-- A call run at an invariant `good` over `runtime` is one over `externalUnion runtime added`
(`ClightCallRunAt.withExternalCall` at the calls of the union). -/
theorem ClightCallRunAt.externalUnion
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop) :
    ClightCallRunAt good program (externalUnion runtime added) projectionIds function
      resultTyped arguments state finalState result :=
  run.withExternalCall (Runtime.externalUnion runtime added).externalCall Or.inl

/-- The refinement of the calls of a module at an invariant `good` over `runtime` is one over
`externalUnion runtime added` (`ClightCallRunAt.externalUnion` at each call). -/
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
