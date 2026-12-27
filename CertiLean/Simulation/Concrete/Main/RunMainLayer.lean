/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.Union
public import CertiLean.Simulation.Concrete.Main.Result
public import CertiLean.Simulation.Main.RuntimeExtension

/-!
# The `lean_run_main` runtime layer

Lean's generated C `main` passes the address of its internal `run_main` callback, with `argc` and
`argv`, to `lean_run_main` (`RunMainHeaderClight`). `RunMainRuntimeLayer.Call program base
context` is the specification of that external call: `lean_run_main(f, argc, argv)` on a pointer
`f` to an internal function of `program` runs `f(argc, argv)` in the Clight model of `program`
over the runtime `base`, from the caller's memory to a return, and returns the callback's result
with the memory at that return. The rule covers callbacks whose execution has no events (every
trace is `base.emptyTrace`; the dispatcher's trace type is `Unit`), and only callbacks that call
the external functions of `base`: a callback that calls `lean_run_main` again has no transition.

`extend program base context` adds the rule to `base`. In every runtime of the form
`base.withExternalCall externalCall` that contains the calls of `base` and the rule,
`callbackExecution` runs a callback execution over `base` (`Steps.ofRuntimeExtension`) and
`externalExecution` is the `lean_run_main` call that returns its result, with the callback's
final memory (`postCallbackEq`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RunMainCallbackExecution

/--
`lean_run_main(f, argc, argv)` on a pointer `f` to the internal function `function` of `program`
returns `result` with memory `finalMemory` when the Clight call `function(argc, argv)` over
`base` runs from `memory`, with the empty continuation, to a return of `result` in
`finalMemory` and records no event.
-/
inductive Call (program : CheckedProgram) (base : Runtime.Interface)
    (context : ToClight.Context) :
    Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop
  | run {block : Block} {function : Clight.Function} {argc argv result : Value}
      {memory finalMemory : Memory.State} {traces : List base.Trace}
      (functionPointer :
        (clightModel program base).findFunctionPointer block = some (.internal function))
      (steps :
        ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
          (.calling (.internal function) [argc, argv] .stop memory) traces
          (.returning result .stop finalMemory))
      (silent : ∀ trace ∈ traces, trace = base.emptyTrace) :
      Call program base context (RunMainHeaderClight.external context)
        [.pointer block Offset.zero, argc, argv] memory base.emptyTrace result finalMemory

/-- The calls of `base` and the `lean_run_main` rule `Call program base context`. -/
def extend (program : CheckedProgram) (base : Runtime.Interface)
    (context : ToClight.Context) : Runtime.Interface :=
  externalUnion base (Call program base context)

/-- The runtime keeps the memory of the callback's return: the memories are equal. -/
def postCallbackEq (program : CheckedProgram) (runtime : Runtime.Interface) :
    PostCallbackMemoryRelation (clightModel program runtime) :=
  fun callbackMemory finalMemory => callbackMemory = finalMemory

/-- Equal memories keep every existing block. -/
theorem postCallbackEq_preservesExistingBlocks (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    PostCallbackPreservesExistingBlocks (postCallbackEq program runtime) := by
  intro callbackMemory finalMemory equal
  subst equal
  exact Memory.State.PreservesExistingBlocks.refl callbackMemory

/--
An execution over `base` of the selected callback `run_main` of `adapter`, from `memory` to a
return of `result` in `finalMemory`, as its `CallbackExecution` over every runtime
`base.withExternalCall externalCall` whose calls contain those of `base`.
-/
noncomputable def callbackExecution
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames output resolved
        runtimeBoundary context header main}
    (adapter : EntryAdapter.Certificate executable)
    {program : CheckedProgram} {base : Runtime.Interface}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (includesBase :
      ∀ {external arguments memory trace result memory'},
        base.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    {argc argv result : Value} {memory finalMemory : Memory.State} {traces : List base.Trace}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (base.withExternalCall externalCall)) adapter.program memory)
    (steps :
      ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
        (.calling (.internal adapter.runMainOccurrence.loweredFunction.function) [argc, argv]
          .stop memory)
        traces (.returning result .stop finalMemory)) :
    CallbackExecution adapter
      (Laws.Clight1FunctionEntry program (base.withExternalCall externalCall)) argc argv
      memory where
  globalLaws := globalLaws
  traces := traces
  resultValue := result
  callbackMemory := finalMemory
  steps := Steps.ofRuntimeExtension includesBase steps

/--
The `lean_run_main` call on the callback of `callbackExecution`: in a runtime that contains the
calls of `base` and the rule `Call program base context`, it returns the callback's result with
the callback's final memory.
-/
noncomputable def externalExecution
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames output resolved
        runtimeBoundary context header main}
    (adapter : EntryAdapter.Certificate executable)
    {program : CheckedProgram} {base : Runtime.Interface}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (includesBase :
      ∀ {external arguments memory trace result memory'},
        base.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    (includesRunMain :
      ∀ {external arguments memory trace result memory'},
        Call program base context external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    {argc argv result : Value} {memory finalMemory : Memory.State} {traces : List base.Trace}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program (base.withExternalCall externalCall)) adapter.program memory)
    (steps :
      ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
        (.calling (.internal adapter.runMainOccurrence.loweredFunction.function) [argc, argv]
          .stop memory)
        traces (.returning result .stop finalMemory))
    (silent : ∀ trace ∈ traces, trace = base.emptyTrace) :
    ExternalExecution (postCallbackEq program (base.withExternalCall externalCall))
      (callbackExecution adapter includesBase globalLaws steps) where
  trace := base.emptyTrace
  finalMemory := finalMemory
  externalCall :=
    includesRunMain
      (.run (adapter.runMainResolution globalLaws).functionPointer steps silent)
  postCallbackMemory := rfl

end CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer
