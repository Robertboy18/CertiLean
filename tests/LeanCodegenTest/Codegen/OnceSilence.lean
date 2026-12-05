/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Codegen.Once
import LeanCodegen.Simulation.Concrete.Body.OnceCold
import LeanCodegen.Tactic.Axioms

/-!
# The silence of a once initializer

`OnceColdRuntimeLayer.InitSilent program runtime function` is the premise of the cold path of
`lean_obj_once_cold` that the initializer of a once cell emits no event. It quantifies over the
runs of a call of `function` from a caller frame whose own continuation is empty (`.stop`), so it
constrains the initializer's own execution and no step of a caller after the return.
This module checks both directions at the trace type `Nat` of `emitRuntime`, where 0 is the empty
trace and every external call emits the event 1.

`quietInit` (`void init(void) {}`) is silent (`quietInit_initSilent`), although a caller that
emits after the call exists: from the caller continuation `.sequence emit .stop`, the call of
`quietInit` returns and the caller's `emit` gives the trace 1 (`quietInit_callerEmits`). The
stronger shape `EveryContinuationSilent`, quantified over every caller continuation, therefore
rejects the silent `quietInit` (`not_quietInit_everyContinuationSilent`). `noisyInit`
(`void init(void) { emit(); }`) emits by itself and is not silent
(`not_noisyInit_initSilent`).
-/

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegenTest.Codegen.Once

namespace LeanCodegenTest.Codegen.OnceSilence

/-- A runtime with a nontrivial trace type: the traces are the natural numbers, 0 is the empty
trace, and every external call emits the event 1 and leaves the memory as it is. -/
def emitRuntime : Runtime.Interface where
  Trace := Nat
  emptyTrace := 0
  externalCall := fun _ _ memory trace _ memory' => trace = 1 ∧ memory' = memory

/-- The statement `emit();`, a call of the external `emit` with no argument and no result. -/
def emit : Clight.Statement :=
  .builtin none (.external "emit" { arguments := [], result := .void }) [] []

/-- `void init(void) {}`: an initializer that emits no event. -/
def quietInit : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := []
  body := .skip

/-- `void init(void) { emit(); }`: an initializer that emits the event 1. -/
def noisyInit : Clight.Function :=
  { quietInit with body := emit }

/-- A stronger shape of `InitSilent`: silence of every run of a call of `function`
from every caller frame, including the steps of the caller after the return. -/
def EveryContinuationSilent (program : CheckedProgram) (runtime : Runtime.Interface)
    (function : Clight.Function) : Prop :=
  ∀ (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (memory : Memory.State) (traces : List runtime.Trace)
    (later : ClightSemantics.State (clightModel program runtime)),
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces later →
      ∀ trace ∈ traces, trace = runtime.emptyTrace

/-- The Clight1 entry of a function without parameters, automatic variables or temporaries: the
empty local environment and memory unchanged. -/
theorem entry_of_empty (function : Clight.Function) (parameters : function.parameters = [])
    (variables : function.variables = []) (temporaries : function.temporaries = [])
    (memory : Memory.State) :
    Clight1FunctionEntry onceProgram emitRuntime function [] memory
      (ClightSemantics.emptyLocalEnvironment _)
      (ClightSemantics.emptyTempEnvironment _) memory := by
  refine .intro memory ?_ ?_ ?_ ?_
  · rw [parameters, variables]; exact List.nodup_nil
  · rw [parameters, variables]; exact .nil _ _
  · rw [parameters]; exact .nil _
  · rw [temporaries]; rfl

/-- `quietInit` is silent: a run of its call from a caller frame with the empty continuation is
the entry, the exit of the empty body, the return into the caller and the caller's exit, four
steps with the empty trace, after which no step leaves. -/
theorem quietInit_initSilent :
    OnceColdRuntimeLayer.InitSilent onceProgram emitRuntime quietInit := by
  intro caller temporary callerLocals callerTemps memory traces later steps
  rcases steps with _ | ⟨enter, steps⟩
  · exact fun _ member => nomatch member
  cases enter
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨exit, steps⟩
  · exact fun _ member => nomatch member
  cases exit
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨back, steps⟩
  · exact fun _ member => nomatch member
  cases back
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨callerExit, steps⟩
  · exact fun _ member => nomatch member
  cases callerExit
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨stuck, steps⟩
  · exact fun _ member => nomatch member
  cases stuck

/-- From the caller continuation `.sequence emit .stop`, the call of `quietInit` enters, exits,
returns, and the caller's `emit` gives the trace 1. -/
theorem quietInit_callerEmits (caller : Clight.Function) (temporary : Clight.Ident)
    (memory : Memory.State) :
    ClightSemantics.Steps (clightModel onceProgram emitRuntime)
        (Clight1FunctionEntry onceProgram emitRuntime)
        (.calling (.internal quietInit) []
          (.call (some temporary) caller (ClightSemantics.emptyLocalEnvironment _)
            (ClightSemantics.emptyTempEnvironment _) (.sequence emit .stop)) memory)
        ([0, 0, 0, 0, 1] : List Nat)
        (.executing caller .skip .stop (ClightSemantics.emptyLocalEnvironment _)
          (ClightSemantics.setOptionalTemp (some temporary) .undefined
            (ClightSemantics.emptyTempEnvironment _)) memory) :=
  .cons (.internalFunction (entry_of_empty quietInit rfl rfl rfl memory))
    (.cons (.skipCall trivial rfl)
      (.cons .returnState
        (.cons .skipSequence
          (.cons (.builtin (resultValue := Value.undefined) .nil ⟨rfl, rfl⟩) (.refl _)))))

/-- The stronger shape of the silence premise rejects the silent `quietInit`: the run
`quietInit_callerEmits` from the caller continuation `.sequence emit .stop` has the trace 1. -/
theorem not_quietInit_everyContinuationSilent :
    ¬ EveryContinuationSilent onceProgram emitRuntime quietInit := fun silent =>
  Nat.one_ne_zero
    (silent quietInit .one _ _ _ Memory.empty _ _
      (quietInit_callerEmits quietInit .one Memory.empty) _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))))))

/-- `noisyInit` is not silent: from the caller continuation `.stop`, its entry and its `emit`
give the trace 1. -/
theorem not_noisyInit_initSilent :
    ¬ OnceColdRuntimeLayer.InitSilent onceProgram emitRuntime noisyInit := fun silent =>
  Nat.one_ne_zero
    (silent quietInit .one (ClightSemantics.emptyLocalEnvironment _)
      (ClightSemantics.emptyTempEnvironment _) Memory.empty _ _
      (.cons (.internalFunction (entry_of_empty noisyInit rfl rfl rfl Memory.empty))
        (.cons (.builtin (resultValue := Value.undefined) .nil ⟨rfl, rfl⟩) (.refl _)))
      _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms entry_of_empty quietInit_initSilent quietInit_callerEmits
  not_quietInit_everyContinuationSilent not_noisyInit_initSilent

end LeanCodegenTest.Codegen.OnceSilence
