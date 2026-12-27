/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Call.Main

/-!
# Semantic contract for generated-main runtime operations

The generated process entry observes three runtime representations: successful
IO results, error IO results, and boxed `UInt32` exit codes. This module keeps
those representations abstract while requiring every generated-main runtime
operation to supply its exact external execution, observable result, and
caller-memory preservation proof.

Concrete runtime models instantiate this contract from the pinned Lean runtime
layout. Generated-main control-flow proofs consume the contract instead of
receiving unrelated external-call and preservation hypotheses at each call.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMainRuntimeContract

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- A successful or failed Lean IO result and its retained payload. -/
inductive IOResultView (Value : Type) where
  | ok (value : Value)
  | error (error : Value)

/--
One exact runtime execution together with preservation of every C-visible
dereference available to the generated caller.
-/
structure PreservingExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (arguments : List model.Value)
    (initialMemory : model.Memory) : Type where
  execution :
    GeneratedMainRuntimeExecution.ExternalExecution model context operation
      arguments initialMemory
  finalMemory_eq :
    execution.finalMemory = initialMemory
  preserves :
    ClightSemantics.MemoryPreservesDereferences model initialMemory
      execution.finalMemory

/-- A preserving execution whose result is interpreted as an exact C boolean. -/
structure BooleanExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (arguments : List model.Value)
    (initialMemory : model.Memory)
    (expected : Bool) : Type where
  preserving :
    PreservingExecution model context operation arguments initialMemory
  resultBoolean :
    model.boolValue preserving.execution.resultValue
        (operation.result context)
        preserving.execution.finalMemory =
      some expected

/-- A preserving execution returning one exact target value. -/
structure ValueExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (arguments : List model.Value)
    (initialMemory : model.Memory)
    (expected : model.Value) : Type where
  preserving :
    PreservingExecution model context operation arguments initialMemory
  result_eq :
    preserving.execution.resultValue = expected

/--
Semantic interface used by generated `main`.

`RepresentsResult` and `RepresentsUInt32` are memory-indexed because heap
objects are read through concrete CompCert memory. Runtime-owned task-manager
and diagnostic state remains behind the external-call relation.
-/
structure Contract
    (model : ClightSemantics.Model)
    (context : ToClight.Context) : Type where
  RepresentsResult :
    model.Value → model.Memory → IOResultView model.Value → Prop
  RepresentsUInt32 :
    model.Value → model.Memory → UInt32 → Prop
  resultView_unique :
    ∀ {result memory left right},
      RepresentsResult result memory left →
      RepresentsResult result memory right →
      left = right
  uint32_unique :
    ∀ {boxed memory left right},
      RepresentsUInt32 boxed memory left →
      RepresentsUInt32 boxed memory right →
      left = right
  markEndInitialization :
    ∀ memory,
      PreservingExecution model context .markEndInitialization [] memory
  initializeTaskManager :
    ∀ memory,
      PreservingExecution model context .initializeTaskManager [] memory
  finalizeTaskManager :
    ∀ memory,
      PreservingExecution model context .finalizeTaskManager [] memory
  resultIsOk_ok :
    ∀ {result memory payload},
      RepresentsResult result memory (.ok payload) →
      BooleanExecution model context .resultIsOk [result] memory true
  resultIsOk_error :
    ∀ {result memory error},
      RepresentsResult result memory (.error error) →
      BooleanExecution model context .resultIsOk [result] memory false
  resultGetValue :
    ∀ {result memory payload},
      RepresentsResult result memory (.ok payload) →
      ValueExecution model context .resultGetValue [result] memory payload
  unboxUInt32 :
    ∀ {boxed memory value},
      RepresentsUInt32 boxed memory value →
      ValueExecution model context .unboxUInt32 [boxed] memory
        (model.intValue value)
  resultShowError :
    ∀ {result memory error},
      RepresentsResult result memory (.error error) →
      PreservingExecution model context .resultShowError [result] memory

end CertiLean.EmitC.GeneratedMainRuntimeContract
