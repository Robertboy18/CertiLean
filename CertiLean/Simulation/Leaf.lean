/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Relation
import CertiLean.Simulation.Block.Call

/-!
# Terminal edges

The `return` and `unreachable` edges: their recursive execution leaves, the
generated-body certificates of the two terminals, and the static execution facts of
the call to `lean_internal_panic_unreachable`.
-/
/-!
## Terminal generated-body providers

This module constructs exact generated-body certificates for the two terminal
impure LCNF instructions: `return` and `unreach`.

Both instructions have an empty declaration prefix and an empty
join-point suffix. `GeneratedCodeBodySimulation.ofNoDeclarationsOrJoins`
turns those two exact emitter facts and a checked basic-block simulation into
the complete `Direct.emitCode` body certificate. The instruction-specific
resource structures then retain only the concrete runtime and Clight facts
needed to build that basic-block simulation.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

universe u

/--
Wrap a checked basic block as the complete generated `emitCode` body when the
emitter generates neither declarations nor nested join labels.
-/
def GeneratedCodeBodySimulation.ofNoDeclarationsOrJoins
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult)
    (declarationsEmission :
      Direct.declareVariables directContext code = .ok [])
    (joinsEmission :
      Direct.emitJoinPoints directContext code = .ok []) :
    GeneratedCodeBodySimulation simulation where
  body :=
    .codeBlock simulation.surfaceStatements
  labelBodyStatements :=
    [Clight.Statement.sourceSeq simulation.clightStatements]
  bodyInitialLoweringState :=
    initialLoweringState
  bodyFinalLoweringState :=
    { simulation.finalLoweringState with
      locals := initialLoweringState.locals }
  surfaceDeclarations :=
    []
  surfaceJoins :=
    []
  clightDeclarations :=
    []
  joinsFinalLoweringState :=
    simulation.finalLoweringState
  bodyEmission := by
    simp [Direct.emitCode, declarationsEmission, simulation.emission,
      joinsEmission, Bind.bind, Pure.pure, Except.bind, Except.pure]
  bodyLowering := by
    apply lowerStatements_singleton
    simp [ToClight.lowerStatement, simulation.lowering]
    rfl
  declarationsEmission :=
    declarationsEmission
  declarationsLowering := by
    rw [ToClight.lowerStatements]
    rfl
  joinsEmission :=
    joinsEmission
  joinsLowering := by
    rw [ToClight.lowerStatements]
    rfl

/-- Concrete runtime and Clight resources for one terminal return. -/
structure ReturnLeafResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (fvarId : Lean.FVarId)
    (sourceValue : rt.Value) : Type where
  binding : ToClight.LocalBinding
  targetMemory : model.Memory
  sourceName : String
  sourceType : Surface.CType
  expressionValue : model.Value
  targetValue : model.Value
  sourceRead :
    rt.read sourceState fvarId = some sourceValue
  emitterLocal :
    directContext.local fvarId =
      .ok (.local sourceName sourceType)
  loweringLocal :
    ToClight.findLocal? sourceName loweringState.locals =
      some binding
  evaluation :
    ClightSemantics.EvalExpr model
      entryLocals entryTemps outerMemory
      (ToClight.decayArray (ToClight.localExpr binding))
      expressionValue
  cast :
    model.cast expressionValue
        (ToClight.decayArray
          (ToClight.localExpr binding)).typeOf
        lowered.function.returnType outerMemory =
      some targetValue
  freeLocals :
    model.freeLocals
      (model.blocksOfLocals entryLocals)
      outerMemory targetMemory
  resultRelated :
    resultRelation
      (.returned sourceValue sourceState)
      (.returning targetValue
        continuation.callContinuation targetMemory)

/--
Build the exact-result basic-block simulation for a return leaf, followed by
the Clight statements `clightTail`, which the return never reaches.
-/
def ReturnLeafResources.simulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {fvarId : Lean.FVarId}
    {sourceValue : rt.Value}
    (resources :
      ReturnLeafResources resultRelation directContext clightContext
        loweringState functionEntry lowered continuation entryLocals
        entryTemps outerMemory sourceJoins sourceState fvarId
        sourceValue)
    (clightTail : List Clight.Statement := []) :
    BasicBlockSimulation
      (PinnedResultRelation resultRelation
        (.returned sourceValue sourceState))
      directContext clightContext loweringState functionEntry
      lowered.function continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.return fvarId)
      (.returned sourceValue sourceState) clightTail :=
  returnSimulation
    (PinnedResultRelation resultRelation
      (.returned sourceValue sourceState))
    directContext clightContext loweringState resources.binding
    functionEntry lowered.function continuation clightTail sourceJoins
    sourceState
    entryLocals entryTemps outerMemory resources.targetMemory fvarId
    resources.sourceName resources.sourceType sourceValue
    resources.expressionValue resources.targetValue resources.sourceRead
    resources.emitterLocal resources.loweringLocal resources.evaluation
    resources.cast resources.freeLocals
    ⟨rfl, resources.resultRelated⟩

/--
Build the recursive derivation for a terminal return, followed by the Clight
statements `clightTail`.
-/
def ReturnLeafResources.recursive
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {fvarId : Lean.FVarId}
    {sourceValue : rt.Value}
    (resources :
      ReturnLeafResources resultRelation directContext clightContext
        loweringState functionEntry lowered continuation entryLocals
        entryTemps outerMemory sourceJoins sourceState fvarId
        sourceValue)
    (clightTail : List Clight.Statement := []) :
    RecursiveSimulation.RecursiveBasicBlockSimulation
      (PinnedResultRelation resultRelation
        (.returned sourceValue sourceState))
      directContext clightContext loweringState functionEntry
      lowered.function continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.return fvarId)
      (.returned sourceValue sourceState) clightTail where
  simulation :=
    resources.simulation clightTail
  derivation :=
    .return (resources.simulation clightTail)

/--
Generated-body resources for one return, including alignment with the
independently checked emitted function start.
-/
structure ReturnBodyResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (fvarId : Lean.FVarId)
    (sourceValue : rt.Value)
    (emitted :
      EmittedFunctionStartPlacement directContext (.return fvarId)
        clightContext lowered continuation) : Type where
  leaf :
    ReturnLeafResources resultRelation directContext clightContext
      loweringState functionEntry lowered continuation entryLocals
      entryTemps outerMemory sourceJoins sourceState fvarId sourceValue
  bodyInitialLoweringState_eq :
    loweringState = emitted.bodyInitialLoweringState

/-- Convert concrete return resources to an exact generated-body certificate. -/
def ReturnBodyResources.toBodyCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {fvarId : Lean.FVarId}
    {sourceValue : rt.Value}
    {emitted :
      EmittedFunctionStartPlacement directContext (.return fvarId)
        clightContext lowered continuation}
    (resources :
      ReturnBodyResources resultRelation directContext clightContext
        loweringState functionEntry lowered continuation entryLocals
        entryTemps outerMemory sourceJoins sourceState fvarId sourceValue
        emitted) :
    BodyCertificate resultRelation directContext clightContext
      functionEntry lowered continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.return fvarId)
      (.returned sourceValue sourceState) emitted where
  basicInitialLoweringState :=
    loweringState
  bodyTail :=
    []
  recursive :=
    resources.leaf.recursive
  generated :=
    GeneratedCodeBodySimulation.ofNoDeclarationsOrJoins
      resources.leaf.simulation
      (by simp [Direct.declareVariables, Pure.pure, Except.pure])
      (by simp [Direct.emitJoinPoints, Pure.pure, Except.pure])
  bodyInitialLoweringState_eq :=
    resources.bodyInitialLoweringState_eq

/--
A return provider supplies concrete terminal resources for every source value
read by the actual source execution and every reachable target entry memory.
-/
def ReturnResourceProvider
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (fvarId : Lean.FVarId)
    (emitted :
      EmittedFunctionStartPlacement directContext (.return fvarId)
        clightContext lowered continuation)
    (entryResources : model.Memory → Sort u) : Sort (max u 1) :=
  ∀ (sourceValue : rt.Value),
    rt.read sourceState fvarId = some sourceValue →
      ∀ outerMemory,
        entryResources outerMemory →
          ReturnBodyResources resultRelation directContext clightContext
            loweringState functionEntry lowered continuation entryLocals
            entryTemps outerMemory sourceJoins sourceState fvarId
            sourceValue emitted

/--
Invert a return execution whose result is already known to be returned.

The result state must be the source state, and the returned value is exactly
the value read from the return variable.
-/
private theorem returnExecution_returned
    {rt : RuntimeModel}
    {sourceJoins : JoinEnv}
    {sourceState resultState : rt.State}
    {fvarId : Lean.FVarId}
    {sourceValue : rt.Value}
    (execution :
      Exec rt sourceJoins sourceState (.return fvarId)
        (.returned sourceValue resultState)) :
    resultState = sourceState ∧
      rt.read sourceState fvarId = some sourceValue := by
  cases execution with
  | «return» sourceRead =>
      exact ⟨rfl, sourceRead⟩

/-- A return instruction cannot produce an unreachable source result. -/
private theorem returnExecution_not_unreachable
    {rt : RuntimeModel}
    {sourceJoins : JoinEnv}
    {sourceState resultState : rt.State}
    {fvarId : Lean.FVarId}
    (execution :
      Exec rt sourceJoins sourceState (.return fvarId)
        (.unreachable resultState)) :
    False := by
  cases execution

/-- Lift concrete return resources to the universal body-provider interface. -/
def ReturnResourceProvider.toUniversalBodyProvider
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {fvarId : Lean.FVarId}
    {emitted :
      EmittedFunctionStartPlacement directContext (.return fvarId)
        clightContext lowered continuation}
    {entryResources : model.Memory → Sort u}
    (provider :
      ReturnResourceProvider resultRelation directContext clightContext
        loweringState functionEntry lowered continuation entryLocals
        entryTemps sourceJoins sourceState fvarId emitted entryResources) :
    UniversalBodyProvider resultRelation directContext clightContext
      functionEntry lowered continuation entryLocals entryTemps sourceJoins
      sourceState (.return fvarId) emitted entryResources := by
  intro sourceResult sourceExecution outerMemory resources
  cases sourceResult with
  | returned sourceValue resultState =>
      have result := returnExecution_returned sourceExecution
      cases result.1
      exact
        (provider sourceValue result.2 outerMemory resources)
          |>.toBodyCertificate
  | unreachable resultState =>
      exact False.elim
        (returnExecution_not_unreachable sourceExecution)

/--
Static Clight facts for one terminal unreachable call: the checked lowering of
the emitted call to `lean_internal_panic_unreachable`, the classification and
evaluation of the called expression and of its empty argument list at the entry
memory, the lookup of the external function, and the result relation at the
Clight state that calls it. The runtime function is noreturn, so no field
describes the call's return.
-/
structure UnreachableLeafResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (type : Lean.Expr) : Type where
  functionLoweringState : ToClight.State
  finalLoweringState : ToClight.State
  clightFunction : Clight.Expr
  clightArguments : List Clight.Expr
  argumentTypes : List Clight.CType
  resultType : Clight.CType
  convention : Clight.CallingConvention
  external : Clight.ExternalFunction
  functionValue : model.Value
  argumentValues : List model.Value
  functionLowering :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunction
        "lean_internal_panic_unreachable" .void [])).run
        initialLoweringState =
      .ok
        ({ setup := [], value := clightFunction },
          functionLoweringState)
  argumentsLowering :
    (ToClight.lowerExprList clightContext []).run
        functionLoweringState =
      .ok (([], clightArguments), finalLoweringState)
  classification :
    model.classifyFunction clightFunction.typeOf =
      some (argumentTypes, resultType, convention)
  functionEvaluation :
    ClightSemantics.EvalExpr model entryLocals entryTemps
      outerMemory clightFunction functionValue
  argumentsEvaluation :
    ClightSemantics.EvalExprList model entryLocals entryTemps
      outerMemory clightArguments argumentTypes argumentValues
  functionLookup :
    model.findFunction functionValue =
      some (.external external argumentTypes resultType convention)
  resultRelated :
    resultRelation (.unreachable sourceState)
      (.calling (.external external argumentTypes resultType convention)
        argumentValues
        (.call none lowered.function entryLocals entryTemps continuation)
        outerMemory)

/-- Build the exact-result basic-block simulation for an unreachable leaf. -/
def UnreachableLeafResources.simulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {type : Lean.Expr}
    (resources :
      UnreachableLeafResources resultRelation directContext clightContext
        initialLoweringState functionEntry lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState type) :
    BasicBlockSimulation
      (PinnedResultRelation resultRelation (.unreachable sourceState))
      directContext clightContext initialLoweringState functionEntry
      lowered.function continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.unreach type) (.unreachable sourceState) :=
  BasicBlockSimulation.unreachableExternalCall
    (PinnedResultRelation resultRelation (.unreachable sourceState))
    directContext clightContext initialLoweringState
    resources.functionLoweringState resources.finalLoweringState
    functionEntry lowered.function continuation entryLocals entryTemps
    outerMemory sourceJoins sourceState type
    resources.clightFunction resources.clightArguments
    resources.argumentTypes resources.resultType resources.convention
    resources.external resources.functionValue
    resources.argumentValues resources.functionLowering
    resources.argumentsLowering resources.classification
    resources.functionEvaluation resources.argumentsEvaluation
    resources.functionLookup
    ⟨rfl, resources.resultRelated⟩

/-- Build the recursive derivation for a terminal unreachable instruction. -/
def UnreachableLeafResources.recursive
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {type : Lean.Expr}
    (resources :
      UnreachableLeafResources resultRelation directContext clightContext
        initialLoweringState functionEntry lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState type) :
    RecursiveSimulation.RecursiveBasicBlockSimulation
      (PinnedResultRelation resultRelation (.unreachable sourceState))
      directContext clightContext initialLoweringState functionEntry
      lowered.function continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.unreach type) (.unreachable sourceState) where
  simulation :=
    resources.simulation
  derivation :=
    .unreachable resources.simulation

/--
Generated-body resources for one unreachable instruction, including
alignment with the independently checked emitted function start.
-/
structure UnreachableBodyResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (type : Lean.Expr)
    (emitted :
      EmittedFunctionStartPlacement directContext (.unreach type)
        clightContext lowered continuation) : Type where
  leaf :
    UnreachableLeafResources resultRelation directContext clightContext
      initialLoweringState functionEntry lowered continuation entryLocals
      entryTemps outerMemory sourceJoins sourceState type
  bodyInitialLoweringState_eq :
    initialLoweringState = emitted.bodyInitialLoweringState

/--
Convert concrete unreachable resources to an exact generated-body
certificate.
-/
def UnreachableBodyResources.toBodyCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {type : Lean.Expr}
    {emitted :
      EmittedFunctionStartPlacement directContext (.unreach type)
        clightContext lowered continuation}
    (resources :
      UnreachableBodyResources resultRelation directContext clightContext
        initialLoweringState functionEntry lowered continuation entryLocals
        entryTemps outerMemory sourceJoins sourceState type emitted) :
    BodyCertificate resultRelation directContext clightContext
      functionEntry lowered continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.unreach type) (.unreachable sourceState)
      emitted where
  basicInitialLoweringState :=
    initialLoweringState
  bodyTail :=
    []
  recursive :=
    resources.leaf.recursive
  generated :=
    GeneratedCodeBodySimulation.ofNoDeclarationsOrJoins
      resources.leaf.simulation
      (by simp [Direct.declareVariables, Pure.pure, Except.pure])
      (by simp [Direct.emitJoinPoints, Pure.pure, Except.pure])
  bodyInitialLoweringState_eq :=
    resources.bodyInitialLoweringState_eq

/--
An unreachable provider supplies the static call resources for every reachable
target entry memory.
-/
def UnreachableResourceProvider
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (type : Lean.Expr)
    (emitted :
      EmittedFunctionStartPlacement directContext (.unreach type)
        clightContext lowered continuation)
    (entryResources : model.Memory → Sort u) : Sort (max u 1) :=
  ∀ outerMemory,
    entryResources outerMemory →
      UnreachableBodyResources resultRelation directContext clightContext
        initialLoweringState functionEntry lowered continuation entryLocals
        entryTemps outerMemory sourceJoins sourceState type emitted

/-- An unreachable instruction can only retain its initial source state. -/
private theorem unreachableExecution_unreachable
    {rt : RuntimeModel}
    {sourceJoins : JoinEnv}
    {sourceState resultState : rt.State}
    {type : Lean.Expr}
    (execution :
      Exec rt sourceJoins sourceState (.unreach type)
        (.unreachable resultState)) :
    resultState = sourceState := by
  cases execution
  rfl

/-- An unreachable instruction cannot produce a returned source result. -/
private theorem unreachableExecution_not_returned
    {rt : RuntimeModel}
    {sourceJoins : JoinEnv}
    {sourceState resultState : rt.State}
    {type : Lean.Expr}
    {sourceValue : rt.Value}
    (execution :
      Exec rt sourceJoins sourceState (.unreach type)
        (.returned sourceValue resultState)) :
    False := by
  cases execution

/--
Lift concrete unreachable resources to the universal body-provider
interface.
-/
def UnreachableResourceProvider.toUniversalBodyProvider
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {type : Lean.Expr}
    {emitted :
      EmittedFunctionStartPlacement directContext (.unreach type)
        clightContext lowered continuation}
    {entryResources : model.Memory → Sort u}
    (provider :
      UnreachableResourceProvider resultRelation directContext clightContext
        initialLoweringState functionEntry lowered continuation entryLocals
        entryTemps sourceJoins sourceState type emitted entryResources) :
    UniversalBodyProvider resultRelation directContext clightContext
      functionEntry lowered continuation entryLocals entryTemps sourceJoins
      sourceState (.unreach type) emitted entryResources := by
  intro sourceResult sourceExecution outerMemory resources
  cases sourceResult with
  | returned sourceValue resultState =>
      exact False.elim
        (unreachableExecution_not_returned sourceExecution)
  | unreachable resultState =>
      have state_eq :=
        unreachableExecution_unreachable sourceExecution
      cases state_eq
      exact
        (provider outerMemory resources)
          |>.toBodyCertificate

end CertiLean.EmitC.Simulation

/-!
## Static execution facts for the generated unreachable call

The LCNF unreachable terminator emits a direct call to
`lean_internal_panic_unreachable()`. This module derives every static premise
of that Clight call from checked lowering, reconstructed-header membership,
complete-program assembly, and function-entry local allocation. These facts
reach the Clight state that calls the external function; the function is
noreturn, so no runtime fact about its return is needed.
-/

namespace CertiLean.EmitC.UnreachableExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The exact generated function designator after Clight lowering. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  .variable header.identifier GeneratedMain.voidNoArgumentFunctionType

/-- The exact CompCert external payload retained by the runtime header. -/
def external (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context UnreachableHeaderClight.name
    (ToClight.externalSignature [] .void
      Clight.defaultCallingConvention)

/-- The C type `void (void)` of `lean_internal_panic_unreachable` lowers to the Clight function
type `GeneratedMain.voidNoArgumentFunctionType` in every context. -/
theorem functionType_lowering
    (context : ToClight.Context) :
    ToClight.ofType context (.function .void []) =
      .ok GeneratedMain.voidNoArgumentFunctionType := by
  simp [ToClight.ofType, ToClight.ofTypes, GeneratedMain.voidNoArgumentFunctionType,
    Pure.pure, Except.pure, Bind.bind, Except.bind]

/--
The generated runtime function expression lowers to the exact header atom and
does not change lowering state.
-/
theorem lowerFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunction
        UnreachableHeaderClight.name .void [])).run state =
      .ok
        ({ setup := []
           value := functionExpression header },
          state) := by
  simpa [Direct.runtimeFunction, functionExpression, GeneratedMain.voidNoArgumentFunctionType,
    UnreachableHeaderClight.spec, ToClight.decayArray,
    Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      UnreachableHeaderClight.name (.function .void [])
      header.identifier GeneratedMain.voidNoArgumentFunctionType
      (by simpa [UnreachableHeaderClight.spec] using header.identifier_eq)
      (functionType_lowering context))

/-- Empty generated call arguments lower without changing state. -/
theorem lowerArguments
    (context : ToClight.Context)
    (state : ToClight.State) :
    (ToClight.lowerExprList context []).run state =
      .ok (([], []), state) := by
  rw [ToClight.lowerExprList]
  rfl

/-- Empty generated call arguments evaluate to the empty value list. -/
theorem evaluateArguments
    {model : ClightSemantics.Model}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ClightSemantics.EvalExprList model locals temps memory [] [] [] :=
  .nil

/-- The runtime header's definition of the unreachable function is the external `external context`
with no parameter and the `void` result, under the default calling convention. -/
theorem fundef_eq_external
    (context : ToClight.Context) :
    RuntimeHeaderClight.externalFundef context (UnreachableHeaderClight.spec context) =
      .external (external context) [] .void
        Clight.defaultCallingConvention := by
  rfl

/--
A resolved direct-call target whose callee is the exact unreachable
declaration retained from the reconstructed runtime header.
-/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (context : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.identifier [] .void Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef context (UnreachableHeaderClight.spec context)

/--
Complete-program assembly resolves the exact unreachable declaration at the
current memory, provided the caller has no local at its global atom.
-/
def resolvedTarget
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.identifier = none) :
    ResolvedTarget model locals temps memory context header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.member
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (RuntimeHeaderClight.externalFundef_type context (UnreachableHeaderClight.spec context))
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Function-entry allocation discharges local non-shadowing from static absence
of the unreachable runtime atom in the generated function declarations.
-/
def resolvedTarget_of_function_entry
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      header.identifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedTarget model locals temps memory context header :=
  resolvedTarget certified header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.EmitC.UnreachableExecution
