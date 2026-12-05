/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Closure.VariableLetStep

/-!
# The variable-only interface of the partial-application let run

The run of a partial-application let (`PapLetRun`,
`LeanCodegen/Simulation/Concrete/Closure/LetStep.lean`) takes erased fixed arguments of a `pap`
let: it has a setup per setter, and its setter runs (`PapSetterRuns`) are at
`Laws.Clight1FunctionEntry program runtime`. In the variable-only interface the run has no setup
per setter, its setter runs take no function entry, and `PapLetRun.targetSteps` and
`PapLetRun.nonempty_resources` hold at every function entry. This module states the variable-only
resources and converts them:

* `VariablePapSetterRuns` and `VariablePapLetRun`: the inductive `PapSetterRuns` and the structure
  `PapLetRun` of the variable-only interface, renamed;
* `VariablePapSetterRuns.toPapSetterRuns`: such setter runs are current `PapSetterRuns` with no
  setup, at every function entry;
* `VariablePapLetRun.toPapLetRun`: such a run is a current `PapLetRun` with no setup, whose setter
  state, temporaries, memories and world are those of the variable-only run, and whose
  `variableSetter` holds;
* `VariablePapLetRun.targetSteps` and `VariablePapLetRun.nonempty_resources`: the statements of
  `PapLetRun.targetSteps` and `PapLetRun.nonempty_resources` in the variable-only interface, at
  every function entry, over the variable-only resources (with no premise added), from
  `PapSetterRuns.steps_append` on the converted setter runs and `PapLetRun.prefixLowering` of the
  converted run;
* the two `example`s: for a run none of whose fixed arguments is erased, the same conclusions are
  `PapLetRun.targetSteps_of_variables` and `PapLetRun.nonempty_resources_of_variables`
  (`Closure/VariableLetStep.lean`) applied to the converted run.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.ObjectRepresentationReadiness

namespace LeanCodegenTest.Body.PapLetInterface

/--
The variable-only `PapSetterRuns`: the lowered setter statements of the entries `lowered` run one
after another from `initialMemory` to `finalMemory` with the temporaries `targetTemps`, each by a
`PapSetterExecution`, with no setup and no function entry.
-/
inductive VariablePapSetterRuns
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {clightContext : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    (targetClight : Clight.Expr)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model) :
    List ((Surface.Expr × Nat) × Clight.Expr) → model.Memory → model.Memory → Type
  | nil (memory : model.Memory) :
      VariablePapSetterRuns header targetClight targetLocals targetTemps [] memory memory
  | cons {entry : (Surface.Expr × Nat) × Clight.Expr}
      {entries : List ((Surface.Expr × Nat) × Clight.Expr)}
      {memory stored finalMemory : model.Memory}
      (execution :
        PapSetterExecution header targetClight entry.1.2 entry.2 targetLocals targetTemps
          memory stored)
      (rest :
        VariablePapSetterRuns header targetClight targetLocals targetTemps entries stored
          finalMemory) :
      VariablePapSetterRuns header targetClight targetLocals targetTemps (entry :: entries)
        memory finalMemory

/-- Setter runs `runs` without setup are current `PapSetterRuns` with the empty setup
`fun _ => []`, at every function entry `functionEntry`, which keep the temporaries. -/
def VariablePapSetterRuns.toPapSetterRuns
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {clightContext : ToClight.Context}
    {header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader}
    {targetClight : Clight.Expr}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {lowered : List ((Surface.Expr × Nat) × Clight.Expr)}
    {initialMemory finalMemory : model.Memory}
    (runs :
      VariablePapSetterRuns header targetClight targetLocals targetTemps lowered initialMemory
        finalMemory)
    (functionEntry : ClightSemantics.FunctionEntry model) :
    PapSetterRuns header targetClight (fun _ => []) functionEntry targetLocals lowered
      targetTemps initialMemory targetTemps finalMemory :=
  match runs with
  | .nil memory => .nil targetTemps memory
  | .cons execution rest =>
      .cons (fun _ _ => ⟨[], .refl _⟩) execution (rest.toPapSetterRuns functionEntry)

/--
The variable-only `PapLetRun`: the run in the concrete Clight model of `program` of the emitted
code of the partial-application let `declaration` of `pap functionName arguments` from the
lowering state, the locals, the temporaries and the memory of `state`, with the setter statements
lowered without setup in `fresh.finalState` (`setterLowering`), the setter runs `setterRuns` from
`executionMemory` to `finalMemory` with the temporaries after the allocation statement, the memory
run to `finalMemory`, and the state, closure heap and result relations in
`state.allocation.extend` at `finalMemory`.
-/
structure VariablePapLetRun (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info)
    (code : Name → Value) (state : PapLetState program runtime) (declaration : LetDecl .impure)
    (arguments : Array (Arg .impure)) (values : List LeanCodegen.Runtime.Value) : Type where
  destination :
    LetLocal directContext LP64ClightContext.context state.loweringState declaration
  destinationType :
    destination.generatedLocal.binding.type =
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  lowering :
    PapLetLowering header destination source arguments
      (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
  loweredArguments : List Clight.Expr
  setterLowering :
    (ToClight.lowerStatements LP64ClightContext.context lowering.setterStatements).run
        (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState =
      .ok
        ((lowering.surfaceArguments.zipIdx.zip loweredArguments).map fun entry =>
            .sequence .skip
              (.call none
                (.variable header.setterIdentifier
                  (PartialApplicationHeaderClight.setterFunctionType LP64ClightContext.context))
                [.variable destination.generatedLocal.binding.identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                  emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2, entry.2]),
          (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState)
  executionMemory : Memory.State
  execution :
    PapAllocationExecution header destination source info.signature.params.size arguments.size
      state.locals state.temps state.memory executionMemory
  executionTrace : execution.trace = runtime.emptyTrace
  allocationFresh :
    LeanCodegen.CompCert.V318.Concrete.Closure.PapAllocationFresh execution (code functionName)
  finalMemory : Memory.State
  setterRuns :
    VariablePapSetterRuns header
      (.variable destination.generatedLocal.binding.identifier
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
      state.locals
      (state.temps.set
        (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
        execution.resultValue)
      (lowering.surfaceArguments.zipIdx.zip loweredArguments) executionMemory finalMemory
  targets : List Value
  memoryRun :
    PapLetMemoryRun program.composites state.locals code functionName info.signature.params.size
      targets state.memory finalMemory
  memoryRunBlock : memoryRun.localBlock = execution.block
  memoryRunType :
    memoryRun.type = RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  memoryRunValue : memoryRun.assignedValue = .pointer state.memory.nextBlock Offset.zero
  stateRelation :
    GeneratedFunctionStateRelation projectionIds program.composites state.locals
      state.allocation.extend
      ((state.sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (state.sourceState.allocateClosure functionName info.signature.params.size values).2)
      finalMemory
  closureRelation :
    EmbeddedClosureHeapRelation state.allocation.embedding code state.sourceState.heap
        state.memory →
      EmbeddedClosureHeapRelation state.allocation.extend.embedding code
      (state.sourceState.allocateClosure functionName info.signature.params.size values).1.heap
      finalMemory
  resultRelation :
    state.allocation.extend.ValueRelation
      (state.sourceState.allocateClosure functionName info.signature.params.size values).2
      (.pointer state.memory.nextBlock Offset.zero)

/-- A run `run` with the variable-only resources is a current `PapLetRun` with no setup
(`setupOf = fun _ => []`), whose setter state is `fresh.finalState`, whose setter runs are those of
`run` at `Laws.Clight1FunctionEntry program runtime` (`VariablePapSetterRuns.toPapSetterRuns`),
whose final temporaries are those after the allocation statement, whose memory after the stores is
`run.finalMemory` (kept by the setters, `PreservesExistingBlocks.refl`), and whose world is
`state.allocation.extend`; its `variableSetter` holds for every list of arguments. -/
def VariablePapLetRun.toPapLetRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {state : PapLetState program runtime} {declaration : LetDecl .impure}
    {arguments : Array (Arg .impure)} {values : List LeanCodegen.Runtime.Value}
    (run :
      VariablePapLetRun program runtime projectionIds header source code state declaration
        arguments values) :
    PapLetRun program runtime projectionIds header source code state declaration arguments
      values where
  destination := run.destination
  destinationType := run.destinationType
  lowering := run.lowering
  loweredArguments := run.loweredArguments
  setupOf := fun _ => []
  setupLabels := fun _ => rfl
  setterState :=
    (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState
  setterStateLocals := rfl
  setterStateVariables := rfl
  setterLowering := run.setterLowering
  executionMemory := run.executionMemory
  execution := run.execution
  executionTrace := run.executionTrace
  allocationFresh := run.allocationFresh
  setMemory := run.finalMemory
  finalTemps :=
    state.temps.set
      (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
      run.execution.resultValue
  finalMemory := run.finalMemory
  setterRuns := run.setterRuns.toPapSetterRuns (Laws.Clight1FunctionEntry program runtime)
  targets := run.targets
  memoryRun := run.memoryRun
  memoryRunBlock := run.memoryRunBlock
  memoryRunType := run.memoryRunType
  memoryRunValue := run.memoryRunValue
  preservation := Memory.State.PreservesExistingBlocks.refl _
  setStateRelation := run.stateRelation
  setResultRelation := run.resultRelation
  finalAllocation := state.allocation.extend
  extension := BlockAllocation.Extends.refl _
  sourceFrontier := rfl
  stateRelation := run.stateRelation
  closureRelation := run.closureRelation
  resultRelation := run.resultRelation
  variableSetter := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

/--
`PapLetRun.targetSteps` in the variable-only interface, over the variable-only resources `run`, at
every function entry `functionEntry`: the run takes the source sequence of the lowered allocation
statement and setter calls, followed by any statements `rest`, to the source sequence of `rest`,
with the temporaries after the allocation statement and at `run.finalMemory`, under any
continuation.
-/
theorem VariablePapLetRun.targetSteps
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceState : LeanCodegen.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List LeanCodegen.Runtime.Value}
    (run :
      VariablePapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime))
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (rest : List Clight.Statement) :
    ∃ traces,
      ClightSemantics.Steps (clightModel program runtime) functionEntry
        (.executing caller
          (Clight.Statement.sourceSeq
            ((papAllocationClightStatement header run.destination source
                info.signature.params.size arguments.size
                (LP64ClightContext.freshIdentifierSupply.certificate loweringState
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ::
              (run.lowering.surfaceArguments.zipIdx.zip run.loweredArguments).map fun entry =>
                .sequence .skip
                  (.call none
                    (.variable header.setterIdentifier
                      (PartialApplicationHeaderClight.setterFunctionType
                        LP64ClightContext.context))
                    [.variable run.destination.generatedLocal.binding.identifier
                        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                      emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2,
                      entry.2])) ++ rest))
          continuation targetLocals targetTemps targetMemory)
        traces
        (.executing caller (Clight.Statement.sourceSeq rest) continuation targetLocals
          (targetTemps.set
            (LP64ClightContext.freshIdentifierSupply.certificate loweringState
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
            run.execution.resultValue)
          run.finalMemory) := by
  obtain ⟨traces, setters⟩ :=
    (run.setterRuns.toPapSetterRuns functionEntry).steps_append rest caller continuation
  exact ⟨_, ClightSemantics.Steps.sourceSeq_head caller _ _ continuation targetLocals targetTemps
    targetMemory _ _ (by simp [papAllocationClightStatement])
    ((run.execution.steps _ functionEntry caller _).trans
      ((ClightSemantics.Steps.skip_afterSourceSeq caller _ continuation targetLocals _
        run.executionMemory).trans setters))⟩

/--
`PapLetRun.nonempty_resources` in the variable-only interface, over the variable-only resources
`run`: the recursive edge of the partial-application let `let x := pap f ys; next`, which is not a
tail call (`notTail`): for a source step `valueStep` of the let to the allocation of the closure of
`f` over `values`, and a basic-block simulation `child` of `next` at any function entry, with
Clight tail `clightTail` from the lowering state and the temporaries after the allocation
statement, at `run.finalMemory`, for the source state after `x := pap f ys`, the let has the
resources of an ordinary-let edge (`Resources.ordinaryLet`) from the lowering state, locals,
temporaries and memory of the run.
-/
theorem VariablePapLetRun.nonempty_resources
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceState : LeanCodegen.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List LeanCodegen.Runtime.Value}
    {resultRelation :
      ExecResult (LeanCodegen.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {next : Code .impure}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (run :
      VariablePapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (valueStep :
      EvalLet (LeanCodegen.Runtime.model primitives) sourceState declaration.type
        declaration.value
        (sourceState.allocateClosure functionName info.signature.params.size values).1
        (sourceState.allocateClosure functionName info.signature.params.size values).2)
    (child :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        LP64ClightContext.context
        (LP64ClightContext.freshIdentifierSupply.certificate loweringState
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState
        functionEntry function continuation targetLocals
        (targetTemps.set
          (LP64ClightContext.freshIdentifierSupply.certificate loweringState
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
          run.execution.resultValue)
        run.finalMemory sourceJoins
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
          declaration.fvarId
          (sourceState.allocateClosure functionName info.signature.params.size values).2)
        next sourceResult clightTail) :
    Nonempty
      (RecursiveSimulation.BasicBlockSuccessor.Resources
        (initialLoweringState := loweringState) (initialLocals := targetLocals)
        (initialTemps := targetTemps) (initialMemory := targetMemory)
        (.ordinaryLet notTail) child (.letStep valueStep child.sourceExecution)) := by
  obtain ⟨_, steps⟩ :=
    run.targetSteps functionEntry function continuation (child.clightStatements ++ clightTail)
  exact
    ⟨RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet notTail
      run.lowering.prefixEmission run.toPapLetRun.prefixLowering valueStep child
      (by
        simpa only [List.append_assoc, VariablePapLetRun.toPapLetRun, Clight.Statement.makeSeq,
          Clight.Statement.makeSeqFrom] using steps)⟩

/-- For a run with the variable-only resources none of whose fixed arguments is erased, the
conclusion of `VariablePapLetRun.targetSteps` is `PapLetRun.targetSteps_of_variables` of the
converted run. -/
example
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceState : LeanCodegen.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List LeanCodegen.Runtime.Value}
    (run :
      VariablePapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (variables : Arg.erased ∉ arguments.toList)
    (functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime))
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (rest : List Clight.Statement) :
    ∃ traces,
      ClightSemantics.Steps (clightModel program runtime) functionEntry
        (.executing caller
          (Clight.Statement.sourceSeq
            ((papAllocationClightStatement header run.destination source
                info.signature.params.size arguments.size
                (LP64ClightContext.freshIdentifierSupply.certificate loweringState
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ::
              (run.lowering.surfaceArguments.zipIdx.zip run.loweredArguments).map fun entry =>
                .sequence .skip
                  (.call none
                    (.variable header.setterIdentifier
                      (PartialApplicationHeaderClight.setterFunctionType
                        LP64ClightContext.context))
                    [.variable run.destination.generatedLocal.binding.identifier
                        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                      emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2,
                      entry.2])) ++ rest))
          continuation targetLocals targetTemps targetMemory)
        traces
        (.executing caller (Clight.Statement.sourceSeq rest) continuation targetLocals
          (targetTemps.set
            (LP64ClightContext.freshIdentifierSupply.certificate loweringState
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
            run.execution.resultValue)
          run.finalMemory) :=
  run.toPapLetRun.targetSteps_of_variables variables functionEntry caller continuation rest

/-- For a run with the variable-only resources none of whose fixed arguments is erased, the
conclusion of `VariablePapLetRun.nonempty_resources` is
`PapLetRun.nonempty_resources_of_variables` of the converted run. -/
example
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceState : LeanCodegen.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List LeanCodegen.Runtime.Value}
    {resultRelation :
      ExecResult (LeanCodegen.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {next : Code .impure}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (run :
      VariablePapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (variables : Arg.erased ∉ arguments.toList)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (valueStep :
      EvalLet (LeanCodegen.Runtime.model primitives) sourceState declaration.type
        declaration.value
        (sourceState.allocateClosure functionName info.signature.params.size values).1
        (sourceState.allocateClosure functionName info.signature.params.size values).2)
    (child :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        LP64ClightContext.context
        (LP64ClightContext.freshIdentifierSupply.certificate loweringState
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState
        functionEntry function continuation targetLocals
        (targetTemps.set
          (LP64ClightContext.freshIdentifierSupply.certificate loweringState
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
          run.execution.resultValue)
        run.finalMemory sourceJoins
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
          declaration.fvarId
          (sourceState.allocateClosure functionName info.signature.params.size values).2)
        next sourceResult clightTail) :
    Nonempty
      (RecursiveSimulation.BasicBlockSuccessor.Resources
        (initialLoweringState := loweringState) (initialLocals := targetLocals)
        (initialTemps := targetTemps) (initialMemory := targetMemory)
        (.ordinaryLet notTail) child (.letStep valueStep child.sourceExecution)) :=
  run.toPapLetRun.nonempty_resources_of_variables variables notTail valueStep child

end LeanCodegenTest.Body.PapLetInterface
