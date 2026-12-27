/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Deterministic
public import CertiLean.Simulation.Concrete.Closure.LetStep

/-!
# The partial-application let with variable arguments at every function entry

`PapLetRun.targetSteps` and `PapLetRun.nonempty_resources` (`Closure/LetStep.lean`) run at the
function entry `Clight1FunctionEntry program runtime`, at which the `lean_box(0)` setups of erased
fixed arguments run. When no fixed argument is erased, the setters have no setup and the lowering
state and the temporaries after them are those after the allocation statement
(`PapLetRun.variableSetter`), and the runs of the setters hold at every function entry: a setter
call is a call of the external `lean_closure_set`, and an empty setup leaves the temporaries and
the memory unchanged (`PapSetterRuns.withoutSetup`, by `ClightSemantics.Steps.eq_of_skip_stop`).

* `ClightSemantics.Steps.eq_of_skip_stop`: steps from a `skip` under the continuation `stop` to a
  `skip` under `stop` keep the function, the locals, the temporaries and the memory (the only step
  of such a state returns, and a state that returns to `stop` has no step);
* `PapSetterRuns.withoutSetup`: runs of setter statements without setup at one function entry
  are runs at every function entry;
* `PapLetRun.targetSteps_of_variables` and `PapLetRun.nonempty_resources_of_variables`: the
  statements `PapLetRun.targetSteps` and `PapLetRun.nonempty_resources` had at every function entry
  before erased arguments were taken, for a run whose fixed arguments are not erased.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

/-- Steps from `skip` under the continuation `stop` to `skip` under `stop` keep the function, the
locals, the temporaries and the memory: such a state steps only by returning, and a state that
returns to `stop` has no step. -/
theorem Steps.eq_of_skip_stop {model : Model} {functionEntry : FunctionEntry model}
    {function function' : Clight.Function} {locals locals' : LocalEnvironment model}
    {temps temps' : TempEnvironment model} {memory memory' : model.Memory}
    {traces : List model.Trace}
    (steps :
      Steps model functionEntry (.executing function .skip .stop locals temps memory) traces
        (.executing function' .skip .stop locals' temps' memory')) :
    function' = function ∧ locals' = locals ∧ temps' = temps ∧ memory' = memory := by
  cases steps with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons step tail =>
      cases step with
      | skipCall _ _ =>
          cases tail with
          | cons step _ => exact absurd step Step.not_returning_stop

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EmitC.Simulation

open CertiLean.CompCert.V318

/-- Runs `runs` of setter statements without setup at the function entry `functionEntry` are runs
at every function entry `functionEntry'`: the setter executions do not depend on the function entry,
and each empty setup runs from `skip` to `skip` with the temporaries and the memory it starts
from (`ClightSemantics.Steps.eq_of_skip_stop`). -/
noncomputable def PapSetterRuns.withoutSetup
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {clightContext : ToClight.Context}
    {header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader}
    {targetClight : Clight.Expr}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {lowered : List ((Surface.Expr × Nat) × Clight.Expr)}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (runs :
      PapSetterRuns header targetClight (fun _ => []) functionEntry targetLocals lowered
        initialTemps initialMemory finalTemps finalMemory)
    (functionEntry' : ClightSemantics.FunctionEntry model) :
    PapSetterRuns header targetClight (fun _ => []) functionEntry' targetLocals lowered
      initialTemps initialMemory finalTemps finalMemory := by
  induction runs with
  | nil temps memory => exact .nil temps memory
  | cons setup execution _ rest =>
      refine .cons (fun caller continuation => ⟨[], ?_⟩) execution rest
      obtain ⟨_, steps⟩ := setup caller .stop
      obtain ⟨-, -, temps_eq, memory_eq⟩ := ClightSemantics.Steps.eq_of_skip_stop steps
      rw [temps_eq, memory_eq]
      exact .refl _

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ObjectRepresentationReadiness

/--
`PapLetRun.targetSteps` at any function entry `functionEntry`, for a run `run` none of whose fixed
arguments is erased (`variables`): the run takes the source sequence of the lowered allocation
statement and setter calls, without setup (`PapLetRun.prefixLowering`), followed by any statements
`rest`, to the source sequence of `rest`, with the temporaries after the allocation statement and at
`run.finalMemory`, under any continuation.
-/
theorem PapLetRun.targetSteps_of_variables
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
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    (run :
      PapLetRun program runtime projectionIds header source code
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
          run.finalMemory) := by
  obtain ⟨setupOf_eq, -, finalTemps_eq, -, -⟩ := run.variableSetter variables
  have setterRuns := run.setterRuns
  rw [setupOf_eq, finalTemps_eq] at setterRuns
  obtain ⟨traces, setters⟩ :=
    (setterRuns.withoutSetup functionEntry).steps_append rest caller continuation
  exact ⟨_, ClightSemantics.Steps.sourceSeq_head caller _ _ continuation targetLocals targetTemps
    targetMemory _ _ (by simp [papAllocationClightStatement])
    ((run.execution.steps _ functionEntry caller _).trans
      ((ClightSemantics.Steps.skip_afterSourceSeq caller _ continuation targetLocals _
        run.executionMemory).trans setters))⟩

/--
`PapLetRun.nonempty_resources` at any function entry `functionEntry`, for a run `run` none of whose
fixed arguments is erased (`variables`): the recursive edge of the partial-application let
`let x := pap f ys; next`, which is not a tail call (`notTail`), through `run`: for a source step
`valueStep` of the let to the allocation of the closure of `f` over `values`, and a basic-block
simulation `child` of `next` with Clight tail `clightTail` from the lowering state and the
temporaries after the allocation statement, at `run.finalMemory`, for the source state after
`x := pap f ys`, the let has the resources of an ordinary-let edge (`Resources.ordinaryLet`) from
the lowering state, locals, temporaries and memory of the run, with the prefix of
`PapLetRun.prefixLowering` and the steps of `PapLetRun.targetSteps_of_variables`.
-/
theorem PapLetRun.nonempty_resources_of_variables
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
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
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {next : Code .impure}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (variables : Arg.erased ∉ arguments.toList)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (valueStep :
      EvalLet (CertiLean.Runtime.model primitives) sourceState declaration.type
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
  obtain ⟨setupOf_eq, setterState_eq, -, -, -⟩ := run.variableSetter variables
  have lowering := run.prefixLowering
  rw [setupOf_eq, setterState_eq] at lowering
  obtain ⟨_, steps⟩ :=
    run.targetSteps_of_variables variables functionEntry function continuation
      (child.clightStatements ++ clightTail)
  exact
    ⟨RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet notTail
      run.lowering.prefixEmission lowering valueStep child
      (by
        simpa only [List.append_assoc, Clight.Statement.makeSeq, Clight.Statement.makeSeqFrom]
          using steps)⟩

end CertiLean.CompCert.V318.Concrete.Runtime
