/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Let.ObjectLiteral
public import CertiLean.Simulation.Concrete.StraightLine

/-! Generic recursive composition for a literal emitted as one statement. -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `FrameReady program runtime targetLocals`: the entry premise that the target memory keeps the
initialized complete-program globals beneath the locals `targetLocals`
(`Global.ProgramLocalFrameBaseline`), at every world and source state. -/
def FrameReady (program : CheckedProgram) (runtime : Runtime.Interface)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)) :
    BlockAllocation → Runtime.State → Memory.State → Prop :=
  fun _ _ targetMemory =>
    Nonempty (Global.ProgramLocalFrameBaseline program runtime targetLocals targetMemory)

namespace FramedLocatedEntryRelation

/--
A `let` of a literal whose generated C is one statement and whose destination type fits the
literal (`resultReady`), over every runtime interface `runtime`: from a typed source state and a
source execution of the `let`, it has a recursive generated-body simulation followed by
`clightTail` under `resultRelation` and `executionContinuation` when its continuation `next` has
one after the step (`nextSimulation`, at the typed written source state and the execution of
`next`). The statement
is the lowering (`statementLowering`) of the emitted assignment (`prefixEmission`), and it runs
under every statement continuation from the entry locals, temporaries and memory to the
temporaries `finalTemps` and the memory `finalMemory` (`targetSteps`). The concrete literal
evaluation (`concreteEvaluation`) fixes the source result through `literalRefinement`.
`decimalNaturalLetSimulation` and the string-literal step are its instances.
-/
theorem literalCallLetSimulation
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState finalLoweringState : ToClight.State}
    {targetMemory finalMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {statementTraces : List (clightModel program runtime).Trace}
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (valueShape : declaration.value = .lit literal)
    (resultReady : LetResultTypeReady declaration.type declaration.value)
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (sourceEvaluation :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (concreteEvaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 literal
        sourceState evaluatedState sourceValue)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok [surfaceStatement])
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context surfaceStatement).run
          loweringState =
        .ok (clightStatement, finalLoweringState))
    (targetSteps :
      ∀ statementContinuation :
          ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.executing function clightStatement statementContinuation
            targetLocals targetTemps targetMemory)
          statementTraces
          (.executing function .skip statementContinuation
            targetLocals finalTemps finalMemory))
    (statementNonempty : clightStatement ≠ .skip)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      SourceStateTyped directContext
          (evaluatedState.write declaration.fvarId sourceValue) →
        Exec (Runtime.model primitives) sourceJoins
          (evaluatedState.write declaration.fvarId sourceValue) next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context finalLoweringState
            (Clight1FunctionEntry program runtime) function executionContinuation
            targetLocals finalTemps finalMemory sourceJoins
            (evaluatedState.write declaration.fvarId sourceValue) next
            sourceResult clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) function executionContinuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨stepState, stepValue, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have literalStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.lit literal) stepState stepValue := by
    simpa only [valueShape] using valueStep
  obtain ⟨state_eq, value_eq⟩ :=
    Runtime.LiteralEvaluation.deterministic concreteEvaluation
      (concreteLiteralEvaluation literalRefinement literalStep)
  have writtenExecution :
      Exec (Runtime.model primitives) sourceJoins
        (evaluatedState.write declaration.fvarId sourceValue) next sourceResult := by
    rw [state_eq, value_eq]
    exact nextExecution
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId sourceValue) :=
    sourceTyped.afterLet
      ⟨destination.destinationSurfaceType,
        destination.typeEmission,
        destination.localEmission⟩
      resultReady literalRefinement sourceEvaluation
  obtain ⟨child⟩ := nextSimulation childTyped writtenExecution
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail sourceEvaluation child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission child.simulation.emission)
      statementLowering
      (targetSteps
        (.sequence
          (Clight.Statement.sourceSeq
            (child.simulation.clightStatements ++ clightTail))
          executionContinuation))
      statementNonempty
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end FramedLocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
