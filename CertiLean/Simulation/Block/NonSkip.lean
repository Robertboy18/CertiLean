/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Block.Derivation
import CertiLean.Simulation.Block.Cases

/-!
# Nonempty executable suffixes for recursive simulations

Every successfully lowered basic block contains an executable
Clight statement. Recursive successor nodes inherit this fact from their
child; this module isolates the remaining control-flow leaf arguments.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/--
Appending a successfully lowered Surface-C `goto` makes the complete lowered
source sequence non-`skip`, independently of the prefix.
-/
theorem lowerStatements_append_goto_sourceSeq_ne_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfacePrefix : List Surface.Statement}
    {label : String}
    {clightStatements : List Clight.Statement}
    (lowering :
      (ToClight.lowerStatements context
        (surfacePrefix ++ [.goto label])).run initialState =
          .ok (clightStatements, finalState)) :
    Clight.Statement.sourceSeq clightStatements ≠ .skip := by
  obtain
      ⟨clightPrefix, middleState, clightGoto,
        prefixLowering, gotoLowering, statements_eq⟩ :=
    ToClight.lowerStatements_append_success lowering
  obtain
      ⟨clightGotoStatement, gotoStatementLowering,
        clightGoto_eq⟩ :=
    ToClight.lowerStatements_singleton_success gotoLowering
  cases resolve :
      (ToClight.resolveIdentifier context label).run middleState with
  | error error =>
      rw [ToClight.lowerStatement, StateT.run_bind, resolve]
        at gotoStatementLowering
      cases gotoStatementLowering
  | ok result =>
      obtain ⟨identifier, resolvedState⟩ := result
      rw [ToClight.lowerStatement, StateT.run_bind, resolve]
        at gotoStatementLowering
      injection gotoStatementLowering with output_eq
      have clightGotoStatement_eq :
          clightGotoStatement = Clight.Statement.goto identifier := by
        exact (congrArg Prod.fst output_eq).symm
      have clightGoto_eq :
          clightGoto = [Clight.Statement.goto identifier] := by
        rw [clightGoto_eq, clightGotoStatement_eq]
      rw [statements_eq, clightGoto_eq]
      exact
        Clight.Statement.sourceSeq_append_ne_skip_of_right
          clightPrefix [Clight.Statement.goto identifier] (by
            simp only [Clight.Statement.sourceSeq_singleton]
            intro impossible
            cases impossible)

/--
An exact self-tail-call leaf ends in the generated `_start` jump and therefore
has a non-`skip` lowered source sequence.
-/
theorem BasicBlockSimulation.selfTail_sourceSeq_ne_skip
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
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (selected :
      Direct.isTailCall directContext (.let declaration next) = true)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult
        clightTail) :
    Clight.Statement.sourceSeq
        (simulation.clightStatements ++ clightTail) ≠ .skip := by
  let emission :=
    emitBasicBlock_tailCall_decompose selected simulation.emission
  have basicNonSkip :
      Clight.Statement.sourceSeq simulation.clightStatements ≠ .skip := by
    apply lowerStatements_append_goto_sourceSeq_ne_skip
    rw [← emission.tailCall.statements_eq]
    exact simulation.lowering
  exact
    Clight.Statement.sourceSeq_append_ne_skip_of_left
      simulation.clightStatements clightTail basicNonSkip

/--
Successful jump emission ends in the generated target `goto`.
-/
theorem emitBasicBlock_jump_statements_eq
    {context : Direct.Context}
    {joinId : FVarId}
    {arguments : Array (Arg .impure)}
    {statements : List Surface.Statement}
    (emission :
      Direct.emitBasicBlock context (.jmp joinId arguments) =
        .ok statements) :
    ∃ join assignments,
      context.joinInfo joinId = some join ∧
        statements =
          assignments ++
            [.goto (Direct.binderName join.binderName)] := by
  cases join_eq : context.joinInfo joinId with
  | none =>
      simp [Direct.emitBasicBlock, join_eq] at emission
  | some join =>
      simp only [Direct.emitBasicBlock, join_eq] at emission
      split at emission
      · cases emission
      · cases arguments_eq :
          Direct.emitArgs context arguments with
        | error error =>
            simp only [arguments_eq, Bind.bind, Except.bind] at emission
            cases emission
        | ok values =>
            simp only [arguments_eq, Bind.bind, Except.bind] at emission
            change
              (do
                let assignments ←
                  (join.params.toList.zip values).mapM
                    (fun
                      (assignment : Param .impure × Surface.Expr) => do
                      return Surface.Statement.assign
                        (← Direct.parameterExpression assignment.1)
                        assignment.2)
                return assignments ++
                  [Surface.Statement.goto
                    (Direct.binderName join.binderName)]) =
                .ok statements at emission
            cases assignments_eq :
                (join.params.toList.zip values).mapM
                  (fun assignment => do
                    return Surface.Statement.assign
                      (← Direct.parameterExpression assignment.1)
                      assignment.2) with
            | error error =>
                rw [assignments_eq] at emission
                cases emission
            | ok assignments =>
                rw [assignments_eq] at emission
                injection emission with statements_eq
                exact
                  ⟨join, assignments, rfl,
                    statements_eq.symm⟩

/-- A jump leaf has a non-`skip` lowered source sequence. -/
theorem BasicBlockSimulation.jump_sourceSeq_ne_skip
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
    {joinId : FVarId}
    {arguments : Array (Arg .impure)}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.jmp joinId arguments) sourceResult clightTail) :
    Clight.Statement.sourceSeq
        (simulation.clightStatements ++ clightTail) ≠ .skip := by
  obtain ⟨join, assignments, join_eq, statements_eq⟩ :=
    emitBasicBlock_jump_statements_eq simulation.emission
  have basicNonSkip :
      Clight.Statement.sourceSeq simulation.clightStatements ≠ .skip := by
    apply lowerStatements_append_goto_sourceSeq_ne_skip
    rw [← statements_eq]
    exact simulation.lowering
  exact
    Clight.Statement.sourceSeq_append_ne_skip_of_left
      simulation.clightStatements clightTail basicNonSkip

/--
Successful return emission exposes the exact returned Surface-C
expression.
-/
theorem emitBasicBlock_return_statements_eq
    {context : Direct.Context}
    {fvarId : FVarId}
    {statements : List Surface.Statement}
    (emission :
      Direct.emitBasicBlock context (.return fvarId) =
        .ok statements) :
    ∃ value,
      context.local fvarId = .ok value ∧
        statements = [.return (some value)] := by
  cases local_eq : context.local fvarId with
  | error error =>
      simp only [Direct.emitBasicBlock, local_eq] at emission
      cases emission
  | ok value =>
      simp only [Direct.emitBasicBlock, local_eq] at emission
      injection emission with statements_eq
      exact ⟨value, rfl, statements_eq.symm⟩

/--
Successful checked lowering of a singleton Surface-C value return yields a
non-`skip` Clight source sequence.
-/
theorem lowerStatements_singleton_return_sourceSeq_ne_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceValue : Surface.Expr}
    {clightStatements : List Clight.Statement}
    (lowering :
      (ToClight.lowerStatements context
        [.return (some surfaceValue)]).run initialState =
          .ok (clightStatements, finalState)) :
    Clight.Statement.sourceSeq clightStatements ≠ .skip := by
  obtain
      ⟨clightStatement, statementLowering, statements_eq⟩ :=
    ToClight.lowerStatements_singleton_success lowering
  rw [ToClight.lowerStatement, StateT.run_bind]
    at statementLowering
  cases valueLowering :
      (ToClight.lowerExpr context surfaceValue).run initialState with
  | error error =>
      rw [valueLowering] at statementLowering
      cases statementLowering
  | ok result =>
      obtain ⟨valueResult, valueState⟩ := result
      rw [valueLowering] at statementLowering
      injection statementLowering with output_eq
      have clightStatement_eq :
          clightStatement =
            .sequence
              (Clight.Statement.makeSeq valueResult.setup)
              (.return (some valueResult.value)) := by
        exact (congrArg Prod.fst output_eq).symm
      rw [statements_eq, clightStatement_eq,
        Clight.Statement.sourceSeq_singleton]
      intro impossible
      cases impossible

/-- A return leaf has a non-`skip` lowered source sequence. -/
theorem BasicBlockSimulation.return_sourceSeq_ne_skip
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
    {fvarId : FVarId}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.return fvarId) sourceResult clightTail) :
    Clight.Statement.sourceSeq
        (simulation.clightStatements ++ clightTail) ≠ .skip := by
  obtain ⟨value, local_eq, statements_eq⟩ :=
    emitBasicBlock_return_statements_eq simulation.emission
  have basicNonSkip :
      Clight.Statement.sourceSeq simulation.clightStatements ≠ .skip := by
    apply lowerStatements_singleton_return_sourceSeq_ne_skip
    rw [← statements_eq]
    exact simulation.lowering
  exact
    Clight.Statement.sourceSeq_append_ne_skip_of_left
      simulation.clightStatements clightTail basicNonSkip

/-- A successfully lowered Surface-C call has a nonempty effect list. -/
theorem lowerEffect_call_nonempty
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {resultType : Surface.CType}
    {clightStatements : List Clight.Statement}
    (lowering :
      (ToClight.lowerEffect context
        (.call surfaceFunction surfaceArguments resultType)).run
          initialState =
        .ok (clightStatements, finalState)) :
    clightStatements ≠ [] := by
  rw [ToClight.lowerEffect, StateT.run_bind] at lowering
  cases functionLowering :
      (ToClight.lowerExpr context surfaceFunction).run initialState with
  | error error =>
      rw [functionLowering] at lowering
      cases lowering
  | ok result =>
      obtain ⟨functionResult, functionState⟩ := result
      rw [functionLowering] at lowering
      change
        (do
          let argumentsResult ←
            ToClight.lowerExprList context surfaceArguments
          pure
            (functionResult.setup ++ argumentsResult.1 ++
              [Clight.Statement.call none functionResult.value
                argumentsResult.2])).run functionState =
          .ok (clightStatements, finalState) at lowering
      rw [StateT.run_bind] at lowering
      cases argumentsLowering :
          (ToClight.lowerExprList context surfaceArguments).run
            functionState with
      | error error =>
          rw [argumentsLowering] at lowering
          cases lowering
      | ok result =>
          obtain ⟨argumentsResult, argumentsState⟩ := result
          rw [argumentsLowering] at lowering
          injection lowering with output_eq
          have statements_eq :
              clightStatements =
                functionResult.setup ++ argumentsResult.1 ++
                  [Clight.Statement.call none functionResult.value
                    argumentsResult.2] := by
            exact (congrArg Prod.fst output_eq).symm
          rw [statements_eq]
          simp

/--
Successful checked lowering of a singleton Surface-C call yields a non-`skip`
Clight source sequence.
-/
theorem lowerStatements_singleton_call_sourceSeq_ne_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {resultType : Surface.CType}
    {clightStatements : List Clight.Statement}
    (lowering :
      (ToClight.lowerStatements context
        [.expression
          (.call surfaceFunction surfaceArguments resultType)]).run
            initialState =
        .ok (clightStatements, finalState)) :
    Clight.Statement.sourceSeq clightStatements ≠ .skip := by
  obtain
      ⟨clightStatement, statementLowering, statements_eq⟩ :=
    ToClight.lowerStatements_singleton_success lowering
  rw [ToClight.lowerStatement, StateT.run_bind]
    at statementLowering
  cases effectLowering :
      (ToClight.lowerEffect context
        (.call surfaceFunction surfaceArguments resultType)).run
          initialState with
  | error error =>
      rw [effectLowering] at statementLowering
      cases statementLowering
  | ok result =>
      obtain ⟨effectStatements, effectState⟩ := result
      have effectNonempty :
          effectStatements ≠ [] :=
        lowerEffect_call_nonempty effectLowering
      rw [effectLowering] at statementLowering
      injection statementLowering with output_eq
      have clightStatement_eq :
          clightStatement =
            Clight.Statement.makeSeq effectStatements := by
        exact (congrArg Prod.fst output_eq).symm
      rw [statements_eq, clightStatement_eq,
        Clight.Statement.sourceSeq_singleton]
      exact
        Clight.Statement.makeSeq_ne_skip_of_nonempty
          effectStatements effectNonempty

/--
An unreachable leaf has a non-`skip` lowered runtime-call
source sequence.
-/
theorem BasicBlockSimulation.unreachable_sourceSeq_ne_skip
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
    {type : Lean.Expr}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.unreach type) sourceResult clightTail) :
    Clight.Statement.sourceSeq
        (simulation.clightStatements ++ clightTail) ≠ .skip := by
  have statements_eq :
      simulation.surfaceStatements =
        [.expression
          (.call
            (Direct.runtimeFunction
              "lean_internal_panic_unreachable" .void [])
            [] .void)] := by
    have emission := simulation.emission
    simp only [Direct.emitBasicBlock] at emission
    injection emission with emitted_eq
    simpa only [Direct.runtimeCall] using emitted_eq.symm
  have basicNonSkip :
      Clight.Statement.sourceSeq simulation.clightStatements ≠ .skip := by
    apply
      lowerStatements_singleton_call_sourceSeq_ne_skip
        (surfaceFunction :=
          Direct.runtimeFunction
            "lean_internal_panic_unreachable" .void [])
        (surfaceArguments := [])
        (resultType := .void)
    rw [← statements_eq]
    exact simulation.lowering
  exact
    Clight.Statement.sourceSeq_append_ne_skip_of_left
      simulation.clightStatements clightTail basicNonSkip

/--
The two exact Surface-C forms selected by the cases emitter.
-/
inductive CaseStatement : Surface.Statement → Prop where
  | optimized
      (condition : Surface.Expr)
      (thenBody elseBody : List Surface.Statement) :
      CaseStatement
        (.ifThenElse .code condition
          (.codeBlock thenBody) (.codeBlock elseBody))
  | general
      (discriminant : Surface.Expr)
      (arms : List (Option Nat × List Surface.Statement)) :
      CaseStatement (.switch discriminant arms)

/--
Every successful alternative emission is either its exact
optimized `if` form or its general `switch` form.
-/
theorem emitCaseAlternatives_caseStatement
    {context : Direct.Context}
    {tag : Surface.Expr}
    {alternatives : List (Alt .impure)}
    {statement : Surface.Statement}
    (emission :
      Direct.emitCaseAlternatives context tag alternatives =
        .ok statement) :
    CaseStatement statement := by
  have switchCase
      (switchEmission :
        (do
          let arms ←
            Direct.emitSwitchArms context
              (Direct.switchReplacesFinal alternatives)
              alternatives
          return Surface.Statement.switch tag arms) =
            .ok statement) :
      CaseStatement statement := by
    cases armsEmission :
        Direct.emitSwitchArms context
          (Direct.switchReplacesFinal alternatives)
          alternatives with
    | error error =>
        rw [armsEmission] at switchEmission
        cases switchEmission
    | ok arms =>
        rw [armsEmission] at switchEmission
        injection switchEmission with statement_eq
        subst statement
        exact .general tag arms
  match alternatives with
  | [] =>
      exact
        switchCase
          (by
            simpa only [Direct.emitCaseAlternatives] using emission)
  | [.ctorAlt info code] =>
      exact
        switchCase
          (by
            simpa only [Direct.emitCaseAlternatives] using emission)
  | [.default code] =>
      exact
        switchCase
          (by
            simpa only [Direct.emitCaseAlternatives] using emission)
  | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] =>
      cases thenEmission : Direct.emitCode context thenCode with
      | error error =>
          simp only [Direct.emitCaseAlternatives, thenEmission]
            at emission
          cases emission
      | ok thenBranch =>
          cases elseEmission : Direct.emitCode context elseCode with
          | error error =>
              simp only [Direct.emitCaseAlternatives, thenEmission,
                elseEmission] at emission
              cases emission
          | ok elseBranch =>
              cases literalEmission :
                  Direct.natLiteral context info.cidx with
              | error error =>
                  simp only [Direct.emitCaseAlternatives, thenEmission,
                    elseEmission, literalEmission] at emission
                  cases emission
              | ok literal =>
                  obtain ⟨thenBody, thenBranch_eq⟩ :=
                    emitCode_codeBlock thenEmission
                  obtain ⟨elseBody, elseBranch_eq⟩ :=
                    emitCode_codeBlock elseEmission
                  simp only [Direct.emitCaseAlternatives, thenEmission,
                    elseEmission, literalEmission] at emission
                  injection emission with statement_eq
                  subst statement
                  rw [thenBranch_eq, elseBranch_eq]
                  exact
                    .optimized
                      (.binary .equal tag literal (.int .signed))
                      thenBody elseBody
  | .ctorAlt info thenCode :: .default elseCode :: [] =>
      cases thenEmission : Direct.emitCode context thenCode with
      | error error =>
          simp only [Direct.emitCaseAlternatives, thenEmission]
            at emission
          cases emission
      | ok thenBranch =>
          cases elseEmission : Direct.emitCode context elseCode with
          | error error =>
              simp only [Direct.emitCaseAlternatives, thenEmission,
                elseEmission] at emission
              cases emission
          | ok elseBranch =>
              cases literalEmission :
                  Direct.natLiteral context info.cidx with
              | error error =>
                  simp only [Direct.emitCaseAlternatives, thenEmission,
                    elseEmission, literalEmission] at emission
                  cases emission
              | ok literal =>
                  obtain ⟨thenBody, thenBranch_eq⟩ :=
                    emitCode_codeBlock thenEmission
                  obtain ⟨elseBody, elseBranch_eq⟩ :=
                    emitCode_codeBlock elseEmission
                  simp only [Direct.emitCaseAlternatives, thenEmission,
                    elseEmission, literalEmission] at emission
                  injection emission with statement_eq
                  subst statement
                  rw [thenBranch_eq, elseBranch_eq]
                  exact
                    .optimized
                      (.binary .equal tag literal (.int .signed))
                      thenBody elseBody
  | .default firstCode :: second :: [] =>
      exact
        switchCase
          (by
            simpa only [Direct.emitCaseAlternatives] using emission)
  | first :: second :: third :: remaining =>
      exact
        switchCase
          (by
            simpa only [Direct.emitCaseAlternatives] using emission)

/-- Successful cases emission has a case shape. -/
theorem emitCases_caseStatement
    {context : Direct.Context}
    {cases : Cases .impure}
    {statement : Surface.Statement}
    (emission :
      Direct.emitCases context cases = .ok statement) :
    CaseStatement statement := by
  rcases cases with
    ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
  cases tagEmission : Direct.emitTag context discriminant with
  | error error =>
      simp only [Direct.emitCases, tagEmission] at emission
      cases emission
  | ok tag =>
      simp only [Direct.emitCases, tagEmission] at emission
      exact emitCaseAlternatives_caseStatement emission

/-- Successful checked lowering of a Surface-C switch is non-`skip`. -/
theorem lowerStatement_switch_ne_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceDiscriminant : Surface.Expr}
    {surfaceArms : List (Option Nat × List Surface.Statement)}
    {clightStatement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context
        (.switch surfaceDiscriminant surfaceArms)).run initialState =
          .ok (clightStatement, finalState)) :
    clightStatement ≠ .skip := by
  rw [ToClight.lowerStatement, StateT.run_bind] at lowering
  cases discriminantLowering :
      (ToClight.lowerExpr context surfaceDiscriminant).run
        initialState with
  | error error =>
      rw [discriminantLowering] at lowering
      cases lowering
  | ok result =>
      obtain ⟨discriminantResult, discriminantState⟩ := result
      rw [discriminantLowering] at lowering
      change
        (do
          let arms ← ToClight.lowerArms context surfaceArms
          pure
            (Clight.Statement.sequence
              (Clight.Statement.makeSeq discriminantResult.setup)
              (.switch discriminantResult.value arms))).run
            discriminantState =
          .ok (clightStatement, finalState) at lowering
      rw [StateT.run_bind] at lowering
      cases armsLowering :
          (ToClight.lowerArms context surfaceArms).run
            discriminantState with
      | error error =>
          rw [armsLowering] at lowering
          cases lowering
      | ok result =>
          obtain ⟨clightArms, armsState⟩ := result
          rw [armsLowering] at lowering
          injection lowering with output_eq
          have statement_eq :
              clightStatement =
                .sequence
                  (Clight.Statement.makeSeq
                    discriminantResult.setup)
                  (.switch discriminantResult.value clightArms) := by
            exact (congrArg Prod.fst output_eq).symm
          rw [statement_eq]
          intro impossible
          cases impossible

/--
Successful lowering of a singleton cases statement yields a
non-`skip` Clight source sequence.
-/
theorem lowerStatements_singleton_case_sourceSeq_ne_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceStatement : Surface.Statement}
    {clightStatements : List Clight.Statement}
    (shape : CaseStatement surfaceStatement)
    (lowering :
      (ToClight.lowerStatements context [surfaceStatement]).run
          initialState =
        .ok (clightStatements, finalState)) :
    Clight.Statement.sourceSeq clightStatements ≠ .skip := by
  obtain
      ⟨clightStatement, statementLowering, statements_eq⟩ :=
    ToClight.lowerStatements_singleton_success lowering
  cases shape with
  | optimized condition thenBody elseBody =>
      obtain
          ⟨⟨conditionResult, conditionState, thenStatement, thenState,
            elseStatement, conditionLowering, thenLowering,
            elseLowering, statement_eq⟩⟩ :=
        OptimizedIfLowering.of_lowerStatement statementLowering
      rw [statements_eq, statement_eq,
        Clight.Statement.sourceSeq_singleton]
      intro impossible
      cases impossible
  | general discriminant arms =>
      rw [statements_eq, Clight.Statement.sourceSeq_singleton]
      exact lowerStatement_switch_ne_skip statementLowering

/-- A cases leaf has a non-`skip` lowered source sequence. -/
theorem BasicBlockSimulation.cases_sourceSeq_ne_skip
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
    {caseInfo : Cases .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.cases caseInfo) sourceResult clightTail) :
    Clight.Statement.sourceSeq
        (simulation.clightStatements ++ clightTail) ≠ .skip := by
  cases caseEmission :
      Direct.emitCases directContext caseInfo with
  | error error =>
      have emission := simulation.emission
      simp only [Direct.emitBasicBlock, caseEmission] at emission
      cases emission
  | ok surfaceStatement =>
      have shape :
          CaseStatement surfaceStatement :=
        emitCases_caseStatement caseEmission
      have emission := simulation.emission
      simp only [Direct.emitBasicBlock, caseEmission] at emission
      injection emission with statements_eq
      have basicNonSkip :
          Clight.Statement.sourceSeq
              simulation.clightStatements ≠ .skip := by
        apply
          lowerStatements_singleton_case_sourceSeq_ne_skip shape
        rw [statements_eq]
        exact simulation.lowering
      exact
        Clight.Statement.sourceSeq_append_ne_skip_of_left
          simulation.clightStatements clightTail basicNonSkip

/--
Every recursively derived basic block has a non-`skip` complete
Clight source sequence.
-/
theorem basicBlockDerivation_sourceSeq_append_ne_skip
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightTail : List Clight.Statement}
    {initialLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        code sourceResult clightTail}
    (derivation :
      RecursiveSimulation.BasicBlockDerivation resultRelation
        directContext clightContext functionEntry function continuation
        clightTail simulation) :
    Clight.Statement.sourceSeq
        (simulation.clightStatements ++ clightTail) ≠ .skip := by
  induction derivation with
  | selfTail selected simulation =>
      exact
        BasicBlockSimulation.selfTail_sourceSeq_ne_skip
          selected simulation
  | jump bodyDerivation resources bodyIH =>
      exact
        BasicBlockSimulation.jump_sourceSeq_ne_skip
          resources.toSimulation
  | cases bodyDerivation simulation bodyIH =>
      exact
        BasicBlockSimulation.cases_sourceSeq_ne_skip simulation
  | «return» simulation =>
      exact
        BasicBlockSimulation.return_sourceSeq_ne_skip simulation
  | unreachable simulation =>
      exact
        BasicBlockSimulation.unreachable_sourceSeq_ne_skip simulation
  | joinPoint childDerivation childIH =>
      simpa only [BasicBlockSimulation.joinPoint] using childIH
  | successor childDerivation shape resources childIH =>
      have inherited :
          Clight.Statement.sourceSeq
              (resources.clightPrefix ++
                _) ≠ .skip :=
        Clight.Statement.sourceSeq_append_ne_skip_of_right
          resources.clightPrefix _ childIH
      simpa only [
        RecursiveSimulation.BasicBlockSuccessor.Resources.toSimulation,
        BasicBlockSimulation.prependStatements, List.append_assoc] using
        inherited

/-- Packaged recursive-simulation form of complete suffix nonemptiness. -/
theorem recursiveBasicBlockSimulation_sourceSeq_append_ne_skip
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
    {clightTail : List Clight.Statement}
    (recursive :
      RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext clightContext initialLoweringState functionEntry
        function continuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult clightTail) :
    Clight.Statement.sourceSeq
        (recursive.simulation.clightStatements ++ clightTail) ≠ .skip :=
  basicBlockDerivation_sourceSeq_append_ne_skip recursive.derivation

/-- The recursive simulation of a basic block whose first source step `sourceStep` emits the one
Surface-C statement `surfaceStatement`, lowered to the Clight statement `clightStatement` that runs
into the entry of the recursive simulation `child` of the successor code: the single-statement
resources (`BasicBlockSuccessor.Resources.singleStatement`) and their successor derivation. -/
def _root_.CertiLean.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals childLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps childTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {parentState childState : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    {shape : RecursiveSimulation.BasicBlockSuccessor directContext code next}
    {sourceExecution :
      Exec rt sourceJoins parentState code sourceResult}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {statementTraces : List model.Trace}
    (child :
      RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation childLocals childTemps childMemory
        sourceJoins childState next sourceResult clightTail)
    (sourceStep :
      RecursiveSimulation.BasicBlockSuccessor.SourceStep rt shape child.simulation.sourceExecution
        sourceExecution)
    (emission :
      Direct.emitBasicBlock directContext code =
        .ok (surfaceStatement :: child.simulation.surfaceStatements))
    (lowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialLoweringState =
        .ok (clightStatement, middleLoweringState))
    (statementExecution :
      ClightSemantics.Steps model functionEntry
        (.executing function clightStatement
          (.sequence
            (Clight.Statement.sourceSeq
              (child.simulation.clightStatements ++ clightTail))
            continuation)
          initialLocals initialTemps initialMemory)
        statementTraces
        (.executing function .skip
          (.sequence
            (Clight.Statement.sourceSeq
              (child.simulation.clightStatements ++ clightTail))
            continuation)
          childLocals childTemps childMemory))
    (statementNonempty : clightStatement ≠ .skip) :
    RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation initialLocals initialTemps
      initialMemory sourceJoins parentState code sourceResult clightTail :=
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement child.simulation sourceStep
      emission lowering statementExecution statementNonempty
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  { simulation := resources.toSimulation
    derivation := .successor child.derivation shape resources }

end CertiLean.EmitC.Simulation
