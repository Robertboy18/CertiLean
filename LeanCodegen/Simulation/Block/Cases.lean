/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.Basic
import LeanCodegen.Simulation.Block.Switch

/-!
# Basic-block simulation of case dispatch

Lowering and execution facts for the two routes by which the emitter compiles an impure
LCNF `cases` node, and the `BasicBlockSimulation` constructors built from them.
`OptimizedIfLowering` certifies the checked lowering of the Surface-C `if` used for
optimized two-arm cases, with forward lowering equations for that shape and for a
general `switch` (`lower_optimizedIf_codeBlocks`, `lower_switch`).
`SelectedOptimizedCaseLowering` records that the two-constructor and constructor/default
optimizations keep the arm chosen by the source semantics.

The lemmas `optimizedIfExecution` and
`switchExecution` run the lowered Clight statements, and
`GeneratedCodeBodySimulation.loweredBody_eq` identifies a lowered body with the
statements its simulation executes. On top of these,
`BasicBlockSimulation.optimizedCases` and `BasicBlockSimulation.switchCases` lift a
verified selected body through the `if` or the `switch` (keeping the remaining switch
suffix, so fallthrough is preserved), and `emittedSwitchCases`,
`optimizedTwoConstructorCases` and `optimizedConstructorDefaultCases` give complete
simulations derived from the real emitter and checked lowerer.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
State-indexed certificate for checked lowering of the exact Surface-C `if`
shape emitted for optimized two-arm cases.
-/
structure OptimizedIfLowering
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (condition : Surface.Expr)
    (thenBody elseBody : List Surface.Statement)
    (clightStatement : Clight.Statement) : Type where
  conditionResult : ToClight.LoweredExpr
  conditionState : ToClight.State
  thenStatement : Clight.Statement
  thenState : ToClight.State
  elseStatement : Clight.Statement
  conditionLowering :
    (ToClight.lowerExpr context condition).run initialState =
      .ok (conditionResult, conditionState)
  thenLowering :
    (ToClight.lowerStatement context
        (.codeBlock thenBody)).run conditionState =
      .ok (thenStatement, thenState)
  elseLowering :
    (ToClight.lowerStatement context
        (.codeBlock elseBody)).run thenState =
      .ok (elseStatement, finalState)
  clightShape :
    clightStatement =
      .sequence
        (Clight.Statement.makeSeq conditionResult.setup)
        (.ifThenElse conditionResult.value
          thenStatement elseStatement)

/--
Every successful checked lowering of an emitted optimized `if`
yields its exact condition and branch lowering certificate.
-/
theorem OptimizedIfLowering.of_lowerStatement
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition : Surface.Expr}
    {thenBody elseBody : List Surface.Statement}
    {clightStatement : Clight.Statement}
    (hlowering :
      (ToClight.lowerStatement context
        (.ifThenElse .code condition
          (.codeBlock thenBody)
          (.codeBlock elseBody))).run initialState =
        .ok (clightStatement, finalState)) :
    Nonempty
      (OptimizedIfLowering context initialState finalState
        condition thenBody elseBody clightStatement) := by
  rw [ToClight.lowerStatement, StateT.run_bind] at hlowering
  cases hcondition :
      (ToClight.lowerExpr context condition).run initialState with
  | error error =>
      rw [hcondition] at hlowering
      cases hlowering
  | ok conditionResult =>
      rcases conditionResult with ⟨conditionResult, conditionState⟩
      rw [hcondition] at hlowering
      simp only [Bind.bind, Except.bind] at hlowering
      unfold StateT.bind at hlowering
      simp only [StateT.run, Bind.bind, Pure.pure,
        Except.bind] at hlowering
      unfold StateT.pure at hlowering
      simp only [Pure.pure, Except.pure] at hlowering
      cases hthen :
          ToClight.lowerStatement context
            (.codeBlock thenBody) conditionState with
      | error error =>
          simp only [hthen] at hlowering
          cases hlowering
      | ok thenResult =>
          rcases thenResult with ⟨thenStatement, thenState⟩
          simp only [hthen] at hlowering
          cases helse :
              ToClight.lowerStatement context
                (.codeBlock elseBody) thenState with
          | error error =>
              simp only [helse] at hlowering
              cases hlowering
          | ok elseResult =>
              rcases elseResult with ⟨elseStatement, elseState⟩
              simp only [helse] at hlowering
              cases hlowering
              exact
                ⟨⟨conditionResult, conditionState,
                    thenStatement, thenState, elseStatement,
                    hcondition, hthen, helse, rfl⟩⟩

/--
Forward checked-lowering equation for the optimized-case
shape. This is the construction counterpart of
`OptimizedIfLowering.of_lowerStatement`.
-/
theorem lower_optimizedIf_codeBlocks
    (context : ToClight.Context)
    (initialState conditionState thenState finalState :
      ToClight.State)
    (condition : Surface.Expr)
    (thenBody elseBody : List Surface.Statement)
    (conditionResult : ToClight.LoweredExpr)
    (thenStatement elseStatement : Clight.Statement)
    (hcondition :
      (ToClight.lowerExpr context condition).run initialState =
        .ok (conditionResult, conditionState))
    (hthen :
      (ToClight.lowerStatement context
          (.codeBlock thenBody)).run conditionState =
        .ok (thenStatement, thenState))
    (helse :
      (ToClight.lowerStatement context
          (.codeBlock elseBody)).run thenState =
        .ok (elseStatement, finalState)) :
    (ToClight.lowerStatement context
      (.ifThenElse .code condition
        (.codeBlock thenBody)
        (.codeBlock elseBody))).run initialState =
      .ok
        (.sequence
          (Clight.Statement.makeSeq conditionResult.setup)
          (.ifThenElse conditionResult.value
            thenStatement elseStatement),
          finalState) := by
  rw [ToClight.lowerStatement, StateT.run_bind, hcondition]
  simp only [Bind.bind, Except.bind]
  unfold StateT.bind
  simp only [StateT.run, Bind.bind, Pure.pure, Except.bind]
  unfold StateT.pure
  simp only [Pure.pure, Except.pure]
  change
    ToClight.lowerStatement context
        (.codeBlock thenBody) conditionState =
      .ok (thenStatement, thenState) at hthen
  change
    ToClight.lowerStatement context
        (.codeBlock elseBody) thenState =
      .ok (elseStatement, finalState) at helse
  rw [hthen]
  simp only
  rw [helse]

/--
Forward checked-lowering equation for a Surface-C switch, retaining the
discriminant setup and the exact lowered labeled arms.
-/
theorem lower_switch
    (context : ToClight.Context)
    (initialState discriminantState finalState : ToClight.State)
    (surfaceDiscriminant : Surface.Expr)
    (surfaceArms :
      List (Option Nat × List Surface.Statement))
    (discriminantResult : ToClight.LoweredExpr)
    (clightArms : Clight.LabeledStatements)
    (hdiscriminant :
      (ToClight.lowerExpr context surfaceDiscriminant).run
          initialState =
        .ok (discriminantResult, discriminantState))
    (harms :
      (ToClight.lowerArms context surfaceArms).run
          discriminantState =
        .ok (clightArms, finalState)) :
    (ToClight.lowerStatement context
      (.switch surfaceDiscriminant surfaceArms)).run
        initialState =
      .ok
        (.sequence
          (Clight.Statement.makeSeq discriminantResult.setup)
          (.switch discriminantResult.value clightArms),
          finalState) := by
  rw [ToClight.lowerStatement, StateT.run_bind, hdiscriminant]
  simp only [Bind.bind, Except.bind]
  unfold StateT.bind
  simp only [StateT.run, Bind.bind, Pure.pure, Except.bind]
  unfold StateT.pure
  simp only [Pure.pure, Except.pure]
  change
    ToClight.lowerArms context surfaceArms discriminantState =
      .ok (clightArms, finalState) at harms
  rw [harms]

/--
Selected-branch certificate for either two-arm
`emitCaseAlternatives` optimization.
-/
structure SelectedOptimizedCaseLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (runtimeTag : Nat)
    (tagExpression : Surface.Expr)
    (alternatives : List (Alt .impure))
    (selectedBody : Code .impure)
    (surfaceStatement : Surface.Statement)
    (initialState finalState : ToClight.State)
    (clightStatement : Clight.Statement) : Type where
  pivotTag : Nat
  thenCode : Code .impure
  elseCode : Code .impure
  thenBody : List Surface.Statement
  elseBody : List Surface.Statement
  literal : Surface.Expr
  sourceSelection :
    selectAlt? runtimeTag alternatives = some selectedBody
  caseEmission :
    Direct.emitCaseAlternatives directContext tagExpression
        alternatives =
      .ok surfaceStatement
  thenEmission :
    Direct.emitCode directContext thenCode =
      .ok (.codeBlock thenBody)
  elseEmission :
    Direct.emitCode directContext elseCode =
      .ok (.codeBlock elseBody)
  literalEmission :
    Direct.natLiteral directContext pivotTag = .ok literal
  surfaceShape :
    surfaceStatement =
      .ifThenElse .code
        (.binary .equal tagExpression literal (.int .signed))
        (.codeBlock thenBody) (.codeBlock elseBody)
  selectedCodeShape :
    if pivotTag = runtimeTag then
      selectedBody = thenCode
    else
      selectedBody = elseCode
  optimizedLowering :
    OptimizedIfLowering clightContext initialState finalState
      (.binary .equal tagExpression literal (.int .signed))
      thenBody elseBody clightStatement

/--
The Clight statement obtained by lowering an exact generated code body is the
same executable statement sequence used by its recursive body simulation.
-/
theorem GeneratedCodeBodySimulation.loweredBody_eq
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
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
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    {surfaceBody : Surface.Statement}
    {clightBody : Clight.Statement}
    {bodyFinalState : ToClight.State}
    (hemitted :
      Direct.emitCode directContext code = .ok surfaceBody)
    (hlowering :
      (ToClight.lowerStatement clightContext surfaceBody).run
          generated.bodyInitialLoweringState =
        .ok (clightBody, bodyFinalState)) :
    clightBody =
      Clight.Statement.sourceSeq
        (simulation.clightStatements ++ bodyTail) := by
  have hbody : generated.body = surfaceBody := by
    rw [generated.bodyEmission] at hemitted
    exact Except.ok.inj hemitted
  subst surfaceBody
  have hsingleton :=
    lowerStatements_singleton hlowering
  rw [generated.bodyLowering] at hsingleton
  have hstatements :
      generated.labelBodyStatements = [clightBody] := by
    exact congrArg Prod.fst (Except.ok.inj hsingleton)
  have hshape := generated.bodyShape
  rw [hstatements, Clight.Statement.sourceSeq_singleton] at hshape
  exact hshape

/--
Execute the exact Clight sequence produced by lowering a Surface-C `if`:
first its extracted expression setup, then the selected branch.
-/
theorem optimizedIfExecution
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    (function : Clight.Function)
    (setup : Clight.Statement)
    (condition : Clight.Expr)
    (thenBranch elseBranch : Clight.Statement)
    (continuation : ClightSemantics.Continuation model)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (setupTraces branchTraces : List model.Trace)
    (conditionValue : model.Value)
    (decision : Bool)
    (target : ClightSemantics.State model)
    (hsetup :
      ClightSemantics.Steps model functionEntry
        (.executing function setup
          (.sequence
            (.ifThenElse condition thenBranch elseBranch)
            continuation)
          initialLocals initialTemps initialMemory)
        setupTraces
        (.executing function .skip
          (.sequence
            (.ifThenElse condition thenBranch elseBranch)
            continuation)
          finalLocals finalTemps finalMemory))
    (heval :
      ClightSemantics.EvalExpr model
        finalLocals finalTemps finalMemory
        condition conditionValue)
    (hbool :
      model.boolValue conditionValue condition.typeOf finalMemory =
        some decision)
    (hbranch :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (if decision then thenBranch else elseBranch)
          continuation finalLocals finalTemps finalMemory)
        branchTraces target) :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (.sequence setup
          (.ifThenElse condition thenBranch elseBranch))
        continuation initialLocals initialTemps initialMemory)
      (model.emptyTrace ::
        setupTraces ++
          model.emptyTrace :: model.emptyTrace :: branchTraces)
      target := by
  clight_steps [hsetup, heval, hbool, hbranch]

/--
Execute one Clight switch selection and continue with the exact selected
labeled-statement suffix.
-/
theorem switchExecution
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    (function : Clight.Function)
    (discriminant : Clight.Expr)
    (arms : Clight.LabeledStatements)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : model.Value)
    (argument : Int)
    (branchTraces : List model.Trace)
    (target : ClightSemantics.State model)
    (heval :
      ClightSemantics.EvalExpr model locals temps memory
        discriminant value)
    (hargument :
      model.switchArgument value discriminant.typeOf =
        some argument)
    (hbranch :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (ClightSemantics.sequenceOfLabeledStatements
            (ClightSemantics.selectSwitch argument arms))
          (.switch continuation)
          locals temps memory)
        branchTraces target) :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (.switch discriminant arms)
        continuation locals temps memory)
      (model.emptyTrace :: branchTraces)
      target := by
  exact
    .cons (.switch heval hargument) hbranch

/--
Lift a recursively verified generated body through the optimized Surface-C
`if` used for an LCNF cases node.

The comparison premise is intentionally stated at the Clight model boundary:
it must choose the same lowered body as source `selectAlt?`. Concrete integer
and runtime-tag refinements discharge that premise without being built into
the compiler-structure theorem.
-/
def BasicBlockSimulation.optimizedCases
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState bodyInitialLoweringState
      bodyFinalLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals targetLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps targetTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceDiscriminant : rt.Value}
    {sourceTag : Nat}
    {caseInfo : Cases .impure}
    {selectedBody : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyInitialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState selectedBody sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    {surfaceCase selectedSurfaceBody : Surface.Statement}
    {setup thenBranch elseBranch selectedClightBody :
      Clight.Statement}
    {condition : Clight.Expr}
    {conditionValue : model.Value}
    {decision : Bool}
    {setupTraces : List model.Trace}
    (hcaseEmission :
      Direct.emitCases directContext caseInfo = .ok surfaceCase)
    (hcaseLowering :
      (ToClight.lowerStatement clightContext surfaceCase).run
          initialLoweringState =
        .ok
          (.sequence setup
            (.ifThenElse condition thenBranch elseBranch),
            finalLoweringState))
    (hselectedEmission :
      Direct.emitCode directContext selectedBody =
        .ok selectedSurfaceBody)
    (hselectedLowering :
      (ToClight.lowerStatement clightContext
          selectedSurfaceBody).run
          generated.bodyInitialLoweringState =
        .ok (selectedClightBody, bodyFinalLoweringState))
    (hselectedBranch :
      (if decision then thenBranch else elseBranch) =
        selectedClightBody)
    (hsourceRead :
      rt.read sourceState caseInfo.discr =
        some sourceDiscriminant)
    (hsourceTag :
      rt.tag sourceDiscriminant sourceState =
        some sourceTag)
    (hsourceSelection :
      selectAlt? sourceTag caseInfo.alts.toList =
        some selectedBody)
    (hsetup :
      ClightSemantics.Steps model functionEntry
        (.executing function setup
          (.sequence
            (.ifThenElse condition thenBranch elseBranch)
            continuation)
          initialLocals initialTemps initialMemory)
        setupTraces
        (.executing function .skip
          (.sequence
            (.ifThenElse condition thenBranch elseBranch)
            continuation)
          targetLocals targetTemps targetMemory))
    (heval :
      ClightSemantics.EvalExpr model
        targetLocals targetTemps targetMemory
        condition conditionValue)
    (hbool :
      model.boolValue conditionValue condition.typeOf targetMemory =
        some decision) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState (.cases caseInfo) sourceResult where
  surfaceStatements := [surfaceCase]
  clightStatements :=
    [.sequence setup
      (.ifThenElse condition thenBranch elseBranch)]
  finalLoweringState := finalLoweringState
  traces :=
    model.emptyTrace ::
      setupTraces ++
        model.emptyTrace :: model.emptyTrace :: simulation.traces
  targetState := simulation.targetState
  emission := by
    simp [Direct.emitBasicBlock, hcaseEmission,
      Functor.map, Except.map]
  lowering :=
    lowerStatements_singleton hcaseLowering
  sourceExecution :=
    .cases hsourceRead hsourceTag hsourceSelection
      simulation.sourceExecution
  targetExecution := by
    have hselectedClight :
        selectedClightBody =
          Clight.Statement.sourceSeq
            (simulation.clightStatements ++ bodyTail) :=
      generated.loweredBody_eq hselectedEmission hselectedLowering
    have hbranch :
        ClightSemantics.Steps model functionEntry
          (.executing function
            (if decision then thenBranch else elseBranch)
            continuation targetLocals targetTemps targetMemory)
          simulation.traces simulation.targetState := by
      rw [hselectedBranch, hselectedClight]
      exact simulation.targetExecution
    simpa [Clight.Statement.sourceSeq] using
      optimizedIfExecution
        function setup condition thenBranch elseBranch continuation
        initialLocals targetLocals initialTemps targetTemps
        initialMemory targetMemory setupTraces simulation.traces
        conditionValue decision simulation.targetState
        hsetup heval hbool hbranch
  resultRelated := simulation.resultRelated

/--
Lift a recursively verified generated body through the general Surface-C
switch route. The recursive body runs under the exact continuation formed by
the remaining C switch suffix, preserving fallthrough in the target semantics
without assuming that suffix is absent.
-/
def BasicBlockSimulation.switchCases
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState bodyInitialLoweringState
      bodyFinalLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {selectedArmTail : Clight.LabeledStatements}
    {initialLocals targetLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps targetTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceDiscriminant : rt.Value}
    {sourceTag : Nat}
    {caseInfo : Cases .impure}
    {selectedBody : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyInitialLoweringState functionEntry function
        (.sequence
          (ClightSemantics.sequenceOfLabeledStatements selectedArmTail)
          (.switch continuation))
        targetLocals targetTemps targetMemory
        sourceJoins sourceState selectedBody sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    {surfaceCase selectedSurfaceBody : Surface.Statement}
    {setup selectedClightBody : Clight.Statement}
    {discriminant : Clight.Expr}
    {clightArms : Clight.LabeledStatements}
    {selectedLabel : Option Int}
    {discriminantValue : model.Value}
    {setupTraces : List model.Trace}
    (hcaseEmission :
      Direct.emitCases directContext caseInfo = .ok surfaceCase)
    (hcaseLowering :
      (ToClight.lowerStatement clightContext surfaceCase).run
          initialLoweringState =
        .ok
          (.sequence setup (.switch discriminant clightArms),
            finalLoweringState))
    (hselectedEmission :
      Direct.emitCode directContext selectedBody =
        .ok selectedSurfaceBody)
    (hselectedLowering :
      (ToClight.lowerStatement clightContext
          selectedSurfaceBody).run
          generated.bodyInitialLoweringState =
        .ok (selectedClightBody, bodyFinalLoweringState))
    (hselection :
      ClightSemantics.selectSwitch (Int.ofNat sourceTag) clightArms =
        .cons selectedLabel selectedClightBody selectedArmTail)
    (hsourceRead :
      rt.read sourceState caseInfo.discr =
        some sourceDiscriminant)
    (hsourceTag :
      rt.tag sourceDiscriminant sourceState =
        some sourceTag)
    (hsourceSelection :
      selectAlt? sourceTag caseInfo.alts.toList =
        some selectedBody)
    (hsetup :
      ClightSemantics.Steps model functionEntry
        (.executing function setup
          (.sequence
            (.switch discriminant clightArms)
            continuation)
          initialLocals initialTemps initialMemory)
        setupTraces
        (.executing function .skip
          (.sequence
            (.switch discriminant clightArms)
            continuation)
          targetLocals targetTemps targetMemory))
    (heval :
      ClightSemantics.EvalExpr model
        targetLocals targetTemps targetMemory
        discriminant discriminantValue)
    (hargument :
      model.switchArgument discriminantValue discriminant.typeOf =
        some (Int.ofNat sourceTag)) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState (.cases caseInfo) sourceResult where
  surfaceStatements := [surfaceCase]
  clightStatements :=
    [.sequence setup (.switch discriminant clightArms)]
  finalLoweringState := finalLoweringState
  traces :=
    model.emptyTrace ::
      setupTraces ++
        model.emptyTrace :: model.emptyTrace ::
          model.emptyTrace :: simulation.traces
  targetState := simulation.targetState
  emission := by
    simp [Direct.emitBasicBlock, hcaseEmission,
      Functor.map, Except.map]
  lowering :=
    lowerStatements_singleton hcaseLowering
  sourceExecution :=
    .cases hsourceRead hsourceTag hsourceSelection
      simulation.sourceExecution
  targetExecution := by
    have hselectedClight :
        selectedClightBody =
          Clight.Statement.sourceSeq
            (simulation.clightStatements ++ bodyTail) :=
      generated.loweredBody_eq hselectedEmission hselectedLowering
    have hbranch :
        ClightSemantics.Steps model functionEntry
          (.executing function
            (ClightSemantics.sequenceOfLabeledStatements
              (ClightSemantics.selectSwitch
                (Int.ofNat sourceTag) clightArms))
            (.switch continuation)
            targetLocals targetTemps targetMemory)
          (model.emptyTrace :: simulation.traces)
          simulation.targetState := by
      rw [hselection]
      simp only [ClightSemantics.sequenceOfLabeledStatements]
      rw [hselectedClight]
      exact .cons .sequence simulation.targetExecution
    have hswitch :=
      switchExecution function discriminant clightArms continuation
        targetLocals targetTemps targetMemory discriminantValue
        (Int.ofNat sourceTag)
        (model.emptyTrace :: simulation.traces)
        simulation.targetState heval hargument hbranch
    simpa [Clight.Statement.sourceSeq] using
      ClightSemantics.Steps.sequence_then
        function setup (.switch discriminant clightArms)
        continuation initialLocals targetLocals
        initialTemps targetTemps initialMemory targetMemory
        setupTraces
        (model.emptyTrace :: model.emptyTrace :: simulation.traces)
        simulation.targetState hsetup hswitch
  resultRelated := simulation.resultRelated

/--
Complete simulation constructor for every case list that uses the
general switch route. Both the enclosing Surface-C switch and its Clight
lowering are derived from the actual emitter and checked lowerer.
-/
def BasicBlockSimulation.emittedSwitchCases
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState discriminantState
      bodyInitialLoweringState bodyFinalLoweringState
      finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {selectedArmTail : Clight.LabeledStatements}
    {initialLocals targetLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps targetTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceDiscriminant : rt.Value}
    {sourceTag : Nat}
    {typeName : Name}
    {resultType : Lean.Expr}
    {discriminantId : FVarId}
    {alternatives : List (Alt .impure)}
    {selectedBody : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyInitialLoweringState functionEntry function
        (.sequence
          (ClightSemantics.sequenceOfLabeledStatements selectedArmTail)
          (.switch continuation))
        targetLocals targetTemps targetMemory
        sourceJoins sourceState selectedBody sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    {tagExpression : Surface.Expr}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {selectedSurfaceBody : Surface.Statement}
    {discriminantResult : ToClight.LoweredExpr}
    {clightArms : Clight.LabeledStatements}
    {selectedClightBody : Clight.Statement}
    {selectedLabel : Option Int}
    {discriminantValue : model.Value}
    {setupTraces : List model.Trace}
    (htagEmission :
      Direct.emitTag directContext discriminantId =
        .ok tagExpression)
    (hroute :
      caseAlternativesUseSwitch alternatives = true)
    (harmsEmission :
      Direct.emitSwitchArms directContext
          (Direct.switchReplacesFinal alternatives)
          alternatives =
        .ok surfaceArms)
    (hdiscriminantLowering :
      (ToClight.lowerExpr clightContext tagExpression).run
          initialLoweringState =
        .ok (discriminantResult, discriminantState))
    (harmsLowering :
      (ToClight.lowerArms clightContext surfaceArms).run
          discriminantState =
        .ok (clightArms, finalLoweringState))
    (hselectedEmission :
      Direct.emitCode directContext selectedBody =
        .ok selectedSurfaceBody)
    (hselectedLowering :
      (ToClight.lowerStatement clightContext
          selectedSurfaceBody).run
          generated.bodyInitialLoweringState =
        .ok (selectedClightBody, bodyFinalLoweringState))
    (hselection :
      ClightSemantics.selectSwitch (Int.ofNat sourceTag) clightArms =
        .cons selectedLabel selectedClightBody selectedArmTail)
    (hsourceRead :
      rt.read sourceState discriminantId =
        some sourceDiscriminant)
    (hsourceTag :
      rt.tag sourceDiscriminant sourceState =
        some sourceTag)
    (hsourceSelection :
      selectAlt? sourceTag alternatives =
        some selectedBody)
    (hsetup :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.makeSeq discriminantResult.setup)
          (.sequence
            (.switch discriminantResult.value clightArms)
            continuation)
          initialLocals initialTemps initialMemory)
        setupTraces
        (.executing function .skip
          (.sequence
            (.switch discriminantResult.value clightArms)
            continuation)
          targetLocals targetTemps targetMemory))
    (heval :
      ClightSemantics.EvalExpr model
        targetLocals targetTemps targetMemory
        discriminantResult.value discriminantValue)
    (hargument :
      model.switchArgument discriminantValue
          discriminantResult.value.typeOf =
        some (Int.ofNat sourceTag)) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState
      (.cases
        (.mk typeName resultType discriminantId
          ⟨alternatives⟩))
      sourceResult := by
  exact
    BasicBlockSimulation.switchCases generated
      (emitCases_switch directContext typeName resultType
        discriminantId alternatives tagExpression surfaceArms
        htagEmission hroute harmsEmission)
      (lower_switch clightContext initialLoweringState
        discriminantState finalLoweringState tagExpression
        surfaceArms discriminantResult clightArms
        hdiscriminantLowering harmsLowering)
      hselectedEmission hselectedLowering hselection
      hsourceRead hsourceTag hsourceSelection
      hsetup heval hargument

/--
Complete simulation constructor for the two-constructor
optimization. The source is an actual LCNF `Cases.mk`, the Surface statement
is produced by `Direct.emitCases`, and the target statement is produced by
the checked `ToClight` lowerer.
-/
def BasicBlockSimulation.optimizedTwoConstructorCases
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState conditionState thenState
      finalLoweringState basicInitialLoweringState :
      ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals branchLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps branchTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory branchMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceDiscriminant : rt.Value}
    {sourceTag : Nat}
    {typeName : Name}
    {resultType : Lean.Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody selectedBody : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        branchLocals branchTemps branchMemory
        sourceJoins sourceState selectedBody sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    {tagExpression literal : Surface.Expr}
    {thenSurfaceBody elseSurfaceBody : List Surface.Statement}
    {conditionResult : ToClight.LoweredExpr}
    {thenStatement elseStatement : Clight.Statement}
    {conditionValue : model.Value}
    {setupTraces : List model.Trace}
    (htagEmission :
      Direct.emitTag directContext discriminant =
        .ok tagExpression)
    (hthenEmission :
      Direct.emitCode directContext firstBody =
        .ok (.codeBlock thenSurfaceBody))
    (helseEmission :
      Direct.emitCode directContext secondBody =
        .ok (.codeBlock elseSurfaceBody))
    (hliteral :
      Direct.natLiteral directContext firstInfo.cidx =
        .ok literal)
    (hconditionLowering :
      (ToClight.lowerExpr clightContext
        (.binary .equal tagExpression literal
          (.int .signed))).run initialLoweringState =
        .ok (conditionResult, conditionState))
    (hthenLowering :
      (ToClight.lowerStatement clightContext
        (.codeBlock thenSurfaceBody)).run conditionState =
        .ok (thenStatement, thenState))
    (helseLowering :
      (ToClight.lowerStatement clightContext
        (.codeBlock elseSurfaceBody)).run thenState =
        .ok (elseStatement, finalLoweringState))
    (hbodyInitial :
      if firstInfo.cidx = sourceTag then
        generated.bodyInitialLoweringState = conditionState
      else
        generated.bodyInitialLoweringState = thenState)
    (hsourceRead :
      rt.read sourceState discriminant =
        some sourceDiscriminant)
    (hsourceTag :
      rt.tag sourceDiscriminant sourceState =
        some sourceTag)
    (hsourceSelection :
      selectAlt? sourceTag
          [.ctorAlt firstInfo firstBody,
            .ctorAlt secondInfo secondBody] =
        some selectedBody)
    (hsetup :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.makeSeq conditionResult.setup)
          (.sequence
            (.ifThenElse conditionResult.value
              thenStatement elseStatement)
            continuation)
          initialLocals initialTemps initialMemory)
        setupTraces
        (.executing function .skip
          (.sequence
            (.ifThenElse conditionResult.value
              thenStatement elseStatement)
            continuation)
          branchLocals branchTemps branchMemory))
    (heval :
      ClightSemantics.EvalExpr model
        branchLocals branchTemps branchMemory
        conditionResult.value conditionValue)
    (hcomparison :
      model.boolValue conditionValue
          conditionResult.value.typeOf branchMemory =
        some (decide (firstInfo.cidx = sourceTag))) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState
      (.cases
        (.mk typeName resultType discriminant
          #[.ctorAlt firstInfo firstBody,
            .ctorAlt secondInfo secondBody]))
      sourceResult := by
  have hselected :=
    selectAlt?_twoConstructors hsourceSelection
  have hcaseEmission :=
    emitCases_twoConstructors directContext typeName resultType
      discriminant firstInfo secondInfo firstBody secondBody
      tagExpression literal
      (.codeBlock thenSurfaceBody)
      (.codeBlock elseSurfaceBody)
      htagEmission hthenEmission helseEmission hliteral
  have hcaseLowering :=
    lower_optimizedIf_codeBlocks clightContext
      initialLoweringState conditionState thenState
      finalLoweringState
      (.binary .equal tagExpression literal (.int .signed))
      thenSurfaceBody elseSurfaceBody conditionResult
      thenStatement elseStatement
      hconditionLowering hthenLowering helseLowering
  by_cases hfirst : firstInfo.cidx = sourceTag
  · have hselectedBody : selectedBody = firstBody := by
      simpa [hfirst] using hselected
    subst selectedBody
    have hinitial :
        generated.bodyInitialLoweringState = conditionState := by
      simpa [hfirst] using hbodyInitial
    apply
      BasicBlockSimulation.optimizedCases
        (bodyFinalLoweringState := thenState)
        (decision := true)
        generated hcaseEmission hcaseLowering
        hthenEmission
    · rw [hinitial]
      exact hthenLowering
    · rfl
    · exact hsourceRead
    · exact hsourceTag
    · change
        selectAlt? sourceTag
            [.ctorAlt firstInfo firstBody,
              .ctorAlt secondInfo secondBody] =
          some firstBody
      exact hsourceSelection
    · exact hsetup
    · exact heval
    · simpa [hfirst] using hcomparison
  · have hselectedBody : selectedBody = secondBody := by
      simpa [hfirst] using hselected
    subst selectedBody
    have hinitial :
        generated.bodyInitialLoweringState = thenState := by
      simpa [hfirst] using hbodyInitial
    apply
      BasicBlockSimulation.optimizedCases
        (bodyFinalLoweringState := finalLoweringState)
        (decision := false)
        generated hcaseEmission hcaseLowering
        helseEmission
    · rw [hinitial]
      exact helseLowering
    · rfl
    · exact hsourceRead
    · exact hsourceTag
    · change
        selectAlt? sourceTag
            [.ctorAlt firstInfo firstBody,
              .ctorAlt secondInfo secondBody] =
          some secondBody
      exact hsourceSelection
    · exact hsetup
    · exact heval
    · simpa [hfirst] using hcomparison

/--
Complete simulation constructor for the constructor/default
optimization.
-/
def BasicBlockSimulation.optimizedConstructorDefaultCases
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState conditionState thenState
      finalLoweringState basicInitialLoweringState :
      ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals branchLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps branchTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory branchMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceDiscriminant : rt.Value}
    {sourceTag : Nat}
    {typeName : Name}
    {resultType : Lean.Expr}
    {discriminant : FVarId}
    {info : CtorInfo}
    {thenCode elseCode selectedBody : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        branchLocals branchTemps branchMemory
        sourceJoins sourceState selectedBody sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    {tagExpression literal : Surface.Expr}
    {thenSurfaceBody elseSurfaceBody : List Surface.Statement}
    {conditionResult : ToClight.LoweredExpr}
    {thenStatement elseStatement : Clight.Statement}
    {conditionValue : model.Value}
    {setupTraces : List model.Trace}
    (htagEmission :
      Direct.emitTag directContext discriminant =
        .ok tagExpression)
    (hthenEmission :
      Direct.emitCode directContext thenCode =
        .ok (.codeBlock thenSurfaceBody))
    (helseEmission :
      Direct.emitCode directContext elseCode =
        .ok (.codeBlock elseSurfaceBody))
    (hliteral :
      Direct.natLiteral directContext info.cidx =
        .ok literal)
    (hconditionLowering :
      (ToClight.lowerExpr clightContext
        (.binary .equal tagExpression literal
          (.int .signed))).run initialLoweringState =
        .ok (conditionResult, conditionState))
    (hthenLowering :
      (ToClight.lowerStatement clightContext
        (.codeBlock thenSurfaceBody)).run conditionState =
        .ok (thenStatement, thenState))
    (helseLowering :
      (ToClight.lowerStatement clightContext
        (.codeBlock elseSurfaceBody)).run thenState =
        .ok (elseStatement, finalLoweringState))
    (hbodyInitial :
      if info.cidx = sourceTag then
        generated.bodyInitialLoweringState = conditionState
      else
        generated.bodyInitialLoweringState = thenState)
    (hsourceRead :
      rt.read sourceState discriminant =
        some sourceDiscriminant)
    (hsourceTag :
      rt.tag sourceDiscriminant sourceState =
        some sourceTag)
    (hsourceSelection :
      selectAlt? sourceTag
          [.ctorAlt info thenCode, .default elseCode] =
        some selectedBody)
    (hsetup :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.makeSeq conditionResult.setup)
          (.sequence
            (.ifThenElse conditionResult.value
              thenStatement elseStatement)
            continuation)
          initialLocals initialTemps initialMemory)
        setupTraces
        (.executing function .skip
          (.sequence
            (.ifThenElse conditionResult.value
              thenStatement elseStatement)
            continuation)
          branchLocals branchTemps branchMemory))
    (heval :
      ClightSemantics.EvalExpr model
        branchLocals branchTemps branchMemory
        conditionResult.value conditionValue)
    (hcomparison :
      model.boolValue conditionValue
          conditionResult.value.typeOf branchMemory =
        some (decide (info.cidx = sourceTag))) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState
      (.cases
        (.mk typeName resultType discriminant
          #[.ctorAlt info thenCode, .default elseCode]))
      sourceResult := by
  have hselected :=
    selectAlt?_constructorDefault hsourceSelection
  have hcaseEmission :=
    emitCases_constructorDefault directContext typeName resultType
      discriminant info thenCode elseCode tagExpression literal
      (.codeBlock thenSurfaceBody)
      (.codeBlock elseSurfaceBody)
      htagEmission hthenEmission helseEmission hliteral
  have hcaseLowering :=
    lower_optimizedIf_codeBlocks clightContext
      initialLoweringState conditionState thenState
      finalLoweringState
      (.binary .equal tagExpression literal (.int .signed))
      thenSurfaceBody elseSurfaceBody conditionResult
      thenStatement elseStatement
      hconditionLowering hthenLowering helseLowering
  by_cases htag : info.cidx = sourceTag
  · have hselectedBody : selectedBody = thenCode := by
      simpa [htag] using hselected
    subst selectedBody
    have hinitial :
        generated.bodyInitialLoweringState = conditionState := by
      simpa [htag] using hbodyInitial
    apply
      BasicBlockSimulation.optimizedCases
        (bodyFinalLoweringState := thenState)
        (decision := true)
        generated hcaseEmission hcaseLowering
        hthenEmission
    · rw [hinitial]
      exact hthenLowering
    · rfl
    · exact hsourceRead
    · exact hsourceTag
    · change
        selectAlt? sourceTag
            [.ctorAlt info thenCode, .default elseCode] =
          some thenCode
      exact hsourceSelection
    · exact hsetup
    · exact heval
    · simpa [htag] using hcomparison
  · have hselectedBody : selectedBody = elseCode := by
      simpa [htag] using hselected
    subst selectedBody
    have hinitial :
        generated.bodyInitialLoweringState = thenState := by
      simpa [htag] using hbodyInitial
    apply
      BasicBlockSimulation.optimizedCases
        (bodyFinalLoweringState := finalLoweringState)
        (decision := false)
        generated hcaseEmission hcaseLowering
        helseEmission
    · rw [hinitial]
      exact helseLowering
    · rfl
    · exact hsourceRead
    · exact hsourceTag
    · change
        selectAlt? sourceTag
            [.ctorAlt info thenCode, .default elseCode] =
          some elseCode
      exact hsourceSelection
    · exact hsetup
    · exact heval
    · simpa [htag] using hcomparison

end LeanCodegen.EmitC.SemanticBridge

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the `congr_simp`
lemmas below. -/
attribute [local simp] LeanCodegen.EmitC.SemanticBridge.OptimizedIfLowering.mk.congr_simp
  LeanCodegen.EmitC.SemanticBridge.SelectedOptimizedCaseLowering.mk.congr_simp
