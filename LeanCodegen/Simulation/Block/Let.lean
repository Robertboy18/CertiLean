/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.Basic

/-!
# Basic-block simulation of jumps and lets

`BasicBlockSimulation` constructors for successors that the emitter compiles into a
statement prefix. Join points and persistent reference-count operations add no target
statements (`joinPoint`, `persistentIncrement`, `persistentDecrement`). Jumps compose
the parallel parameter assignments and `goto` with the simulated join body, either
directly (`jump`), from the emitted statement list (`jumpEmitted`), or from checked
assignment-prefix and resolved-label certificates (`jumpResolved`).

For non-tail lets, `prependStatements` and `prependStatement` put emitted statements in
front of a verified suffix, and `ordinaryLet` handles the general `emitLet` case.
`ordinaryLetExternalCallVariableAssignment` handles a non-void runtime call assigned to a
local.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
A join-point declaration `.jp declaration next` adds no target statements: a simulation of `next`
with `declaration` inserted into the source join environment is a simulation of
`.jp declaration next` with the same emitted statements, lowering, traces and target execution.
-/
def BasicBlockSimulation.joinPoint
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
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        (sourceJoins.insert declaration) sourceState next sourceResult
        clightTail) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jp declaration next) sourceResult
      clightTail where
  surfaceStatements := simulation.surfaceStatements
  clightStatements := simulation.clightStatements
  finalLoweringState := simulation.finalLoweringState
  traces := simulation.traces
  targetState := simulation.targetState
  emission := by
    simpa only [Direct.emitBasicBlock] using simulation.emission
  lowering := simulation.lowering
  sourceExecution := .joinPoint simulation.sourceExecution
  targetExecution := simulation.targetExecution
  resultRelated := simulation.resultRelated

/--
Compose a jump with the simulation of its selected join body. The
target-prefix premise covers the exact generated parallel-assignment list and
`goto`, ending at the already lowered body found by Clight label lookup.
-/
def BasicBlockSimulation.jump
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory bodyMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {surfaceArguments : List Surface.Expr}
    {assignments : List Surface.Statement}
    {clightStatements : List Clight.Statement}
    {sourceResult : ExecResult rt}
    {jumpTraces : List model.Trace}
    {clightTail bodyTail : List Clight.Statement}
    (hdirectJoin :
      directContext.joinInfo fvarId = some join)
    (hsourceJoin :
      sourceJoins fvarId = some join)
    (harity :
      arguments.size = join.params.size)
    (hsurfaceArguments :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (hassignments :
      (join.params.toList.zip surfaceArguments).mapM
          (fun assignment => do
            return Surface.Statement.assign
              (← Direct.parameterExpression assignment.1)
              assignment.2) =
        .ok assignments)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hbind :
      bindParams rt join.params.toList sourceArguments sourceState =
        some boundState)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyLoweringState functionEntry function bodyContinuation
        bodyLocals bodyTemps bodyMemory
        sourceJoins boundState join.value sourceResult bodyTail)
    (hlowering :
      (ToClight.lowerStatements clightContext
        (assignments ++
          [Surface.Statement.goto
            (Direct.binderName join.binderName)])).run
          initialLoweringState =
        .ok (clightStatements, finalLoweringState))
    (htarget :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.sourceSeq
            (clightStatements ++ clightTail))
          continuation targetLocals targetTemps targetMemory)
        jumpTraces
        (.executing function
          (Clight.Statement.sourceSeq
            (simulation.clightStatements ++ bodyTail))
          bodyContinuation bodyLocals bodyTemps bodyMemory)) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      clightTail where
  surfaceStatements :=
    assignments ++
      [Surface.Statement.goto (Direct.binderName join.binderName)]
  clightStatements :=
    clightStatements
  finalLoweringState :=
    finalLoweringState
  traces :=
    jumpTraces ++ simulation.traces
  targetState :=
    simulation.targetState
  emission :=
    emit_jump hdirectJoin harity hsurfaceArguments hassignments
  lowering :=
    hlowering
  sourceExecution :=
    .jump hsourceJoin hsourceArguments hbind simulation.sourceExecution
  targetExecution :=
    htarget.trans simulation.targetExecution
  resultRelated :=
    simulation.resultRelated

/--
Compose a jump from the exact emitted Surface-C statement list.

This form separates the declaration used by source join lookup and parameter
binding from the declaration selected internally by `Direct.emitBasicBlock`.
The caller proves their observable emitted interfaces agree and supplies the
resulting emission equation directly.
-/
def BasicBlockSimulation.jumpEmitted
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory bodyMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {assignments : List Surface.Statement}
    {clightStatements : List Clight.Statement}
    {sourceResult : ExecResult rt}
    {jumpTraces : List model.Trace}
    {clightTail bodyTail : List Clight.Statement}
    (hemitted :
      Direct.emitBasicBlock directContext (.jmp fvarId arguments) =
        .ok
          (assignments ++
            [Surface.Statement.goto
              (Direct.binderName join.binderName)]))
    (hsourceJoin :
      sourceJoins fvarId = some join)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hbind :
      bindParams rt join.params.toList sourceArguments sourceState =
        some boundState)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyLoweringState functionEntry function bodyContinuation
        bodyLocals bodyTemps bodyMemory
        sourceJoins boundState join.value sourceResult bodyTail)
    (hlowering :
      (ToClight.lowerStatements clightContext
        (assignments ++
          [Surface.Statement.goto
            (Direct.binderName join.binderName)])).run
          initialLoweringState =
        .ok (clightStatements, finalLoweringState))
    (htarget :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.sourceSeq
            (clightStatements ++ clightTail))
          continuation targetLocals targetTemps targetMemory)
        jumpTraces
        (.executing function
          (Clight.Statement.sourceSeq
            (simulation.clightStatements ++ bodyTail))
          bodyContinuation bodyLocals bodyTemps bodyMemory)) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      clightTail where
  surfaceStatements :=
    assignments ++
      [Surface.Statement.goto (Direct.binderName join.binderName)]
  clightStatements :=
    clightStatements
  finalLoweringState :=
    finalLoweringState
  traces :=
    jumpTraces ++ simulation.traces
  targetState :=
    simulation.targetState
  emission :=
    hemitted
  lowering :=
    hlowering
  sourceExecution :=
    .jump hsourceJoin hsourceArguments hbind simulation.sourceExecution
  targetExecution :=
    htarget.trans simulation.targetExecution
  resultRelated :=
    simulation.resultRelated

/--
Instantiate `BasicBlockSimulation.jump` from the checked assignment-prefix and
resolved-label certificate, so neither whole-list lowering nor target control
transfer remains as an unstructured premise.
-/
def BasicBlockSimulation.jumpResolved
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory bodyMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {surfaceArguments : List Surface.Expr}
    {assignments : List Surface.Statement}
    {sourceResult : ExecResult rt}
    {bodyStatements : List Clight.Statement}
    {clightTail bodyTail : List Clight.Statement}
    (hdirectJoin :
      directContext.joinInfo fvarId = some join)
    (hsourceJoin :
      sourceJoins fvarId = some join)
    (harity :
      arguments.size = join.params.size)
    (hsurfaceArguments :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (hassignments :
      (join.params.toList.zip surfaceArguments).mapM
          (fun assignment => do
            return Surface.Statement.assign
              (← Direct.parameterExpression assignment.1)
              assignment.2) =
        .ok assignments)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hbind :
      bindParams rt join.params.toList sourceArguments sourceState =
        some boundState)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyLoweringState functionEntry function bodyContinuation
        bodyLocals bodyTemps bodyMemory
        sourceJoins boundState join.value sourceResult bodyTail)
    (target :
      JumpTargetExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation bodyContinuation
        targetLocals bodyLocals targetTemps bodyTemps
        targetMemory bodyMemory assignments
        (Direct.binderName join.binderName)
        clightTail
        bodyStatements
        (simulation.clightStatements ++ bodyTail)) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      clightTail :=
  BasicBlockSimulation.jump
    hdirectJoin hsourceJoin harity hsurfaceArguments hassignments
    hsourceArguments hbind simulation target.lowering
    target.targetExecution

/--
A persistent reference-count increment `.inc fvarId count check true next` adds no target
statements: when `fvarId` reads as `sourceValue` in `sourceState` and the runtime increment of
`sourceValue` takes `sourceState` to `sourceState'`, a simulation of `next` from `sourceState'` is a
simulation of the increment from `sourceState` with the same emitted statements, lowering, traces
and target execution.
-/
def BasicBlockSimulation.persistentIncrement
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
    {sourceState sourceState' : rt.State}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {clightTail : List Clight.Statement}
    (hread :
      rt.read sourceState fvarId = some sourceValue)
    (hincrement :
      rt.increment sourceValue count check true
        sourceState sourceState')
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState' next sourceResult clightTail) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState
      (.inc fvarId count check true next) sourceResult clightTail where
  surfaceStatements := simulation.surfaceStatements
  clightStatements := simulation.clightStatements
  finalLoweringState := simulation.finalLoweringState
  traces := simulation.traces
  targetState := simulation.targetState
  emission := by
    simpa only [Direct.emitBasicBlock, ite_true] using
      simulation.emission
  lowering := simulation.lowering
  sourceExecution :=
    .increment hread hincrement simulation.sourceExecution
  targetExecution := simulation.targetExecution
  resultRelated := simulation.resultRelated

/--
A persistent reference-count decrement `.dec fvarId count check true objects next` adds no target
statements: when `fvarId` reads as `sourceValue` in `sourceState` and the runtime decrement of
`sourceValue` takes `sourceState` to `sourceState'`, a simulation of `next` from `sourceState'` is a
simulation of the decrement from `sourceState` with the same emitted statements, lowering, traces
and target execution.
-/
def BasicBlockSimulation.persistentDecrement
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
    {sourceState sourceState' : rt.State}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {clightTail : List Clight.Statement}
    (hread :
      rt.read sourceState fvarId = some sourceValue)
    (hdecrement :
      rt.decrement sourceValue count check true objects
        sourceState sourceState')
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState' next sourceResult clightTail) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState
      (.dec fvarId count check true objects next) sourceResult
      clightTail where
  surfaceStatements := simulation.surfaceStatements
  clightStatements := simulation.clightStatements
  finalLoweringState := simulation.finalLoweringState
  traces := simulation.traces
  targetState := simulation.targetState
  emission := by
    simpa only [Direct.emitBasicBlock, ite_true] using
      simulation.emission
  lowering := simulation.lowering
  sourceExecution :=
    .decrement hread hdecrement simulation.sourceExecution
  targetExecution := simulation.targetExecution
  resultRelated := simulation.resultRelated

/--
Prepend an arbitrary emitted statement list to a recursively verified suffix.
The target premise starts from the exact right-associated `sourceSeq` of the
concatenated Clight lists and runs to the suffix entry state. This is the
composition rule needed by `emitLet`, whose output may contain
multiple statements.
-/
def BasicBlockSimulation.prependStatements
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
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState sourceState' : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {surfacePrefix : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    {prefixTraces : List model.Trace}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins sourceState' next sourceResult clightTail)
    (hemission :
      Direct.emitBasicBlock directContext code =
        .ok (surfacePrefix ++ simulation.surfaceStatements))
    (hlowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialLoweringState =
        .ok (clightPrefix, middleLoweringState))
    (hsource :
      Exec rt sourceJoins sourceState code sourceResult)
    (hprefix :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.sourceSeq
            ((clightPrefix ++ simulation.clightStatements) ++
              clightTail))
          continuation targetLocals targetTemps targetMemory)
        prefixTraces
        (.executing function
          (Clight.Statement.sourceSeq
            (simulation.clightStatements ++ clightTail))
          continuation targetLocals' targetTemps' targetMemory')) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState code sourceResult clightTail where
  surfaceStatements :=
    surfacePrefix ++ simulation.surfaceStatements
  clightStatements :=
    clightPrefix ++ simulation.clightStatements
  finalLoweringState :=
    simulation.finalLoweringState
  traces :=
    prefixTraces ++ simulation.traces
  targetState :=
    simulation.targetState
  emission :=
    hemission
  lowering :=
    ToClight.lowerStatements_append clightContext
      surfacePrefix simulation.surfaceStatements
      initialLoweringState middleLoweringState
      simulation.finalLoweringState
      clightPrefix simulation.clightStatements
      hlowering simulation.lowering
  sourceExecution :=
    hsource
  targetExecution :=
    hprefix.trans simulation.targetExecution
  resultRelated :=
    simulation.resultRelated

/--
Recursive step for every non-tail LCNF `let`. The concrete
`emitLet` statement list and its target execution remain explicit, while this
constructor proves exact concatenation, lowering-state handoff, source
binding, and continuation composition once.
-/
def BasicBlockSimulation.ordinaryLet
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
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {surfacePrefix : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    {prefixTraces : List model.Trace}
    {clightTail : List Clight.Statement}
    (hnotTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (hemit :
      Direct.emitLet directContext declaration =
        .ok surfacePrefix)
    (hlowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialLoweringState =
        .ok (clightPrefix, middleLoweringState))
    (hvalue :
      EvalLet rt sourceState declaration.type declaration.value
        evaluatedState sourceValue)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult clightTail)
    (hprefix :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.sourceSeq
            ((clightPrefix ++ simulation.clightStatements) ++
              clightTail))
          continuation targetLocals targetTemps targetMemory)
        prefixTraces
        (.executing function
          (Clight.Statement.sourceSeq
            (simulation.clightStatements ++ clightTail))
          continuation targetLocals' targetTemps' targetMemory')) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult
      clightTail :=
  BasicBlockSimulation.prependStatements simulation
    (by
      simp only [Direct.emitBasicBlock, hnotTail, Bool.false_eq_true,
        ite_false]
      rw [hemit, simulation.emission]
      rfl)
    hlowering
    (.letStep hvalue simulation.sourceExecution)
    hprefix

/--
Prepend one emitted and lowered statement to an already verified basic-block
suffix. The target prefix runs under the exact sequence continuation that
contains the suffix, so changes to memory and temporaries are handed to the
suffix execution explicitly.
-/
def BasicBlockSimulation.prependStatement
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
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState sourceState' : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {prefixTraces : List model.Trace}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins sourceState' next sourceResult clightTail)
    (hemission :
      Direct.emitBasicBlock directContext code =
        .ok (surfaceStatement :: simulation.surfaceStatements))
    (hlowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialLoweringState =
        .ok (clightStatement, middleLoweringState))
    (hsource :
      Exec rt sourceJoins sourceState code sourceResult)
    (hprefix :
      ClightSemantics.Steps model functionEntry
        (.executing function clightStatement
          (.sequence
            (Clight.Statement.sourceSeq
              (simulation.clightStatements ++ clightTail))
            continuation)
          targetLocals targetTemps targetMemory)
        prefixTraces
        (.executing function .skip
          (.sequence
            (Clight.Statement.sourceSeq
              (simulation.clightStatements ++ clightTail))
            continuation)
          targetLocals' targetTemps' targetMemory'))
    (hstatement :
      clightStatement ≠ .skip)
    (hsuffix :
      Clight.Statement.sourceSeq
        (simulation.clightStatements ++ clightTail) ≠ .skip) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState code sourceResult clightTail where
  surfaceStatements :=
    surfaceStatement :: simulation.surfaceStatements
  clightStatements :=
    clightStatement :: simulation.clightStatements
  finalLoweringState :=
    simulation.finalLoweringState
  traces :=
    model.emptyTrace ::
      prefixTraces ++ model.emptyTrace :: simulation.traces
  targetState :=
    simulation.targetState
  emission :=
    hemission
  lowering :=
    ToClight.lowerStatements_cons clightContext
      surfaceStatement simulation.surfaceStatements
      initialLoweringState middleLoweringState
      simulation.finalLoweringState
      clightStatement simulation.clightStatements
      hlowering simulation.lowering
  sourceExecution :=
    hsource
  targetExecution := by
    clight_steps [hprefix, simulation.targetExecution]
  resultRelated :=
    simulation.resultRelated

/--
End-to-end recursive step for a non-tail `let` emitted as a
non-void runtime call assigned to a local variable. The checked lowering calls
into a fresh Clight temporary, stores the returned value, and continues with
the recursively verified suffix.
-/
def BasicBlockSimulation.ordinaryLetExternalCallVariableAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory callMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {surfaceLeft surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {surfaceResult : Surface.CType}
    {clightLeft clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue converted : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (hnotTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (hemit :
      Direct.emitLet directContext declaration =
        .ok
          [.assign surfaceLeft
            (.call surfaceFunction surfaceArguments surfaceResult)])
    (hnonvoid : surfaceResult ≠ .void)
    (hlowerLeft :
      (ToClight.lowerLValue clightContext surfaceLeft).run
          initialLoweringState =
        .ok
          (([], .variable clightLeft), leftLoweringState))
    (hlowerFunction :
      (ToClight.lowerExpr clightContext surfaceFunction).run
          leftLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionLoweringState =
        .ok
          (([], clightArguments), argumentLoweringState))
    (hlowerResult :
      ToClight.ofType clightContext surfaceResult =
        .ok clightResult)
    (hfresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
    (hvalue :
      EvalLet rt sourceState declaration.type declaration.value
        evaluatedState sourceValue)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals (targetTemps.set result resultValue) finalMemory
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult)
    (hclassify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (hevalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (hevalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (hfind :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (hexternal :
      model.externalCall external argumentValues targetMemory
        trace resultValue callMemory)
    (hlvalue :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set result resultValue)
        callMemory clightLeft block offset bitfield)
    (hcast :
      model.cast resultValue clightResult clightLeft.typeOf
          callMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf callMemory
        block offset bitfield converted finalMemory)
    (hsuffix :
      Clight.Statement.sourceSeq simulation.clightStatements ≠
        .skip) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult :=
  BasicBlockSimulation.prependStatement simulation
    (by
      simp only [Direct.emitBasicBlock, hnotTail, Bool.false_eq_true,
        ite_false]
      rw [hemit, simulation.emission]
      rfl)
    (ToClight.lower_assignment_call_no_setup
      clightContext initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState surfaceLeft surfaceFunction
      surfaceArguments surfaceResult (.variable clightLeft)
      clightFunction clightArguments clightResult result
      hnonvoid hlowerLeft hlowerFunction hlowerArguments
      hlowerResult hfresh)
    (.letStep hvalue simulation.sourceExecution)
    (by
      clight_steps [hclassify, hevalFunction, hevalArguments, hfind,
        hexternal, hlvalue, hcast, hassign])
    (by
      intro hequality
      cases hequality)
    (by
      simpa only [List.append_nil] using hsuffix)

end LeanCodegen.EmitC.SemanticBridge
