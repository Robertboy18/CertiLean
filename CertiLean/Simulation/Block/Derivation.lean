/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Block.Edge

/-!
# Recursive derivations of basic-block simulations

`BasicBlockDerivation` is the syntax-exhaustive, recursive form of a complete
basic-block simulation for impure LCNF code. It has one leaf constructor per
control-flow endpoint (self tail call, jump, cases, return, unreachable), a `joinPoint`
constructor that extends the source join environment without changing the emitted block,
and a `successor` constructor that composes a derivation of the exact child with the
resources of one edge. The self-tail leaf keeps the positive `Direct.isTailCall`
decision made by the emitter.

`RecursiveBasicBlockSimulation` packages a simulation with its derivation.
-/

@[expose] public section

namespace CertiLean.EmitC.RecursiveSimulation

open Lean

open Lean.Compiler.LCNF

open CertiLean.CompCert.V318

open CertiLean.EmitC.SemanticBridge

/--
A recursive derivation of a basic-block simulation.

Each control-flow endpoint has its own leaf constructor. In particular, the
self-tail leaf retains the exact positive `Direct.isTailCall` decision used by
the emitter. Join declarations use `joinPoint`, which extends the
source join environment without changing the emitted basic block. Every other
continuation-bearing constructor must enter through `successor`, which carries
both a derivation for its exact child and the compiler/source/target resources
that compose that child into the current node.
-/
inductive BasicBlockDerivation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function) :
    (continuation : ClightSemantics.Continuation model) →
    (clightTail : List Clight.Statement) →
    {initialLoweringState : ToClight.State} →
    {targetLocals : ClightSemantics.LocalEnvironment model} →
    {targetTemps : ClightSemantics.TempEnvironment model} →
    {targetMemory : model.Memory} →
    {sourceJoins : JoinEnv} →
    {sourceState : rt.State} →
    {code : Code .impure} →
    {sourceResult : ExecResult rt} →
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState code sourceResult clightTail →
    Type where
  | selfTail
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (selected :
        Direct.isTailCall directContext (.let declaration next) = true)
      (simulation :
        BasicBlockSimulation resultRelation directContext clightContext
          initialLoweringState functionEntry function continuation
          targetLocals targetTemps targetMemory
          sourceJoins sourceState (.let declaration next) sourceResult
          clightTail) :
      BasicBlockDerivation resultRelation directContext clightContext
        functionEntry function continuation clightTail simulation
  | jump
      {finalLoweringState bodyLoweringState : ToClight.State}
      {bodyContinuation : ClightSemantics.Continuation model}
      {bodyLocals : ClightSemantics.LocalEnvironment model}
      {bodyTemps : ClightSemantics.TempEnvironment model}
      {bodyMemory : model.Memory}
      {boundState : rt.State}
      {joinId : FVarId}
      {arguments : Array (Arg .impure)}
      {join : FunDecl .impure}
      {sourceArguments : List rt.Value}
      {surfaceArguments : List Surface.Expr}
      {assignments : List Surface.Statement}
      {sourceResult : ExecResult rt}
      {bodyStatements : List Clight.Statement}
      {bodyTail : List Clight.Statement}
      {body :
        BasicBlockSimulation resultRelation directContext clightContext
          bodyLoweringState functionEntry function bodyContinuation
          bodyLocals bodyTemps bodyMemory
          sourceJoins boundState join.value sourceResult bodyTail}
      (bodyDerivation :
        BasicBlockDerivation resultRelation directContext clightContext
          functionEntry function bodyContinuation bodyTail body)
      (resources :
        BasicBlockJump.Resources
          (initialLoweringState := initialLoweringState)
          (finalLoweringState := finalLoweringState)
          (targetLocals := targetLocals)
          (targetTemps := targetTemps)
          (targetMemory := targetMemory)
          (sourceState := sourceState)
          (fvarId := joinId)
          (arguments := arguments)
          (sourceArguments := sourceArguments)
          (surfaceArguments := surfaceArguments)
          (assignments := assignments)
          (bodyStatements := bodyStatements)
          (clightTail := clightTail)
          body) :
      BasicBlockDerivation resultRelation directContext clightContext
        functionEntry function continuation clightTail
        resources.toSimulation
  | cases
      {bodyInitialLoweringState : ToClight.State}
      {bodyContinuation : ClightSemantics.Continuation model}
      {bodyLocals : ClightSemantics.LocalEnvironment model}
      {bodyTemps : ClightSemantics.TempEnvironment model}
      {bodyMemory : model.Memory}
      {selectedBody : Code .impure}
      {bodyTail : List Clight.Statement}
      {body :
        BasicBlockSimulation resultRelation directContext clightContext
          bodyInitialLoweringState functionEntry function bodyContinuation
          bodyLocals bodyTemps bodyMemory
          sourceJoins sourceState selectedBody sourceResult bodyTail}
      {caseInfo : Cases .impure}
      (bodyDerivation :
        BasicBlockDerivation resultRelation directContext clightContext
          functionEntry function bodyContinuation bodyTail body)
      (simulation :
        BasicBlockSimulation resultRelation directContext clightContext
          initialLoweringState functionEntry function continuation
          targetLocals targetTemps targetMemory
          sourceJoins sourceState (.cases caseInfo) sourceResult clightTail) :
      BasicBlockDerivation resultRelation directContext clightContext
        functionEntry function continuation clightTail simulation
  | return
      {fvarId : FVarId}
      (simulation :
        BasicBlockSimulation resultRelation directContext clightContext
          initialLoweringState functionEntry function continuation
          targetLocals targetTemps targetMemory
          sourceJoins sourceState (.return fvarId) sourceResult clightTail) :
      BasicBlockDerivation resultRelation directContext clightContext
        functionEntry function continuation clightTail simulation
  | unreachable
      {type : Lean.Expr}
      (simulation :
        BasicBlockSimulation resultRelation directContext clightContext
          initialLoweringState functionEntry function continuation
          targetLocals targetTemps targetMemory
          sourceJoins sourceState (.unreach type) sourceResult clightTail) :
      BasicBlockDerivation resultRelation directContext clightContext
        functionEntry function continuation clightTail simulation
  | joinPoint
      {declaration : FunDecl .impure}
      {next : Code .impure}
      {child :
        BasicBlockSimulation resultRelation directContext clightContext
          initialLoweringState functionEntry function continuation
          targetLocals targetTemps targetMemory
          (JoinEnv.insert sourceJoins declaration) sourceState
          next sourceResult clightTail}
      (childDerivation :
        BasicBlockDerivation resultRelation directContext clightContext
          functionEntry function continuation clightTail child) :
      BasicBlockDerivation resultRelation directContext clightContext
        functionEntry function continuation clightTail
        (BasicBlockSimulation.joinPoint child)
  | successor
      {middleLoweringState : ToClight.State}
      {childLocals : ClightSemantics.LocalEnvironment model}
      {childTemps : ClightSemantics.TempEnvironment model}
      {childMemory : model.Memory}
      {childState : rt.State}
      {next : Code .impure}
      {child :
        BasicBlockSimulation resultRelation directContext clightContext
          middleLoweringState functionEntry function continuation
          childLocals childTemps childMemory
          sourceJoins childState next sourceResult clightTail}
      (childDerivation :
        BasicBlockDerivation resultRelation directContext clightContext
          functionEntry function continuation clightTail child)
      (shape : BasicBlockSuccessor directContext code next)
      {sourceExecution :
        Exec rt sourceJoins sourceState code sourceResult}
      (resources :
        BasicBlockSuccessor.Resources
          (initialLoweringState := initialLoweringState)
          (initialLocals := targetLocals)
          (initialTemps := targetTemps)
          (initialMemory := targetMemory)
          shape child sourceExecution) :
      BasicBlockDerivation resultRelation directContext clightContext
        functionEntry function continuation clightTail
        resources.toSimulation

/-- A packaged complete basic-block simulation and its recursive derivation. -/
structure RecursiveBasicBlockSimulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (code : Code .impure)
    (sourceResult : ExecResult rt)
    (clightTail : List Clight.Statement := []) : Type where
  simulation :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState code sourceResult clightTail
  derivation :
    BasicBlockDerivation resultRelation directContext clightContext
      functionEntry function continuation clightTail simulation

end CertiLean.EmitC.RecursiveSimulation
