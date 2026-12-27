/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Body

/-!
# Recursive simulation edges over `Exec`

The source execution relation is a `Prop`, while a generated-C simulation carries
data, so recursive simulations are stated as `Nonempty` existence at a source/target
entry relation. This module defines `RecursiveEntryRelation` and
`RecursiveSimulationExistence` and the edge laws for successors and jumps, which
extend the existence of a child simulation to its parent.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/--
An invariant relating one source execution point to one target basic-block
entry configuration.

The Clight tail is part of the relation because selected case arms and jumps
run under continuations that differ from the root function continuation.
-/
def RecursiveEntryRelation
    (rt : RuntimeModel)
    (model : ClightSemantics.Model) :=
  ToClight.State →
    ClightSemantics.Continuation model →
    ClightSemantics.LocalEnvironment model →
    ClightSemantics.TempEnvironment model →
    model.Memory →
    JoinEnv →
    rt.State →
    Code .impure →
    ExecResult rt →
    List Clight.Statement →
    Prop

/--
Propositional existence of a recursive simulation for every target entry
configuration admitted by `entryRelation`. The simulation entered under
`continuation` relates results by `resultRelation continuation.callContinuation`,
so `resultRelation` may fix the continuation the function returns to.
-/
def RecursiveSimulationExistence
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ClightSemantics.Continuation model →
        ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (entryRelation : RecursiveEntryRelation rt model)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (code : Code .impure)
    (sourceResult : ExecResult rt) : Prop :=
  ∀ {initialLoweringState : ToClight.State}
      {continuation : ClightSemantics.Continuation model}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {targetMemory : model.Memory}
      {clightTail : List Clight.Statement},
    entryRelation initialLoweringState continuation targetLocals targetTemps
        targetMemory sourceJoins sourceState code sourceResult clightTail →
      Nonempty
        (RecursiveSimulation.RecursiveBasicBlockSimulation
          (PinnedResultRelation
            (resultRelation continuation.callContinuation) sourceResult)
          directContext clightContext initialLoweringState functionEntry
          function continuation targetLocals targetTemps targetMemory
          sourceJoins sourceState code sourceResult clightTail)

end CertiLean.EmitC.Simulation

/-!
## Jump laws for execution induction

A source jump changes both the source program point and the target execution
context. The selected join body runs after parallel parameter assignment and
under the continuation reached by the generated `goto`.

This module makes that context change explicit. The induction hypothesis is
requested at the selected join body's exact target entry; the local law then
provides the checked jump resources needed to compose the parent.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/-- Hidden compiler and target witnesses for one checked jump edge. -/
structure JumpEdgeResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    {initialLoweringState bodyLoweringState : ToClight.State}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory bodyMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : Lean.FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {sourceResult : ExecResult rt}
    {clightTail bodyTail : List Clight.Statement}
    (body :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext clightContext bodyLoweringState functionEntry function
        bodyContinuation bodyLocals bodyTemps bodyMemory sourceJoins
        boundState declaration.value sourceResult bodyTail) : Type where
  finalLoweringState : ToClight.State
  surfaceArguments : List Surface.Expr
  assignments : List Surface.Statement
  bodyStatements : List Clight.Statement
  resources :
    RecursiveSimulation.BasicBlockJump.Resources
      (initialLoweringState := initialLoweringState)
      (finalLoweringState := finalLoweringState)
      (bodyLoweringState := bodyLoweringState)
      (functionEntry := functionEntry)
      (function := function)
      (continuation := continuation)
      (bodyContinuation := bodyContinuation)
      (targetLocals := initialLocals)
      (bodyLocals := bodyLocals)
      (targetTemps := initialTemps)
      (bodyTemps := bodyTemps)
      (targetMemory := initialMemory)
      (bodyMemory := bodyMemory)
      (sourceJoins := sourceJoins)
      (sourceState := sourceState)
      (boundState := boundState)
      (fvarId := fvarId)
      (arguments := arguments)
      (join := declaration)
      (sourceArguments := sourceArguments)
      (surfaceArguments := surfaceArguments)
      (assignments := assignments)
      (sourceResult := sourceResult)
      (bodyStatements := bodyStatements)
      (clightTail := clightTail)
      (bodyTail := bodyTail)
      body.simulation

/--
The local target-context and jump-edge obligation for one source jump entered
under `continuation`. The selected join body runs under a continuation with
the same call continuation, and both relate results by
`resultRelation continuation.callContinuation`.
-/
structure JumpEdgeLaw
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ClightSemantics.Continuation model →
        ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (entryRelation : RecursiveEntryRelation rt model)
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : Lean.FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {sourceResult : ExecResult rt} : Prop where
  edge :
    ∀ {initialLoweringState : ToClight.State}
        {continuation : ClightSemantics.Continuation model}
        {initialLocals : ClightSemantics.LocalEnvironment model}
        {initialTemps : ClightSemantics.TempEnvironment model}
        {initialMemory : model.Memory}
        {clightTail : List Clight.Statement},
      entryRelation initialLoweringState continuation initialLocals
          initialTemps initialMemory sourceJoins sourceState
          (.jmp fvarId arguments) sourceResult clightTail →
        ∃ (bodyLoweringState : ToClight.State)
            (bodyContinuation : ClightSemantics.Continuation model)
            (bodyLocals : ClightSemantics.LocalEnvironment model)
            (bodyTemps : ClightSemantics.TempEnvironment model)
            (bodyMemory : model.Memory)
            (bodyTail : List Clight.Statement),
          entryRelation bodyLoweringState bodyContinuation bodyLocals
              bodyTemps bodyMemory sourceJoins boundState declaration.value
              sourceResult bodyTail ∧
            bodyContinuation.callContinuation =
              continuation.callContinuation ∧
            ∀ (body :
                RecursiveSimulation.RecursiveBasicBlockSimulation
                  (PinnedResultRelation
                    (resultRelation continuation.callContinuation)
                    sourceResult)
                  directContext clightContext bodyLoweringState functionEntry
                  function bodyContinuation bodyLocals bodyTemps bodyMemory
                  sourceJoins boundState declaration.value sourceResult
                  bodyTail),
              Nonempty
                (JumpEdgeResources
                  (resultRelation continuation.callContinuation)
                  directContext clightContext functionEntry function
                  (initialLoweringState := initialLoweringState)
                  (continuation := continuation)
                  (initialLocals := initialLocals)
                  (initialTemps := initialTemps)
                  (initialMemory := initialMemory)
                  (sourceState := sourceState)
                  (fvarId := fvarId)
                  (arguments := arguments)
                  (sourceArguments := sourceArguments)
                  (clightTail := clightTail)
                  body)

end CertiLean.EmitC.Simulation

/-!
## Successor laws for execution induction

This module discharges the common induction step for every
instruction with one recursive successor and one emitted target prefix.

`SuccessorEdgeLaw` does not assume a simulation of the parent instruction. It
selects a target entry for the child and, after receiving the induction
hypothesis at that entry, supplies only the checked
`BasicBlockSuccessor.Resources` edge. The theorem
`RecursiveSimulationExistence.successor` performs the composition.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/--
The exact local obligation for one continuation-bearing instruction. The
child runs under the parent's continuation, and both relate results by
`resultRelation continuation.callContinuation`.

`parentExecution` reconstructs the source parent from the exact child
execution retained by the recursive simulation. This avoids depending on
proof identity while preserving the source execution as an index of the
checked edge.
-/
structure SuccessorEdgeLaw
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ClightSemantics.Continuation model →
        ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (entryRelation : RecursiveEntryRelation rt model)
    {sourceJoins : JoinEnv}
    {parentState childState : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    (shape :
      RecursiveSimulation.BasicBlockSuccessor directContext code next)
    (parentExecution :
      Exec rt sourceJoins childState next sourceResult →
        Exec rt sourceJoins parentState code sourceResult) : Prop where
  edge :
    ∀ {initialLoweringState : ToClight.State}
        {continuation : ClightSemantics.Continuation model}
        {initialLocals : ClightSemantics.LocalEnvironment model}
        {initialTemps : ClightSemantics.TempEnvironment model}
        {initialMemory : model.Memory}
        {clightTail : List Clight.Statement},
      entryRelation initialLoweringState continuation initialLocals
          initialTemps initialMemory sourceJoins parentState code sourceResult
          clightTail →
        ∃ (middleLoweringState : ToClight.State)
            (childLocals : ClightSemantics.LocalEnvironment model)
            (childTemps : ClightSemantics.TempEnvironment model)
            (childMemory : model.Memory),
          entryRelation middleLoweringState continuation childLocals
              childTemps childMemory sourceJoins childState next sourceResult
              clightTail ∧
            ∀ (child :
                RecursiveSimulation.RecursiveBasicBlockSimulation
                  (PinnedResultRelation
                    (resultRelation continuation.callContinuation)
                    sourceResult)
                  directContext clightContext middleLoweringState
                  functionEntry function continuation childLocals childTemps
                  childMemory sourceJoins childState next sourceResult
                  clightTail),
              Nonempty
                (RecursiveSimulation.BasicBlockSuccessor.Resources
                  (initialLoweringState := initialLoweringState)
                  (initialLocals := initialLocals)
                  (initialTemps := initialTemps)
                  (initialMemory := initialMemory)
                  shape child.simulation
                  (parentExecution child.simulation.sourceExecution))

/--
Compose an exact local successor edge with the recursive child supplied by the
execution induction hypothesis.
-/
theorem RecursiveSimulationExistence.successor
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ClightSemantics.Continuation model →
        ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {entryRelation : RecursiveEntryRelation rt model}
    {sourceJoins : JoinEnv}
    {parentState childState : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {shape :
      RecursiveSimulation.BasicBlockSuccessor directContext code next}
    {parentExecution :
      Exec rt sourceJoins childState next sourceResult →
        Exec rt sourceJoins parentState code sourceResult}
    (edgeLaw :
      SuccessorEdgeLaw resultRelation directContext clightContext
        functionEntry function entryRelation shape parentExecution)
    (childExistence :
      RecursiveSimulationExistence resultRelation directContext
        clightContext functionEntry function entryRelation sourceJoins
        childState next sourceResult) :
    RecursiveSimulationExistence resultRelation directContext clightContext
      functionEntry function entryRelation sourceJoins parentState code
      sourceResult := by
  intro initialLoweringState continuation initialLocals initialTemps
    initialMemory clightTail parentEntry
  rcases edgeLaw.edge parentEntry with
    ⟨middleLoweringState, childLocals, childTemps, childMemory,
      childEntry, buildEdge⟩
  rcases childExistence childEntry with ⟨child⟩
  rcases buildEdge child with ⟨edge⟩
  exact
    ⟨{
      simulation := edge.toSimulation
      derivation := .successor child.derivation shape edge
    }⟩

end CertiLean.EmitC.Simulation
