/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Occurrence

/-!
# Generated-body providers

The body obligation of the simulation, `UniversalBodyCorrespondence`, and the
providers that discharge it construct by construct: the outer assembly of a complete
generated body, cases, control flow, join-point introduction and jumps.
-/

/-!
## Universal impure-LCNF to generated-Clight correspondence

This module states the central semantic obligation independently of complete
translation-unit assembly. A provider must handle every real source `Exec`
derivation at every target memory reached after boxed argument unpacking.

The result relation is pinned to the source result supplied to the provider.
Consequently, a completed generated-body simulation cannot silently switch to
a different source outcome.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

universe u

/-- Require the target result relation to describe one exact source result. -/
def PinnedResultRelation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (sourceResult : ExecResult rt) :
    ExecResult rt → ClightSemantics.State model → Prop :=
  fun actualResult targetState =>
    actualResult = sourceResult ∧
      resultRelation actualResult targetState

/-- A pinned result relation relates the source result itself to the target state. -/
theorem PinnedResultRelation.resultRelated
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {sourceResult actualResult : ExecResult rt}
    {targetState : ClightSemantics.State model}
    (related :
      PinnedResultRelation resultRelation sourceResult
        actualResult targetState) :
    resultRelation sourceResult targetState := by
  rw [← related.1]
  exact related.2

/--
The universal semantic obligation for one emitted declaration body.

The `entryResources` family is supplied by the declaration boundary. For a
boxed function it is the exact generated argument-unpacking
execution indexed by the post-unpacking memory.
-/
def UniversalBodyCorrespondence
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (code : Code .impure)
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (entryResources : model.Memory → Sort u) : Sort (max u 1) :=
  ∀ {sourceResult : ExecResult rt},
    Exec rt sourceJoins sourceState code sourceResult →
      ∀ outerMemory,
        entryResources outerMemory →
          DeclarationSimulation.RecursiveGeneratedCodeAtStart
            (PinnedResultRelation resultRelation sourceResult)
            directContext clightContext functionEntry lowered continuation
            entryLocals entryTemps outerMemory sourceJoins sourceState
            code emitted

end LeanCodegen.EmitC.Simulation

/-!
## Providers for universal generated-body correspondence

`UniversalBodyCorrespondence` is the public semantic interface, while the
recursive simulation infrastructure is naturally assembled as a concrete
certificate for one source execution and one post-unpacking target memory.

This module connects those two layers. `BodyCertificate` keeps the
recursive simulation indexed by the exact source result supplied to the
provider. `UniversalBodyProvider` then quantifies that construction over every
source execution and every target memory admitted by the declaration-entry
resources.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

universe u

/--
A recursively verified generated body for one exact source result and one
post-unpacking target memory.

The result index is fixed by the type. A provider cannot satisfy a request for
one source execution by returning a recursive simulation of another result.
-/
structure BodyCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (code : Code .impure)
    (sourceResult : ExecResult rt)
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) : Type where
  basicInitialLoweringState : ToClight.State
  bodyTail : List Clight.Statement
  recursive :
    RecursiveSimulation.RecursiveBasicBlockSimulation
      (PinnedResultRelation resultRelation sourceResult)
      directContext clightContext basicInitialLoweringState functionEntry
      lowered.function continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState code sourceResult bodyTail
  generated :
    GeneratedCodeBodySimulation recursive.simulation
  bodyInitialLoweringState_eq :
    generated.bodyInitialLoweringState =
      emitted.bodyInitialLoweringState

/-- Recover the unpinned result relation retained by a body certificate. -/
theorem BodyCertificate.resultRelated
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    (certificate :
      BodyCertificate resultRelation directContext clightContext
        functionEntry lowered continuation entryLocals entryTemps
        outerMemory sourceJoins sourceState code sourceResult emitted) :
    resultRelation sourceResult certificate.recursive.simulation.targetState :=
  PinnedResultRelation.resultRelated
    certificate.recursive.simulation.resultRelated

/--
Concrete construction interface for universal body correspondence.

The provider receives the real source derivation and the exact declaration
entry resources for each reachable post-unpacking memory. Its result remains
indexed by that derivation's source result.
-/
def UniversalBodyProvider
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (code : Code .impure)
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (entryResources : model.Memory → Sort u) : Sort (max u 1) :=
  ∀ {sourceResult : ExecResult rt},
    Exec rt sourceJoins sourceState code sourceResult →
      ∀ outerMemory,
        entryResources outerMemory →
          BodyCertificate resultRelation directContext clightContext
            functionEntry lowered continuation entryLocals entryTemps
            outerMemory sourceJoins sourceState code sourceResult emitted

end LeanCodegen.EmitC.Simulation

/-!
## Assembly of complete generated bodies

A `BasicBlockSimulation` verifies the basic-block fragment. This
module supplies the common outer assembly step: checked declaration lowering,
the verified basic block, and checked nested-join lowering are combined into
the exact `Direct.emitCode` body and then attached to an independently checked
emitted-function placement.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

namespace GeneratedCodeBodySimulation

/--
Assemble the complete actual `Direct.emitCode` body from its three checked
components.
-/
def ofComponents
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState bodyInitialLoweringState
      joinsFinalLoweringState : ToClight.State}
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
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail)
    (surfaceDeclarations surfaceJoins : List Surface.Statement)
    (clightDeclarations : List Clight.Statement)
    (declarationsEmission :
      Direct.declareVariables directContext code =
        .ok surfaceDeclarations)
    (declarationsLowering :
      (ToClight.lowerStatements clightContext surfaceDeclarations).run
          bodyInitialLoweringState =
        .ok (clightDeclarations, basicInitialLoweringState))
    (joinsEmission :
      Direct.emitJoinPoints directContext code =
        .ok surfaceJoins)
    (joinsLowering :
      (ToClight.lowerStatements clightContext surfaceJoins).run
          simulation.finalLoweringState =
        .ok (bodyTail, joinsFinalLoweringState)) :
    GeneratedCodeBodySimulation simulation where
  body :=
    .codeBlock
      (surfaceDeclarations ++ simulation.surfaceStatements ++
        surfaceJoins)
  labelBodyStatements :=
    [Clight.Statement.sourceSeq
      (simulation.clightStatements ++ bodyTail)]
  bodyInitialLoweringState :=
    bodyInitialLoweringState
  bodyFinalLoweringState :=
    { joinsFinalLoweringState with
      locals := bodyInitialLoweringState.locals }
  surfaceDeclarations :=
    surfaceDeclarations
  surfaceJoins :=
    surfaceJoins
  clightDeclarations :=
    clightDeclarations
  joinsFinalLoweringState :=
    joinsFinalLoweringState
  bodyEmission := by
    simp only [Direct.emitCode, declarationsEmission,
      simulation.emission, joinsEmission, Bind.bind, Pure.pure,
      Except.bind, Except.pure]
  bodyLowering := by
    exact lower_emitCode_body_components
      (by
        simp only [Direct.emitCode, declarationsEmission,
          simulation.emission, joinsEmission, Bind.bind, Pure.pure,
          Except.bind, Except.pure])
      declarationsEmission simulation.emission joinsEmission
      declarationsLowering simulation.lowering joinsLowering
  declarationsEmission :=
    declarationsEmission
  declarationsLowering :=
    declarationsLowering
  joinsEmission :=
    joinsEmission
  joinsLowering :=
    joinsLowering

end GeneratedCodeBodySimulation

/--
The root-level declaration and nested-join resources around one recursive
basic-block simulation.
-/
structure BodyAssembly
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (code : Code .impure)
    (sourceResult : ExecResult rt)
    (basicInitialLoweringState : ToClight.State)
    (bodyTail : List Clight.Statement)
    (recursive :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext clightContext basicInitialLoweringState functionEntry
        lowered.function continuation entryLocals entryTemps outerMemory
        sourceJoins sourceState code sourceResult bodyTail)
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) : Type where
  bodyInitialLoweringState : ToClight.State
  joinsFinalLoweringState : ToClight.State
  surfaceDeclarations : List Surface.Statement
  surfaceJoins : List Surface.Statement
  clightDeclarations : List Clight.Statement
  declarationsEmission :
    Direct.declareVariables directContext code =
      .ok surfaceDeclarations
  declarationsLowering :
    (ToClight.lowerStatements clightContext surfaceDeclarations).run
        bodyInitialLoweringState =
      .ok (clightDeclarations, basicInitialLoweringState)
  joinsEmission :
    Direct.emitJoinPoints directContext code =
      .ok surfaceJoins
  joinsLowering :
    (ToClight.lowerStatements clightContext surfaceJoins).run
        recursive.simulation.finalLoweringState =
      .ok (bodyTail, joinsFinalLoweringState)
  bodyInitialLoweringState_eq :
    bodyInitialLoweringState =
      emitted.bodyInitialLoweringState

/-- Construct the checked generated body retained by an exact assembly. -/
def BodyAssembly.generated
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {basicInitialLoweringState : ToClight.State}
    {bodyTail : List Clight.Statement}
    {recursive :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext clightContext basicInitialLoweringState functionEntry
        lowered.function continuation entryLocals entryTemps outerMemory
        sourceJoins sourceState code sourceResult bodyTail}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    (assembly :
      BodyAssembly resultRelation directContext clightContext
        functionEntry lowered continuation entryLocals entryTemps
        outerMemory sourceJoins sourceState code sourceResult
        basicInitialLoweringState bodyTail recursive emitted) :
    GeneratedCodeBodySimulation recursive.simulation :=
  GeneratedCodeBodySimulation.ofComponents recursive.simulation
    assembly.surfaceDeclarations assembly.surfaceJoins
    assembly.clightDeclarations assembly.declarationsEmission
    assembly.declarationsLowering assembly.joinsEmission
    assembly.joinsLowering

/-- Attach an exact root assembly to the public exact-result certificate. -/
def BodyAssembly.toBodyCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {basicInitialLoweringState : ToClight.State}
    {bodyTail : List Clight.Statement}
    {recursive :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext clightContext basicInitialLoweringState functionEntry
        lowered.function continuation entryLocals entryTemps outerMemory
        sourceJoins sourceState code sourceResult bodyTail}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    (assembly :
      BodyAssembly resultRelation directContext clightContext
        functionEntry lowered continuation entryLocals entryTemps
        outerMemory sourceJoins sourceState code sourceResult
        basicInitialLoweringState bodyTail recursive emitted) :
    BodyCertificate resultRelation directContext clightContext
      functionEntry lowered continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState code sourceResult emitted where
  basicInitialLoweringState :=
    basicInitialLoweringState
  bodyTail :=
    bodyTail
  recursive :=
    recursive
  generated :=
    assembly.generated
  bodyInitialLoweringState_eq :=
    assembly.bodyInitialLoweringState_eq

end LeanCodegen.EmitC.Simulation

/-!
## Control-flow generated-body providers

Control-flow statements are emitted as one Clight statement, but the complete
generated body may append nested join-point labels after that statement. This
module supplies the semantic transport from execution under the continuation
for that suffix to execution of the exact statement-plus-suffix source
sequence.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

namespace BasicBlockSimulation

/--
Append an exact Clight suffix to a basic block whose lowering is one non-skip
statement and whose execution already runs under the suffix continuation.

The compiler equalities and source execution are unchanged. Only the target
execution is re-associated from the statement's continuation to the complete
right-associated source sequence.
-/
def withSingletonTail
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
    {statement : Clight.Statement}
    {clightTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function
        (ClightSemantics.Continuation.afterSourceSeq
          clightTail continuation)
        targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult)
    (statements_eq :
      simulation.clightStatements = [statement])
    (statement_ne_skip : statement ≠ .skip) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState code sourceResult clightTail where
  surfaceStatements := simulation.surfaceStatements
  clightStatements := simulation.clightStatements
  finalLoweringState := simulation.finalLoweringState
  traces :=
    ClightSemantics.sourceSeqHeadTraces model clightTail
      simulation.traces
  targetState := simulation.targetState
  emission := simulation.emission
  lowering := simulation.lowering
  sourceExecution := simulation.sourceExecution
  targetExecution := by
    have statementExecution :
        ClightSemantics.Steps model functionEntry
          (.executing function statement
            (ClightSemantics.Continuation.afterSourceSeq
              clightTail continuation)
            targetLocals targetTemps targetMemory)
          simulation.traces simulation.targetState := by
      simpa only [statements_eq, List.append_nil,
        Clight.Statement.sourceSeq_singleton] using
          simulation.targetExecution
    simpa only [statements_eq, List.singleton_append] using
      ClightSemantics.Steps.sourceSeq_head
        function statement clightTail continuation
        targetLocals targetTemps targetMemory simulation.traces
        simulation.targetState statement_ne_skip statementExecution
  resultRelated := simulation.resultRelated

end BasicBlockSimulation

end LeanCodegen.EmitC.Simulation

/-!
## Cases leaves with an outer suffix

Cases nodes lower either to an optimized Clight `if` or to a
general Clight `switch`. Both routes produce one non-skip parent statement.
`RecursiveBasicBlockSimulation.casesWithSingletonTail` appends the exact outer
Clight suffix to that statement and packages it with the recursively verified
selected body.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

universe u

namespace RecursiveBasicBlockSimulation

/--
Package a recursively verified selected cases body after appending the exact
outer Clight suffix to the generated cases statement.
-/
def casesWithSingletonTail
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState bodyInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory bodyMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {caseInfo : Cases .impure}
    {selectedBody : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail bodyTail : List Clight.Statement}
    {statement : Clight.Statement}
    (body :
      RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext clightContext bodyInitialLoweringState
        functionEntry function bodyContinuation
        bodyLocals bodyTemps bodyMemory
        sourceJoins sourceState selectedBody sourceResult bodyTail)
    (parent :
      BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function
        (ClightSemantics.Continuation.afterSourceSeq
          clightTail continuation)
        initialLocals initialTemps initialMemory
        sourceJoins sourceState (.cases caseInfo) sourceResult)
    (statements_eq : parent.clightStatements = [statement])
    (statement_ne_skip : statement ≠ .skip) :
    RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
      directContext clightContext initialLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState (.cases caseInfo) sourceResult
      clightTail where
  simulation :=
    LeanCodegen.EmitC.Simulation.BasicBlockSimulation.withSingletonTail
      parent statements_eq statement_ne_skip
  derivation :=
    .cases body.derivation
      (LeanCodegen.EmitC.Simulation.BasicBlockSimulation.withSingletonTail
        parent statements_eq statement_ne_skip)

end RecursiveBasicBlockSimulation

end LeanCodegen.EmitC.Simulation

/-!
## Generated-body providers for join-point introduction

A join-point declaration extends the source join environment and leaves the
current basic block unchanged. It does change the complete emitted body:
parameter locals are added to the declaration prefix and the join body is
emitted as a labeled suffix. Those two root-level changes are retained by the
shared `BodyAssembly` record.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

universe u

namespace RecursiveBasicBlockSimulation

/-- Lift a recursive continuation through one source join declaration. -/
def joinPoint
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
    {bodyTail : List Clight.Statement}
    (child :
      RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext clightContext initialLoweringState functionEntry
        function continuation targetLocals targetTemps targetMemory
        (sourceJoins.insert declaration) sourceState next sourceResult
        bodyTail) :
    RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
      directContext clightContext initialLoweringState functionEntry
      function continuation targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jp declaration next) sourceResult
      bodyTail where
  simulation :=
    BasicBlockSimulation.joinPoint child.simulation
  derivation :=
    .joinPoint child.derivation

end RecursiveBasicBlockSimulation

/--
The recursive continuation and complete root assembly for one join-point
declaration.
-/
structure JoinPointBodyResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (declaration : FunDecl .impure)
    (next : Code .impure)
    (sourceResult : ExecResult rt)
    (emitted :
      EmittedFunctionStartPlacement directContext (.jp declaration next)
        clightContext lowered continuation) : Type where
  basicInitialLoweringState : ToClight.State
  bodyTail : List Clight.Statement
  child :
    RecursiveSimulation.RecursiveBasicBlockSimulation
      (PinnedResultRelation resultRelation sourceResult)
      directContext clightContext basicInitialLoweringState functionEntry
      lowered.function continuation entryLocals entryTemps outerMemory
      (sourceJoins.insert declaration) sourceState next sourceResult
      bodyTail
  assembly :
    BodyAssembly resultRelation directContext clightContext
      functionEntry lowered continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.jp declaration next) sourceResult
      basicInitialLoweringState bodyTail
      (RecursiveBasicBlockSimulation.joinPoint child) emitted

end LeanCodegen.EmitC.Simulation

/-!
## Generated-body providers for join-point jumps

A jump emits parallel-parameter assignments followed by a resolved
Clight `goto`. This module packages the exact jump resources, recursive
selected join body, root declaration and join lowering, and universal
execution-indexed provider.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

universe u

namespace RecursiveBasicBlockSimulation

/-- Compose exact jump resources with the recursive selected join body. -/
def jump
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
    {fvarId : Lean.FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {surfaceArguments : List Surface.Expr}
    {assignments : List Surface.Statement}
    {sourceResult : ExecResult rt}
    {bodyStatements : List Clight.Statement}
    {clightTail bodyTail : List Clight.Statement}
    (body :
      RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext clightContext bodyLoweringState functionEntry
        function bodyContinuation bodyLocals bodyTemps bodyMemory
        sourceJoins boundState join.value sourceResult bodyTail)
    (resources :
      RecursiveSimulation.BasicBlockJump.Resources
        (initialLoweringState := initialLoweringState)
        (finalLoweringState := finalLoweringState)
        (bodyLoweringState := bodyLoweringState)
        (functionEntry := functionEntry)
        (function := function)
        (continuation := continuation)
        (bodyContinuation := bodyContinuation)
        (targetLocals := targetLocals)
        (bodyLocals := bodyLocals)
        (targetTemps := targetTemps)
        (bodyTemps := bodyTemps)
        (targetMemory := targetMemory)
        (bodyMemory := bodyMemory)
        (sourceJoins := sourceJoins)
        (sourceState := sourceState)
        (boundState := boundState)
        (fvarId := fvarId)
        (arguments := arguments)
        (join := join)
        (sourceArguments := sourceArguments)
        (surfaceArguments := surfaceArguments)
        (assignments := assignments)
        (sourceResult := sourceResult)
        (bodyStatements := bodyStatements)
        (clightTail := clightTail)
        (bodyTail := bodyTail)
        body.simulation) :
    RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
      directContext clightContext initialLoweringState functionEntry
      function continuation targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      clightTail where
  simulation := resources.toSimulation
  derivation := .jump body.derivation resources

end RecursiveBasicBlockSimulation

/--
The recursive selected join body and jump resources for one
source execution.
-/
structure JumpRecursiveResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (basicInitialLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (fvarId : Lean.FVarId)
    (arguments : Array (Arg .impure))
    (sourceResult : ExecResult rt) : Type where
  finalLoweringState : ToClight.State
  bodyLoweringState : ToClight.State
  bodyContinuation : ClightSemantics.Continuation model
  bodyLocals : ClightSemantics.LocalEnvironment model
  bodyTemps : ClightSemantics.TempEnvironment model
  bodyMemory : model.Memory
  boundState : rt.State
  join : FunDecl .impure
  sourceArguments : List rt.Value
  surfaceArguments : List Surface.Expr
  assignments : List Surface.Statement
  bodyStatements : List Clight.Statement
  clightTail : List Clight.Statement
  bodyTail : List Clight.Statement
  body :
    RecursiveSimulation.RecursiveBasicBlockSimulation
      (PinnedResultRelation resultRelation sourceResult)
      directContext clightContext bodyLoweringState functionEntry
      lowered.function bodyContinuation bodyLocals bodyTemps bodyMemory
      sourceJoins boundState join.value sourceResult bodyTail
  jumpResources :
    RecursiveSimulation.BasicBlockJump.Resources
      (initialLoweringState := basicInitialLoweringState)
      (finalLoweringState := finalLoweringState)
      (bodyLoweringState := bodyLoweringState)
      (functionEntry := functionEntry)
      (function := lowered.function)
      (continuation := continuation)
      (bodyContinuation := bodyContinuation)
      (targetLocals := entryLocals)
      (bodyLocals := bodyLocals)
      (targetTemps := entryTemps)
      (bodyTemps := bodyTemps)
      (targetMemory := outerMemory)
      (bodyMemory := bodyMemory)
      (sourceJoins := sourceJoins)
      (sourceState := sourceState)
      (boundState := boundState)
      (fvarId := fvarId)
      (arguments := arguments)
      (join := join)
      (sourceArguments := sourceArguments)
      (surfaceArguments := surfaceArguments)
      (assignments := assignments)
      (sourceResult := sourceResult)
      (bodyStatements := bodyStatements)
      (clightTail := clightTail)
      (bodyTail := bodyTail)
      body.simulation

/-- Compose one complete recursive jump simulation. -/
def JumpRecursiveResources.toRecursive
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {fvarId : Lean.FVarId}
    {arguments : Array (Arg .impure)}
    {sourceResult : ExecResult rt}
    (resources :
      JumpRecursiveResources resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState fvarId
        arguments sourceResult) :
    RecursiveSimulation.RecursiveBasicBlockSimulation
      (PinnedResultRelation resultRelation sourceResult)
      directContext clightContext basicInitialLoweringState functionEntry
      lowered.function continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      resources.clightTail :=
  RecursiveBasicBlockSimulation.jump
    resources.body resources.jumpResources

/--
Generated-body resources for one jump, including root declaration and
join lowering and emitted-function placement.
-/
structure JumpBodyResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (outerMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (fvarId : Lean.FVarId)
    (arguments : Array (Arg .impure))
    (sourceResult : ExecResult rt)
    (emitted :
      EmittedFunctionStartPlacement directContext (.jmp fvarId arguments)
        clightContext lowered continuation) : Type where
  basicInitialLoweringState : ToClight.State
  recursiveResources :
    JumpRecursiveResources resultRelation directContext clightContext
      basicInitialLoweringState functionEntry lowered continuation
      entryLocals entryTemps outerMemory sourceJoins sourceState fvarId
      arguments sourceResult
  assembly :
    BodyAssembly resultRelation directContext clightContext
      functionEntry lowered continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      basicInitialLoweringState recursiveResources.clightTail
      recursiveResources.toRecursive emitted

end LeanCodegen.EmitC.Simulation
