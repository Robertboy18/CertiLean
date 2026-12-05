/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.Placement
import LeanCodegen.Simulation.Block.Store

/-!
# Generated-function prefix execution

The path from Clight function entry to the simulated LCNF basic block.
`GeneratedFunctionPrefixExecution` certifies execution of the emitted outer statements,
the statements before a selected join, and the administrative steps for the generated
entry and join labels. It is built from an executed boxed-argument prefix
(`ofBoxedOuter`, `ofBoxedArgumentDeclarations`, `ofEmittedBoxedFunction`) and composed
with the verified basic block and its join suffix into executions of the complete body
and of the internal function call, starting from the `function_entry` relation.

The rest of the module reads facts about the checked Clight function off a join
placement. For `LoweredFunctionJoinPlacement` and `GeneratedFunctionJoinPlacement`, the
function's parameters, automatic variables and string table are exactly those
accumulated by lowering; declarations, boxed destinations and named parameters occur in
the function; on the boxed path its only parameter is `_args`; and named parameters
resolve to their exact checked bindings at the basic-block entry state.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
Execution of the exact generated function prefix leading from Clight function
entry to one recursively verified join body.

The two prefix certificates cover the emitted outer statements and the
statements preceding the selected join. The remaining transitions are the
administrative Clight steps for Lean's generated entry and join labels.
-/
structure GeneratedFunctionPrefixExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (entryMemory : model.Memory) : Type where
  outerLocals : ClightSemantics.LocalEnvironment model
  outerTemps : ClightSemantics.TempEnvironment model
  outerMemory : model.Memory
  outer :
    StatementPrefixExecution model clightContext
      placement.parameterState placement.codeInitialState
      functionEntry lowered.function continuation
      entryLocals entryTemps entryMemory
      outerLocals outerTemps outerMemory
      placement.surfaceOuterBefore
      [.label placement.entryLabel
        (Clight.Statement.sourceSeq
          (placement.clightCodeBefore ++
            .label label
                (Clight.Statement.sourceSeq
                  generated.labelBodyStatements) ::
              placement.clightCodeAfter))]
  code :
    StatementPrefixExecution model clightContext
      placement.codeInitialState generated.bodyInitialLoweringState
      functionEntry lowered.function continuation
      outerLocals outerTemps outerMemory
      targetLocals targetTemps targetMemory
      placement.surfaceCodeBefore
      (.label label
          (Clight.Statement.sourceSeq
            generated.labelBodyStatements) ::
        placement.clightCodeAfter)
  bodyContinuation_eq :
    bodyContinuation =
      ClightSemantics.Continuation.afterSourceSeq
        placement.clightCodeAfter continuation

/--
Construct the complete generated-function prefix from an executed
boxed-argument prefix and the executed statements before the selected join.
Boxed argument stores leave the function-entry local and temporary
environments unchanged.
-/
def GeneratedFunctionPrefixExecution.ofBoxedOuter
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory outerMemory : model.Memory}
    {entries : List (Param .impure × Nat)}
    (boxed :
      BoxedArgumentListExecution directContext model clightContext
        placement.parameterState placement.codeInitialState
        functionEntry lowered.function continuation
        entryLocals entryTemps entryMemory outerMemory
        entries placement.surfaceOuterBefore
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))])
    (code :
      StatementPrefixExecution model clightContext
        placement.codeInitialState generated.bodyInitialLoweringState
        functionEntry lowered.function continuation
        entryLocals entryTemps outerMemory
        targetLocals targetTemps targetMemory
        placement.surfaceCodeBefore
        (.label label
            (Clight.Statement.sourceSeq
              generated.labelBodyStatements) ::
          placement.clightCodeAfter))
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          placement.clightCodeAfter continuation) :
    GeneratedFunctionPrefixExecution placement continuation
      entryLocals entryTemps entryMemory where
  outerLocals := entryLocals
  outerTemps := entryTemps
  outerMemory := outerMemory
  outer := boxed.statementPrefix
  code := code
  bodyContinuation_eq := bodyContinuation_eq

/--
Emitter-side form of `ofBoxedOuter`: the outer statement list is the
successful output of the real boxed-argument declaration emitter.
-/
def GeneratedFunctionPrefixExecution.ofBoxedArgumentDeclarations
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory outerMemory : model.Memory}
    {declaration : Decl .impure}
    (hemission :
      Direct.boxedArgumentDeclarations directContext declaration =
        .ok placement.surfaceOuterBefore)
    (outer :
      StatementPrefixExecution model clightContext
        placement.parameterState placement.codeInitialState
        functionEntry lowered.function continuation
        entryLocals entryTemps entryMemory
        entryLocals entryTemps outerMemory
        placement.surfaceOuterBefore
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))])
    (code :
      StatementPrefixExecution model clightContext
        placement.codeInitialState generated.bodyInitialLoweringState
        functionEntry lowered.function continuation
        entryLocals entryTemps outerMemory
        targetLocals targetTemps targetMemory
        placement.surfaceCodeBefore
        (.label label
            (Clight.Statement.sourceSeq
              generated.labelBodyStatements) ::
          placement.clightCodeAfter))
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          placement.clightCodeAfter continuation) :
    GeneratedFunctionPrefixExecution placement continuation
      entryLocals entryTemps entryMemory :=
  GeneratedFunctionPrefixExecution.ofBoxedOuter
    (BoxedArgumentListExecution.ofBoxedArgumentDeclarations
      hemission outer)
    code bodyContinuation_eq

/--
Construct the complete prefix certificate directly from a successful real
boxed `emitFunctionDefinition` call. The emitted-function theorem supplies
the exact outer declaration list consumed by the execution certificate.
-/
def GeneratedFunctionPrefixExecution.ofEmittedBoxedFunction
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory outerMemory : model.Memory}
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Code .impure}
    (hcontext :
      directContext = {
        baseContext with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code sourceCode)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (outer :
      StatementPrefixExecution model clightContext
        placement.parameterState placement.codeInitialState
        functionEntry lowered.function continuation
        entryLocals entryTemps entryMemory
        entryLocals entryTemps outerMemory
        placement.surfaceOuterBefore
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))])
    (codePrefix :
      StatementPrefixExecution model clightContext
        placement.codeInitialState generated.bodyInitialLoweringState
        functionEntry lowered.function continuation
        entryLocals entryTemps outerMemory
        targetLocals targetTemps targetMemory
        placement.surfaceCodeBefore
        (.label label
            (Clight.Statement.sourceSeq
              generated.labelBodyStatements) ::
          placement.clightCodeAfter))
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          placement.clightCodeAfter continuation) :
    GeneratedFunctionPrefixExecution placement continuation
      entryLocals entryTemps entryMemory :=
  GeneratedFunctionPrefixExecution.ofBoxedArgumentDeclarations
    (placement.boxedOuterEmission
      hcontext hinfo hactive hvalue hboxed hemission).1
    outer codePrefix bodyContinuation_eq

/--
The complete generated prefix starts at the actual checked Clight function
body and lands at the exact state used by the recursive IR basic-block
simulation.
-/
theorem GeneratedFunctionPrefixExecution.targetExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory : model.Memory}
    (execution :
      GeneratedFunctionPrefixExecution placement continuation
        entryLocals entryTemps entryMemory) :
    ∃ traces,
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function lowered.function.body
          continuation entryLocals entryTemps entryMemory)
        traces
        (.executing lowered.function
          (Clight.Statement.sourceSeq generated.labelBodyStatements)
          bodyContinuation targetLocals targetTemps targetMemory) := by
  have outerStatements :
      execution.outer.clightStatements =
        placement.clightOuterBefore := by
    have outerLowering := execution.outer.lowering
    rw [placement.outerBeforeLowering] at outerLowering
    exact
      (congrArg Prod.fst
        (Except.ok.inj outerLowering)).symm
  have codeStatements :
      execution.code.clightStatements =
        placement.clightCodeBefore := by
    have codeLowering := execution.code.lowering
    rw [placement.codeBeforeLowering] at codeLowering
    exact
      (congrArg Prod.fst
        (Except.ok.inj codeLowering)).symm
  have functionBody :
      lowered.function.body =
        Clight.Statement.sourceSeq
          (placement.clightOuterBefore ++
            [.label placement.entryLabel
              (Clight.Statement.sourceSeq
                (placement.clightCodeBefore ++
                  .label label
                      (Clight.Statement.sourceSeq
                        generated.labelBodyStatements) ::
                    placement.clightCodeAfter))]) := by
    have placementBody :=
      lowerFunction_generatedJoin_body
        placement.surfacePlacement placement.definitionBody
        placement.parametersLowering placement.entryIdentifier
        placement.targetIdentifier placement.outerBeforeLowering
        placement.codeBeforeLowering generated.bodyLowering
        placement.codeAfterLowering placement.functionLowering
    simpa only [Clight.Statement.sourceSeq_singleton] using
      placementBody
  have outerExecution :
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function lowered.function.body
          continuation entryLocals entryTemps entryMemory)
        execution.outer.traces
        (.executing lowered.function
          (.label placement.entryLabel
            (Clight.Statement.sourceSeq
              (placement.clightCodeBefore ++
                .label label
                    (Clight.Statement.sourceSeq
                      generated.labelBodyStatements) ::
                  placement.clightCodeAfter)))
          continuation execution.outerLocals execution.outerTemps
          execution.outerMemory) := by
    simpa only [functionBody, outerStatements,
      Clight.Statement.sourceSeq_singleton] using
      execution.outer.execution
  have entryLabelExecution :
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function
          (.label placement.entryLabel
            (Clight.Statement.sourceSeq
              (placement.clightCodeBefore ++
                .label label
                    (Clight.Statement.sourceSeq
                      generated.labelBodyStatements) ::
                  placement.clightCodeAfter)))
          continuation execution.outerLocals execution.outerTemps
          execution.outerMemory)
        [model.emptyTrace]
        (.executing lowered.function
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))
          continuation execution.outerLocals execution.outerTemps
          execution.outerMemory) :=
    ClightSemantics.Steps.single .label
  have codeExecution :
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))
          continuation execution.outerLocals execution.outerTemps
          execution.outerMemory)
        execution.code.traces
        (.executing lowered.function
          (Clight.Statement.sourceSeq
            (.label label
                (Clight.Statement.sourceSeq
                  generated.labelBodyStatements) ::
              placement.clightCodeAfter))
          continuation targetLocals targetTemps targetMemory) := by
    simpa only [codeStatements] using execution.code.execution
  have joinLabelExecution :=
    ClightSemantics.Steps.sourceSeq_label_head
      (functionEntry := functionEntry)
      lowered.function label
      (Clight.Statement.sourceSeq generated.labelBodyStatements)
      placement.clightCodeAfter continuation
      targetLocals targetTemps targetMemory
  rw [← execution.bodyContinuation_eq] at joinLabelExecution
  refine
    ⟨execution.outer.traces ++
        [model.emptyTrace] ++
        execution.code.traces ++
        ClightSemantics.sourceSeqHeadTraces model
          placement.clightCodeAfter [model.emptyTrace],
      ?_⟩
  simpa only [List.append_assoc] using
    outerExecution.trans
      (entryLabelExecution.trans
        (codeExecution.trans joinLabelExecution))

/--
Compose the generated function prefix with the recursively verified
basic block and its nested join suffix.
-/
theorem GeneratedFunctionPrefixExecution.bodyExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory : model.Memory}
    (execution :
      GeneratedFunctionPrefixExecution placement continuation
        entryLocals entryTemps entryMemory) :
    ∃ traces,
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function lowered.function.body
          continuation entryLocals entryTemps entryMemory)
        traces simulation.targetState := by
  obtain ⟨prefixTraces, prefixExecution⟩ :=
    execution.targetExecution
  have bodyExecution :
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function
          (Clight.Statement.sourceSeq generated.labelBodyStatements)
          bodyContinuation targetLocals targetTemps targetMemory)
        simulation.traces simulation.targetState := by
    rw [generated.bodyShape]
    exact simulation.targetExecution
  exact
    ⟨prefixTraces ++ simulation.traces,
      prefixExecution.trans bodyExecution⟩

/--
Start from the actual Clight internal-call state, apply the configured
`function_entry` relation, execute the exact generated prefix, and finish with
the verified IR basic block.
-/
theorem GeneratedFunctionPrefixExecution.internalFunctionExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    (execution :
      GeneratedFunctionPrefixExecution placement continuation
        entryLocals entryTemps entryMemory)
    (entry :
      functionEntry lowered.function arguments initialMemory
        entryLocals entryTemps entryMemory) :
    ∃ traces,
      ClightSemantics.Steps model functionEntry
        (.calling (.internal lowered.function) arguments
          continuation initialMemory)
        traces simulation.targetState := by
  obtain ⟨bodyTraces, bodyExecution⟩ :=
    execution.bodyExecution
  exact ⟨_, by clight_steps [entry, bodyExecution]⟩

/--
The parameter list stored in the checked Clight function is exactly the output
of the parameter-lowering traversal recorded by the placement.
-/
theorem LoweredFunctionJoinPlacement.functionParameters
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {target : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label) :
    lowered.function.parameters = placement.parameters := by
  apply lowerFunction_parameters placement.parametersLowering
  · rw [placement.definitionBody]
    exact
      lowerStatements_generatedFunctionJoin
        placement.surfacePlacement placement.entryIdentifier
        placement.targetIdentifier placement.outerBeforeLowering
        placement.codeBeforeLowering placement.bodyLowering
        placement.codeAfterLowering
  · exact placement.functionLowering

/--
The complete statically placed definition body lowers, from the post-parameter
state, to the outer prefix followed by the labelled generated join, ending at
the code-final state with the code-initial locals.
-/
theorem LoweredFunctionJoinPlacement.definitionBodyLowering
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {target : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label) :
    (ToClight.lowerStatements clightContext
      placement.definition.body).run placement.parameterState =
        .ok
          (placement.clightOuterBefore ++
            [Clight.Statement.label placement.entryLabel
              (Clight.Statement.sourceSeq
                [Clight.Statement.sourceSeq
                  (placement.clightCodeBefore ++
                    Clight.Statement.label label
                        (Clight.Statement.sourceSeq
                          placement.labelBodyStatements) ::
                      placement.clightCodeAfter)])],
            { placement.codeFinalState with
              locals := placement.codeInitialState.locals }) := by
  rw [placement.definitionBody]
  exact
    lowerStatements_generatedFunctionJoin
      placement.surfacePlacement placement.entryIdentifier
      placement.targetIdentifier placement.outerBeforeLowering
      placement.codeBeforeLowering placement.bodyLowering
      placement.codeAfterLowering

/--
The checked Clight function publishes exactly the automatic variables
accumulated after the complete statically placed generated body has lowered.
-/
theorem LoweredFunctionJoinPlacement.functionVariables
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {target : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label) :
    lowered.function.variables =
      placement.codeFinalState.variables.reverse := by
  simpa using
    lowerFunction_variables placement.parametersLowering
      placement.definitionBodyLowering placement.functionLowering

/--
The checked lowered function publishes exactly the string registry accumulated
after the complete statically placed generated body has lowered.
-/
theorem LoweredFunctionJoinPlacement.functionStringTable
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {target : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label) :
    lowered.stringTable = placement.codeFinalState.stringTable := by
  simpa using
    lowerFunction_stringTable placement.parametersLowering
      placement.definitionBodyLowering placement.functionLowering

/--
An uninitialized automatic declaration in the exact generated code prefix
occurs as its checked identifier/type pair in the complete Clight function.
-/
theorem LoweredFunctionJoinPlacement.codeDeclarationMemberInFunction
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {target : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label)
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member :
      .declare .automatic surfaceType name none ∈
        placement.surfaceCodeBefore)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext surfaceType = .ok clightType) :
    (identifier, clightType) ∈ lowered.function.variables := by
  have codeMember :
      (identifier, clightType) ∈
        placement.bodyInitialLoweringState.variables :=
    ToClight.lowerStatements_uninitialized_declaration_member_variable
      placement.codeBeforeLowering member hidentifier htype
  have bodyMember :
      (identifier, clightType) ∈
        placement.bodyFinalLoweringState.variables :=
    ToClight.lowerStatements_preservesVariable clightContext
      [placement.body] placement.bodyInitialLoweringState
      placement.labelBodyStatements placement.bodyFinalLoweringState
      (identifier, clightType) placement.bodyLowering codeMember
  have codeAfterMember :
      (identifier, clightType) ∈
        placement.codeFinalState.variables :=
    ToClight.lowerStatements_preservesVariable clightContext
      placement.surfaceCodeAfter placement.bodyFinalLoweringState
      placement.clightCodeAfter placement.codeFinalState
      (identifier, clightType) placement.codeAfterLowering bodyMember
  rw [placement.functionVariables]
  simpa using codeAfterMember

section JoinPlacementMembers

variable
  {rt : RuntimeModel}
  {model : ClightSemantics.Model}
  {resultRelation :
    ExecResult rt → ClightSemantics.State model → Prop}
  {directContext : Direct.Context}
  {clightContext : ToClight.Context}
  {basicInitialLoweringState : ToClight.State}
  {functionEntry : ClightSemantics.FunctionEntry model}
  {lowered : ToClight.LoweredFunction}
  {bodyContinuation :
    ClightSemantics.Continuation model}
  {targetLocals : ClightSemantics.LocalEnvironment model}
  {targetTemps : ClightSemantics.TempEnvironment model}
  {targetMemory : model.Memory}
  {sourceJoins : JoinEnv}
  {sourceState : rt.State}
  {target : FunDecl .impure}
  {sourceResult : ExecResult rt}
  {bodyTail : List Clight.Statement}
  {simulation :
    BasicBlockSimulation resultRelation directContext clightContext
      basicInitialLoweringState functionEntry lowered.function
      bodyContinuation targetLocals targetTemps targetMemory
      sourceJoins sourceState target.value sourceResult bodyTail}
  {generated :
    GeneratedCodeBodySimulation simulation}
  {label : Clight.Ident}

/--
The parameter list theorem remains available on the recursive-execution
placement by forgetting its execution index.
-/
theorem GeneratedFunctionJoinPlacement.functionParameters
    (placement :
      GeneratedFunctionJoinPlacement generated label) :
    lowered.function.parameters = placement.parameters := by
  exact
    (GeneratedFunctionJoinPlacement.toStatic
      (model := model) placement).functionParameters

/--
Every destination in an exact boxed-argument prefix remains present in the
automatic-variable list of the complete emitted Clight function.
-/
theorem GeneratedFunctionJoinPlacement.boxedDestinationMembersInFunction
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {argumentBinding : ToClight.LocalBinding}
    {entries : List (Param .impure × Nat)}
    (lowering :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding entries placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.codeInitialState) :
    BoxedArgumentDestinationMembers argumentBinding
      lowered.function.variables entries placement.surfaceOuterBefore
      placement.clightOuterBefore := by
  apply lowering.destinationMembers.mono
  intro item member
  have codeBeforeMember :=
    ToClight.lowerStatements_preservesVariable clightContext
      placement.surfaceCodeBefore placement.codeInitialState
      placement.clightCodeBefore generated.bodyInitialLoweringState
      item placement.codeBeforeLowering member
  have bodyMember :=
    ToClight.lowerStatements_preservesVariable clightContext
      [generated.body] generated.bodyInitialLoweringState
      generated.labelBodyStatements generated.bodyFinalLoweringState
      item generated.bodyLowering codeBeforeMember
  have codeAfterMember :=
    ToClight.lowerStatements_preservesVariable clightContext
      placement.surfaceCodeAfter generated.bodyFinalLoweringState
      placement.clightCodeAfter placement.codeFinalState
      item placement.codeAfterLowering bodyMember
  have variables_eq :
      lowered.function.variables =
        placement.codeFinalState.variables.reverse :=
    (GeneratedFunctionJoinPlacement.toStatic
      (model := model) placement).functionVariables
  rw [variables_eq]
  simpa using codeAfterMember

/--
A named source parameter occurs as its exact checked pair in the parameter
list of the generated Clight function.
-/
theorem GeneratedFunctionJoinPlacement.parameterMemberInFunction
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member :
      parameter ∈ placement.definition.parameters)
    (hname :
      parameter.name = some name)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext parameter.type = .ok clightType) :
    (identifier, clightType) ∈ lowered.function.parameters := by
  rw [placement.functionParameters]
  exact
    ToClight.lowerParameters_member_result
      placement.parametersLowering member hname hidentifier htype

/--
A named member of the actual generated Surface-C function parameter list has
the exact Clight binding fixed by identifier and type translation at the
post-parameter lowering state.
-/
theorem GeneratedFunctionJoinPlacement.parameterMemberResolves_eq
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member :
      parameter ∈ placement.definition.parameters)
    (hname :
      parameter.name = some name)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext parameter.type = .ok clightType) :
    ToClight.findLocal? name
        placement.parameterState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      } :=
  ToClight.lowerParameters_member_resolves_eq
    placement.parametersLowering member hname hidentifier htype

/--
On the actual boxed path, the emitted `_args` parameter is the exact
checked Clight function parameter and the exact local binding available before
the generated unpack declarations execute.
-/
theorem GeneratedFunctionJoinPlacement.boxedParameter
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext
          (.pointer .leanObjectPointer) =
        .ok clightType) :
    (identifier, clightType) ∈ lowered.function.parameters ∧
      ToClight.findLocal? "_args"
          placement.parameterState.locals =
        some {
          sourceName := "_args"
          identifier := identifier
          type := clightType
          kind := .variable
        } := by
  let parameter : Surface.Parameter := {
    type := .pointer .leanObjectPointer
    name := some "_args"
  }
  have parameterList :
      placement.definition.parameters = [parameter] := by
    simpa [parameter] using
      emitFunctionDefinition_boxed_parameters
        hinfo hactive hvalue hboxed hemission
  have member :
      parameter ∈ placement.definition.parameters := by
    rw [parameterList]
    simp
  have hname :
      parameter.name = some "_args" := by
    rfl
  constructor
  · exact
      placement.parameterMemberInFunction member hname
        hidentifier (by simpa [parameter] using htype)
  · exact
      placement.parameterMemberResolves_eq member hname
        hidentifier (by simpa [parameter] using htype)

/--
On the actual boxed path, the checked Clight function has exactly
the singleton `_args` parameter emitted by Lean's C backend.
-/
theorem GeneratedFunctionJoinPlacement.boxedFunctionParameters
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext
          (.pointer .leanObjectPointer) =
        .ok clightType) :
    lowered.function.parameters = [(identifier, clightType)] :=
  placement.functionParameters.trans
    (emitFunctionDefinition_boxed_lowerParameters
      hinfo hactive hvalue hboxed hemission hidentifier htype
      placement.parametersLowering)

/--
A named generated-function parameter has the exact binding fixed by identifier
and type translation after the complete generated prefixes have lowered, at
the state where the simulated LCNF basic block begins.
-/
theorem GeneratedFunctionJoinPlacement.parameterMemberResolvesAtBasicBlock_eq
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member :
      parameter ∈ placement.definition.parameters)
    (hname :
      parameter.name = some name)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext parameter.type = .ok clightType) :
    ToClight.findLocal? name
        basicInitialLoweringState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
  let binding : ToClight.LocalBinding := {
    sourceName := name
    identifier := identifier
    type := clightType
    kind := .variable
  }
  have parameterResolution :
      ToClight.findLocal? name
          placement.parameterState.locals =
        some binding := by
    simpa [binding] using
      placement.parameterMemberResolves_eq member hname
        hidentifier htype
  have outerResolution :
      ToClight.findLocal? name
          placement.codeInitialState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      placement.surfaceOuterBefore
      placement.parameterState placement.clightOuterBefore
      placement.codeInitialState name binding
      placement.outerBeforeLowering parameterResolution
  have codeResolution :
      ToClight.findLocal? name
          generated.bodyInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      placement.surfaceCodeBefore
      placement.codeInitialState placement.clightCodeBefore
      generated.bodyInitialLoweringState name binding
      placement.codeBeforeLowering outerResolution
  have declarationResolution :
      ToClight.findLocal? name
          basicInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      generated.surfaceDeclarations
      generated.bodyInitialLoweringState
      generated.clightDeclarations basicInitialLoweringState
      name binding generated.declarationsLowering codeResolution
  simpa [binding] using declarationResolution

end JoinPlacementMembers

end LeanCodegen.EmitC.SemanticBridge
