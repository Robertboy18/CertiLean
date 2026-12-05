/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Pipeline
import LeanCodegen.Simulation.Block.Basic
import LeanCodegen.ToClight.Entry

/-!
# Start and join label placement

Where the `_start` label and the join labels of a generated function sit in its checked
Clight body. `EmittedFunctionStartPlacement` places an emitted body under the outer
entry label without depending on a body simulation, so it can serve a self-tail jump. It
fixes the function's variables, return type and string table, and `emittedLabelLayout`
shows that the outer unpack prefix declares no selected label. From it come the resolved
`_start` execution and the self-tail-call simulations
`BasicBlockSimulation.selfTailCall`, `selfTailCallFromStoreResources` and
`selfTailCallFromFilteredStoreResources`. `GeneratedFunctionStartPlacement` is the
corresponding placement indexed by a body simulation.

For joins, `LoweredFunctionJoinPlacement` holds only emission, lowering and label-layout
facts, so it exists before the join body is simulated.
`EmittedFunctionDeclaredJoinCorePlacement` recovers it from the actual emission, with
bindings at the join entry, separation of `_start` from join labels, and absence of the
join label from the preceding prefix. `GeneratedFunctionJoinPlacement` and the declared
variants add the recursive execution index, and `CertifiedJoinPlacement` connects the
function-section label certificate to this placement through
`ofFunctionSectionCertificate`.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
Checked whole-function placement of an actual `Direct.emitCode` result under
the generated outer entry label. Unlike `GeneratedFunctionStartPlacement`,
this certificate does not depend on a completed body simulation, so it can be
used for a self-tail jump without introducing a circular proof term.
-/
structure EmittedFunctionStartPlacement
    {model : ClightSemantics.Model}
    (directContext : Direct.Context)
    (code : Code .impure)
    (clightContext : ToClight.Context)
    (lowered : ToClight.LoweredFunction)
    (continuation : ClightSemantics.Continuation model) : Type where
  definition : Surface.FunctionDefinition
  stringTable : ToClight.StringTable
  parameters : List (Clight.Ident × Clight.CType)
  parameterState : ToClight.State
  bodyInitialLoweringState : ToClight.State
  bodyFinalLoweringState : ToClight.State
  surfaceOuterBefore : List Surface.Statement
  body : Surface.Statement
  entryName : String
  entryLabel : Clight.Ident
  clightOuterBefore : List Clight.Statement
  bodyStatements : List Clight.Statement
  bodyEmission :
    Direct.emitCode directContext code = .ok body
  definitionBody :
    definition.body =
      surfaceOuterBefore ++
        [Surface.Statement.label entryName [body]]
  parametersLowering :
    (definition.parameters.mapM
      (ToClight.addParameter clightContext)).run
        { stringTable := stringTable } =
      .ok (parameters, parameterState)
  entryIdentifier :
    clightContext.identifier entryName = some entryLabel
  outerBeforeLowering :
    (ToClight.lowerStatements clightContext surfaceOuterBefore).run
        parameterState =
      .ok (clightOuterBefore, bodyInitialLoweringState)
  bodyLowering :
    (ToClight.lowerStatements clightContext [body]).run
        bodyInitialLoweringState =
      .ok (bodyStatements, bodyFinalLoweringState)
  functionLowering :
    ToClight.lowerFunction clightContext definition stringTable =
      .ok lowered
  outerLabelsAbsent :
    ∀ statement ∈ clightOuterBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel entryLabel statement
            nextContinuation =
          none

/--
Reuse one checked generated-function placement under another active
continuation. Emission and lowering are continuation-independent; only the
eventual label lookup is indexed by the continuation from which it starts.
-/
def EmittedFunctionStartPlacement.rebaseContinuation
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {initialContinuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered initialContinuation)
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionStartPlacement directContext code clightContext
      lowered continuation where
  definition := placement.definition
  stringTable := placement.stringTable
  parameters := placement.parameters
  parameterState := placement.parameterState
  bodyInitialLoweringState := placement.bodyInitialLoweringState
  bodyFinalLoweringState := placement.bodyFinalLoweringState
  surfaceOuterBefore := placement.surfaceOuterBefore
  body := placement.body
  entryName := placement.entryName
  entryLabel := placement.entryLabel
  clightOuterBefore := placement.clightOuterBefore
  bodyStatements := placement.bodyStatements
  bodyEmission := placement.bodyEmission
  definitionBody := placement.definitionBody
  parametersLowering := placement.parametersLowering
  entryIdentifier := placement.entryIdentifier
  outerBeforeLowering := placement.outerBeforeLowering
  bodyLowering := placement.bodyLowering
  functionLowering := placement.functionLowering
  outerLabelsAbsent := placement.outerLabelsAbsent

/--
The checked Clight function publishes exactly the automatic variables
accumulated after lowering the complete emitted body.
-/
theorem EmittedFunctionStartPlacement.functionVariables
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) :
    lowered.function.variables =
      placement.bodyFinalLoweringState.variables.reverse := by
  apply
    lowerFunction_variables placement.parametersLowering
      (hlowered := placement.functionLowering)
  rw [placement.definitionBody]
  exact
    lowerStatements_generatedStart placement.entryIdentifier
      placement.outerBeforeLowering placement.bodyLowering

/--
The checked lowered function retains exactly the Clight result type obtained
from the emitted surface-C function result.
-/
theorem EmittedFunctionStartPlacement.functionReturnType
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) :
    ToClight.ofType clightContext placement.definition.result =
      .ok lowered.function.returnType := by
  apply
    lowerFunction_returnType placement.parametersLowering
      (hlowered := placement.functionLowering)
  rw [placement.definitionBody]
  exact
    lowerStatements_generatedStart placement.entryIdentifier
      placement.outerBeforeLowering placement.bodyLowering

/--
The checked lowered function publishes exactly the string registry reached
after lowering the complete emitted body.
-/
theorem EmittedFunctionStartPlacement.functionStringTable
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) :
    lowered.stringTable =
      placement.bodyFinalLoweringState.stringTable := by
  apply
    lowerFunction_stringTable placement.parametersLowering
      (hlowered := placement.functionLowering)
  rw [placement.definitionBody]
  exact
    lowerStatements_generatedStart placement.entryIdentifier
      placement.outerBeforeLowering placement.bodyLowering

/--
Function emission determines the reserved `_start` entry
name and proves that the complete outer unpack prefix contains no declaration
of any selected Clight label.

The boxed branch uses the constructor-complete unpack-lowering certificate.
The nonboxed branch is the empty prefix that the emitter emits.
-/
theorem EmittedFunctionStartPlacement.emittedLabelLayout
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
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
      declaration.value = .code code)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (label : Clight.Ident) :
    placement.entryName = "_start" ∧
      Clight.StatementList.LabelAbsent label
        placement.clightOuterBefore := by
  obtain ⟨unpack, emittedCode, hunpack, hcode, hbody⟩ :=
    emitFunctionDefinition_body hinfo hactive hvalue hemission
  have bodyLists :
      placement.surfaceOuterBefore ++
          [Surface.Statement.label placement.entryName
            [placement.body]] =
        unpack ++
          [Surface.Statement.label "_start" [emittedCode]] :=
    placement.definitionBody.symm.trans hbody
  have bodyParts :
      placement.surfaceOuterBefore = unpack ∧
        Surface.Statement.label placement.entryName [placement.body] =
          Surface.Statement.label "_start" [emittedCode] := by
    apply List.concat_inj.mp
    simpa only [List.concat_eq_append] using bodyLists
  have label_eq := bodyParts.2
  injection label_eq with entryName_eq _statementList_eq
  rw [← hcontext] at hunpack hcode
  rw [← bodyParts.1] at hunpack
  refine ⟨entryName_eq, ?_⟩
  cases hboxed :
      (decide
          (declaration.params.size >
            directContext.closureMaxArgs) &&
        info.boxedName) with
  | false =>
      have surfaceOuterEmpty :
          placement.surfaceOuterBefore = [] := by
        have emittedEmpty := hunpack
        simp only [ConstructorCorrespondence.emitDefinitionUnpack,
          hboxed, Bool.false_eq_true, ↓reduceIte] at emittedEmpty
        change
          (Except.ok ([] : List Surface.Statement) :
              Direct.EmitResult (List Surface.Statement)) =
            .ok placement.surfaceOuterBefore at emittedEmpty
        exact (Except.ok.inj emittedEmpty).symm
      have outerLowering := placement.outerBeforeLowering
      rw [surfaceOuterEmpty] at outerLowering
      simp only [ToClight.lowerStatements] at outerLowering
      have output_eq := Except.ok.inj outerLowering
      have clightOuterEmpty :
          placement.clightOuterBefore = [] := by
        exact (congrArg Prod.fst output_eq).symm
      rw [clightOuterEmpty]
      intro statement member
      simp at member
  | true =>
      have boxedEmission :
          Direct.boxedArgumentDeclarations directContext declaration =
            .ok placement.surfaceOuterBefore := by
        simpa [ConstructorCorrespondence.emitDefinitionUnpack,
          hboxed] using hunpack
      exact
        (boxedArgumentDeclarations_lowering boxedEmission
          placement.outerBeforeLowering).labelsAbsent label

/--
Forget the emission fields and retain the exact executable entry
label placement in the checked Clight function.
-/
def EmittedFunctionStartPlacement.toStartLabelPlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) :
    StartLabelPlacement model lowered.function continuation
      placement.entryLabel placement.bodyStatements :=
  StartLabelPlacement.ofLoweredGeneratedFunction
    placement.definitionBody placement.parametersLowering
    placement.entryIdentifier placement.outerBeforeLowering
    placement.bodyLowering placement.functionLowering
    placement.outerLabelsAbsent

/--
Build the resolved `_start` execution directly from an actual emitted-function
placement and the checked execution of the tail-call assignment prefix.
-/
def StartTargetExecution.ofEmittedFunction
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfacePrefix : List Surface.Statement}
    {sourceTail : List Clight.Statement}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (prefixExecution :
      StatementPrefixExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry lowered.function continuation
        initialLocals initialTemps initialMemory
        finalLocals finalTemps finalMemory surfacePrefix
        (Clight.Statement.goto placement.entryLabel :: sourceTail))
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation) :
    StartTargetExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry lowered.function continuation bodyContinuation
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory surfacePrefix placement.entryName
      sourceTail placement.bodyStatements placement.bodyStatements where
  label := placement.entryLabel
  prefixExecution := prefixExecution
  labelResolution := placement.entryIdentifier
  placement := placement.toStartLabelPlacement
  bodyShape := rfl
  bodyContinuation_eq := bodyContinuation_eq

/--
Compose the self-tail-call branch with checked lowering,
resolved `_start` lookup, resumed-body execution, and the source runtime-call
derivation.
-/
def BasicBlockSimulation.selfTailCall
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {rootCode : Code .impure}
    {surfaceStatements : List Surface.Statement}
    {clightTail : List Clight.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements)
    (sourceExecution :
      SelfTailCallSourceExecution rt directContext declaration next
        surfaceStatements emission sourceJoins sourceState)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode clightContext
        lowered continuation)
    (hentryName :
      placement.entryName = "_start")
    (prefixExecution :
      StatementPrefixExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry lowered.function continuation
        initialLocals initialTemps initialMemory
        finalLocals finalTemps finalMemory
        emission.tailCall.prefixStatements
        (Clight.Statement.goto placement.entryLabel :: clightTail))
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
    (bodyRefinement :
      SelfTailCallBodyRefinement resultRelation sourceExecution
        functionEntry lowered.function bodyContinuation
        finalLocals finalTemps finalMemory placement.bodyStatements) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState (.let declaration next)
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      clightTail := by
  let startExecution :
      StartTargetExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry lowered.function continuation bodyContinuation
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory
        emission.tailCall.prefixStatements placement.entryName
        clightTail placement.bodyStatements placement.bodyStatements :=
    StartTargetExecution.ofEmittedFunction placement prefixExecution
      bodyContinuation_eq
  exact
    { surfaceStatements := surfaceStatements
      clightStatements :=
        prefixExecution.clightStatements ++
          [Clight.Statement.goto placement.entryLabel]
      finalLoweringState := finalLoweringState
      traces :=
        (startExecution.prefixExecution.traces ++
          ClightSemantics.sourceSeqHeadTraces model clightTail
            [model.emptyTrace]) ++
          bodyRefinement.traces
      targetState := bodyRefinement.targetState
      emission := emission.basicBlockEmission
      lowering := by
        simpa only [emission.tailCall.statements_eq, hentryName,
          startExecution, StartTargetExecution.ofEmittedFunction] using
            startExecution.lowering
      sourceExecution := sourceExecution.toExec
      targetExecution :=
        startExecution.targetExecution.trans
          bodyRefinement.bodyExecution
      resultRelated := bodyRefinement.resultRelated }

/--
Compose the self-tail-call branch from the individual scalar-store
resources selected by the emitter, rather than requiring an already assembled
execution of the complete parameter-update prefix.
-/
noncomputable def BasicBlockSimulation.selfTailCallFromStoreResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {rootCode : Code .impure}
    {surfaceStatements : List Surface.Statement}
    {clightTail : List Clight.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements)
    (sourceExecution :
      SelfTailCallSourceExecution rt directContext declaration next
        surfaceStatements emission sourceJoins sourceState)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode clightContext
        lowered continuation)
    (hentryName :
      placement.entryName = "_start")
    (prefixResources :
      TailCallPrefixExecutionResources model clightContext
        targetLocals targetTemps
        emission.tailCall.prefixStatements
        emission.tailCall.prefixEmission
        initialLoweringState finalLoweringState
        initialMemory finalMemory)
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
    (bodyRefinement :
      SelfTailCallBodyRefinement resultRelation sourceExecution
        functionEntry lowered.function bodyContinuation
        targetLocals targetTemps finalMemory placement.bodyStatements) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      targetLocals targetTemps initialMemory
      sourceJoins sourceState (.let declaration next)
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      clightTail := by
  let prefixExecution :=
    prefixResources.toPrefix functionEntry lowered.function continuation
      (Clight.Statement.goto placement.entryLabel :: clightTail)
      (Clight.Statement.sourceSeq_cons_ne_skip_of_head
        (Clight.Statement.goto placement.entryLabel) clightTail
        (by
          intro hequality
          cases hequality))
  exact
    BasicBlockSimulation.selfTailCall emission sourceExecution placement
      hentryName prefixExecution bodyContinuation_eq bodyRefinement

/--
Compose the self-tail-call branch from generalized resources
indexed by the exact `filterMapM` passes performed by `Direct.emitTailCall`.
-/
noncomputable def
    BasicBlockSimulation.selfTailCallFromFilteredStoreResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {rootCode : Code .impure}
    {surfaceStatements : List Surface.Statement}
    {clightTail : List Clight.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements)
    (sourceExecution :
      SelfTailCallSourceExecution rt directContext declaration next
        surfaceStatements emission sourceJoins sourceState)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode clightContext
        lowered continuation)
    (hentryName :
      placement.entryName = "_start")
    (prefixResources :
      FilteredTailCallPrefixExecutionResources model clightContext
        emission.tailCall.prefixStatements
        emission.tailCall.prefixEmission
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory)
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
    (bodyRefinement :
      SelfTailCallBodyRefinement resultRelation sourceExecution
        functionEntry lowered.function bodyContinuation
        finalLocals finalTemps finalMemory placement.bodyStatements) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      initialLocals initialTemps initialMemory
      sourceJoins sourceState (.let declaration next)
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      clightTail := by
  let prefixExecution :=
    prefixResources.toPrefix functionEntry lowered.function continuation
      (Clight.Statement.goto placement.entryLabel :: clightTail)
      (Clight.Statement.sourceSeq_cons_ne_skip_of_head
        (Clight.Statement.goto placement.entryLabel) clightTail
        (by
          intro hequality
          cases hequality))
  exact
    BasicBlockSimulation.selfTailCall emission sourceExecution placement
      hentryName prefixExecution bodyContinuation_eq bodyRefinement

/--
Checked whole-function lowering evidence that places an actual
`emitCode` result directly under the generated outer entry label.
-/
structure GeneratedFunctionStartPlacement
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
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail}
    (generated :
      GeneratedCodeBodySimulation simulation) : Type where
  definition : Surface.FunctionDefinition
  stringTable : ToClight.StringTable
  parameters : List (Clight.Ident × Clight.CType)
  parameterState : ToClight.State
  surfaceOuterBefore : List Surface.Statement
  entryName : String
  entryLabel : Clight.Ident
  clightOuterBefore : List Clight.Statement
  definitionBody :
    definition.body =
      surfaceOuterBefore ++
        [Surface.Statement.label entryName [generated.body]]
  parametersLowering :
    (definition.parameters.mapM
      (ToClight.addParameter clightContext)).run
        { stringTable := stringTable } =
      .ok (parameters, parameterState)
  entryIdentifier :
    clightContext.identifier entryName = some entryLabel
  outerBeforeLowering :
    (ToClight.lowerStatements clightContext surfaceOuterBefore).run
        parameterState =
      .ok (clightOuterBefore, generated.bodyInitialLoweringState)
  functionLowering :
    ToClight.lowerFunction clightContext definition stringTable =
      .ok lowered
  outerLabelsAbsent :
    ∀ statement ∈ clightOuterBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel entryLabel statement
            nextContinuation =
          none

/--
Simulation-independent checked-lowering evidence that places one
join body inside the complete generated Clight function.

This certificate contains only emission, lowering, and label-layout facts.
In particular, it can be constructed before recursively simulating the
selected join body.
-/
structure LoweredFunctionJoinPlacement
    {model : ClightSemantics.Model}
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (target : FunDecl .impure)
    (lowered : ToClight.LoweredFunction)
    (label : Clight.Ident) : Type where
  definition : Surface.FunctionDefinition
  stringTable : ToClight.StringTable
  parameters : List (Clight.Ident × Clight.CType)
  parameterState : ToClight.State
  bodyInitialLoweringState : ToClight.State
  bodyFinalLoweringState : ToClight.State
  codeInitialState : ToClight.State
  codeFinalState : ToClight.State
  codeStatement : Surface.Statement
  body : Surface.Statement
  labelBodyStatements : List Clight.Statement
  surfaceOuterBefore : List Surface.Statement
  surfaceCodeBefore : List Surface.Statement
  surfaceCodeAfter : List Surface.Statement
  entryName : String
  entryLabel : Clight.Ident
  clightOuterBefore : List Clight.Statement
  clightCodeBefore : List Clight.Statement
  clightCodeAfter : List Clight.Statement
  surfacePlacement :
    SurfaceCodeJoinPlacement directContext target codeStatement
      body surfaceCodeBefore surfaceCodeAfter
  definitionBody :
    definition.body =
      surfaceOuterBefore ++
        [Surface.Statement.label entryName [codeStatement]]
  parametersLowering :
    (definition.parameters.mapM
      (ToClight.addParameter clightContext)).run
        { stringTable := stringTable } =
      .ok (parameters, parameterState)
  entryIdentifier :
    clightContext.identifier entryName = some entryLabel
  targetIdentifier :
    clightContext.identifier
        (Direct.binderName target.binderName) =
      some label
  outerBeforeLowering :
    (ToClight.lowerStatements clightContext surfaceOuterBefore).run
        parameterState =
      .ok (clightOuterBefore, codeInitialState)
  codeBeforeLowering :
    (ToClight.lowerStatements clightContext surfaceCodeBefore).run
        codeInitialState =
      .ok (clightCodeBefore, bodyInitialLoweringState)
  bodyLowering :
    (ToClight.lowerStatements clightContext [body]).run
        bodyInitialLoweringState =
      .ok (labelBodyStatements, bodyFinalLoweringState)
  codeAfterLowering :
    (ToClight.lowerStatements clightContext surfaceCodeAfter).run
        bodyFinalLoweringState =
      .ok (clightCodeAfter, codeFinalState)
  functionLowering :
    ToClight.lowerFunction clightContext definition stringTable =
      .ok lowered
  entryLabel_ne :
    entryLabel ≠ label
  outerLabelsAbsent :
    ∀ statement ∈ clightOuterBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel label statement
            nextContinuation =
          none
  codeLabelsAbsent :
    ∀ statement ∈ clightCodeBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel label statement
            nextContinuation =
          none

/--
The exact lowering trace to a selected generated join body preserves agreement
between every accumulated local binding and the CompCert identifier allocated
for its Surface-C name.
-/
theorem LoweredFunctionJoinPlacement.bodyInitialSourceIdentifiersAgree
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {target : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label) :
    placement.bodyInitialLoweringState.SourceIdentifiersAgree
      clightContext := by
  have initialAgreement :
      ({ stringTable := placement.stringTable } :
        ToClight.State).SourceIdentifiersAgree clightContext := by
    intro name binding resolved
    simp [ToClight.findLocal?] at resolved
  have parameterAgreement :
      placement.parameterState.SourceIdentifiersAgree clightContext :=
    ToClight.lowerParameters_preservesSourceIdentifiers
      clightContext placement.definition.parameters
      { stringTable := placement.stringTable }
      placement.parameters placement.parameterState
      initialAgreement placement.parametersLowering
  have outerAgreement :
      placement.codeInitialState.SourceIdentifiersAgree clightContext :=
    ToClight.lowerStatements_preservesSourceIdentifiers
      clightContext placement.surfaceOuterBefore
      placement.parameterState placement.clightOuterBefore
      placement.codeInitialState parameterAgreement
      placement.outerBeforeLowering
  intro name binding resolved
  exact
    ToClight.lowerStatements_preservesSourceIdentifiers
      clightContext placement.surfaceCodeBefore
      placement.codeInitialState placement.clightCodeBefore
      placement.bodyInitialLoweringState outerAgreement
      placement.codeBeforeLowering resolved

/--
Join placement data derived from the actual emitted-function lowering, before
the semantic label-freshness facts needed by `findLabel` are attached.

The selected label, its generated Surface C position, every intermediate
lowering state, and the exact emitted Clight body shape are recovered from the
successful computations rather than supplied independently.
-/
structure EmittedFunctionDeclaredJoinCorePlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (target : FunDecl .impure) : Type where
  label : Clight.Ident
  joinBody : Surface.Statement
  bodyInitialLoweringState : ToClight.State
  bodyFinalLoweringState : ToClight.State
  codeFinalState : ToClight.State
  labelBodyStatements : List Clight.Statement
  surfaceCodeBefore : List Surface.Statement
  surfaceCodeAfter : List Surface.Statement
  clightCodeBefore : List Clight.Statement
  clightCodeAfter : List Clight.Statement
  surfacePlacement :
    DeclaredSurfaceCodeJoinPlacement directContext code target
      emitted.body joinBody surfaceCodeBefore surfaceCodeAfter
  targetIdentifier :
    clightContext.identifier
        (Direct.binderName target.binderName) =
      some label
  codeBeforeLowering :
    (ToClight.lowerStatements clightContext surfaceCodeBefore).run
        emitted.bodyInitialLoweringState =
      .ok (clightCodeBefore, bodyInitialLoweringState)
  bodyLowering :
    (ToClight.lowerStatements clightContext [joinBody]).run
        bodyInitialLoweringState =
      .ok (labelBodyStatements, bodyFinalLoweringState)
  codeAfterLowering :
    (ToClight.lowerStatements clightContext surfaceCodeAfter).run
        bodyFinalLoweringState =
      .ok (clightCodeAfter, codeFinalState)
  emittedBodyStatements :
    emitted.bodyStatements =
      [Clight.Statement.sourceSeq
        (clightCodeBefore ++
          Clight.Statement.label label
              (Clight.Statement.sourceSeq labelBodyStatements) ::
            clightCodeAfter)]
  emittedBodyFinalState :
    emitted.bodyFinalLoweringState =
      { codeFinalState with
        locals := emitted.bodyInitialLoweringState.locals }

/--
A named generated-function parameter retains its exact checked binding at the
selected join body's entry state.
-/
theorem EmittedFunctionDeclaredJoinCorePlacement.parameterMemberResolves_eq
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member :
      parameter ∈ emitted.definition.parameters)
    (hname :
      parameter.name = some name)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext parameter.type = .ok clightType) :
    ToClight.findLocal? name core.bodyInitialLoweringState.locals =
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
      ToClight.findLocal? name emitted.parameterState.locals =
        some binding := by
    simpa [binding] using
      ToClight.lowerParameters_member_resolves_eq
        emitted.parametersLowering member hname hidentifier htype
  have outerResolution :
      ToClight.findLocal? name emitted.bodyInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      emitted.surfaceOuterBefore emitted.parameterState
      emitted.clightOuterBefore emitted.bodyInitialLoweringState
      name binding emitted.outerBeforeLowering parameterResolution
  have codeResolution :
      ToClight.findLocal? name core.bodyInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      core.surfaceCodeBefore emitted.bodyInitialLoweringState
      core.clightCodeBefore core.bodyInitialLoweringState
      name binding core.codeBeforeLowering outerResolution
  simpa [binding] using codeResolution

/--
An automatic declaration in the emitted function's outer prefix retains its
exact checked binding at the selected join body's entry state.
-/
theorem
    EmittedFunctionDeclaredJoinCorePlacement.outerDeclarationMemberResolves_eq
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {surfaceType completeType : Surface.CType}
    {initializer : Option Surface.Initializer}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {kind : ToClight.LocalKind}
    (member :
      .declare .automatic surfaceType name initializer ∈
        emitted.surfaceOuterBefore)
    (hdeclarationType :
      ToClight.declarationType clightContext surfaceType initializer =
        .ok (completeType, clightType, kind))
    (hidentifier :
      clightContext.identifier name = some identifier) :
    ToClight.findLocal? name core.bodyInitialLoweringState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := kind
      } := by
  let binding : ToClight.LocalBinding := {
    sourceName := name
    identifier := identifier
    type := clightType
    kind := kind
  }
  have outerResolution :
      ToClight.findLocal? name emitted.bodyInitialLoweringState.locals =
        some binding := by
    simpa [binding] using
      ToClight.lowerStatements_declaration_member_resolves_eq
        emitted.outerBeforeLowering member hdeclarationType hidentifier
  have codeResolution :
      ToClight.findLocal? name core.bodyInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      core.surfaceCodeBefore emitted.bodyInitialLoweringState
      core.clightCodeBefore core.bodyInitialLoweringState
      name binding core.codeBeforeLowering outerResolution
  simpa [binding] using codeResolution

/--
Every automatic declaration produced by the enclosing code resolves to its
exact checked binding at the selected join body's entry state.
-/
theorem EmittedFunctionDeclaredJoinCorePlacement.declarationMemberResolves_eq
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {declarations : List Surface.Statement}
    (declarationsEmission :
      Direct.declareVariables directContext code = .ok declarations)
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member :
      .declare .automatic surfaceType name none ∈ declarations)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext surfaceType = .ok clightType) :
    ToClight.findLocal? name core.bodyInitialLoweringState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      } :=
  ToClight.lowerStatements_uninitialized_declaration_member_resolves_eq
    core.codeBeforeLowering
    (core.surfacePlacement.declarationMember
      declarationsEmission member)
    hidentifier htype

/--
Successful lowering of the real emitted function and declaration
spine determines the complete selected-join core placement.
-/
theorem EmittedFunctionStartPlacement.declaredJoinCorePlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {target : FunDecl .impure}
    (spine : DeclaredJoinOnSpine directContext target code) :
    Nonempty
      (EmittedFunctionDeclaredJoinCorePlacement emitted target) := by
  obtain ⟨joinBody, surfaceCodeBefore, surfaceCodeAfter,
      surfacePlacement⟩ :=
    spine.codeEmission emitted.bodyEmission
  obtain ⟨clightStatement, hstatement, bodyStatements_eq⟩ :=
    ToClight.lowerStatements_singleton_success emitted.bodyLowering
  obtain
    ⟨label, bodyInitialLoweringState, bodyFinalLoweringState,
      codeFinalState, clightCodeBefore, labelBodyStatements,
      clightCodeAfter, targetIdentifier, codeBeforeLowering,
      bodyLowering, codeAfterLowering, clightStatement_eq,
      bodyFinalState_eq⟩ :=
    lower_codeBlock_joinPlacement_resolution_success
      surfacePlacement.placement hstatement
  have emittedBodyStatements :
      emitted.bodyStatements =
        [Clight.Statement.sourceSeq
          (clightCodeBefore ++
            Clight.Statement.label label
                (Clight.Statement.sourceSeq labelBodyStatements) ::
              clightCodeAfter)] := by
    rw [bodyStatements_eq, clightStatement_eq]
  exact ⟨{
    label := label
    joinBody := joinBody
    bodyInitialLoweringState := bodyInitialLoweringState
    bodyFinalLoweringState := bodyFinalLoweringState
    codeFinalState := codeFinalState
    labelBodyStatements := labelBodyStatements
    surfaceCodeBefore := surfaceCodeBefore
    surfaceCodeAfter := surfaceCodeAfter
    clightCodeBefore := clightCodeBefore
    clightCodeAfter := clightCodeAfter
    surfacePlacement := surfacePlacement
    targetIdentifier := targetIdentifier
    codeBeforeLowering := codeBeforeLowering
    bodyLowering := bodyLowering
    codeAfterLowering := codeAfterLowering
    emittedBodyStatements := emittedBodyStatements
    emittedBodyFinalState := bodyFinalState_eq
  }⟩

/--
The `_start` label and a generated join label resolve to distinct
Clight identifiers. The source-name distinction comes from the emitter's
reserved entry label and generated-binder naming convention; identifier-table
injectivity transports it to CompCert identifiers.
-/
theorem EmittedFunctionDeclaredJoinCorePlacement.entryLabel_ne
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (entryName_eq : emitted.entryName = "_start") :
    emitted.entryLabel ≠ core.label := by
  apply
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      (left := emitted.entryName)
      (right := Direct.binderName target.binderName)
      (leftIdentifier := emitted.entryLabel)
      (rightIdentifier := core.label)
      sourceIdentifiersInjective
  · rw [entryName_eq]
    exact (Direct.binderName_ne_start target.binderName).symm
  · exact emitted.entryIdentifier
  · exact core.targetIdentifier

/--
Uniqueness of the complete generated label inventory proves that
the selected join's source label is absent from its exact Surface-C prefix.
-/
theorem EmittedFunctionDeclaredJoinCorePlacement.surfaceCodeBefore_labelAbsent
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    (labelsUnique :
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        directContext code) :
    Direct.binderName target.binderName ∉
      Surface.Statements.declaredLabels core.surfaceCodeBefore := by
  have emittedLabels :=
    GeneratedLabelReadiness.emitCode_declaredLabels
      emitted.bodyEmission
  have bodyLabelsNodup :
      (Surface.Statement.declaredLabels emitted.body).Nodup := by
    rw [emittedLabels]
    exact labelsUnique
  rw [core.surfacePlacement.placement.statement_eq] at bodyLabelsNodup
  simp only [Surface.Statement.declaredLabels,
    GeneratedLabelReadiness.surfaceDeclaredLabels_append,
    Surface.Statements.declaredLabels] at bodyLabelsNodup
  have separated :=
    (List.nodup_append.mp bodyLabelsNodup).2.2
  intro member
  exact
    separated
      (Direct.binderName target.binderName) member
      (Direct.binderName target.binderName)
      (by simp)
      rfl

/--
The checked lowering of the exact generated prefix transports source-label
freshness to structural absence of the selected CompCert identifier.
-/
theorem EmittedFunctionDeclaredJoinCorePlacement.codeLabelsAbsentOfUnique
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (labelsUnique :
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        directContext code) :
    Clight.StatementList.LabelAbsent core.label
      core.clightCodeBefore := by
  have correspond :=
    LabelReadiness.ToClight.lowerStatements_producesResolvedLabels
      clightContext core.surfaceCodeBefore
      emitted.bodyInitialLoweringState core.clightCodeBefore
      core.bodyInitialLoweringState core.codeBeforeLowering
  exact
    LabelReadiness.ToClight.StatementListLabelsCorrespond.labelAbsent
      sourceIdentifiersInjective core.targetIdentifier correspond
      (core.surfaceCodeBefore_labelAbsent labelsUnique)

/--
Attach the two structural label-layout facts to a placement core. Entry-label
separation is derived from the naming convention and the checked
identifier table; all emission and lowering fields are inherited from
computations.
-/
def EmittedFunctionDeclaredJoinCorePlacement.toLoweredFunctionJoinPlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (entryName_eq : emitted.entryName = "_start")
    (outerLabelsAbsent :
      Clight.StatementList.LabelAbsent core.label
        emitted.clightOuterBefore)
    (codeLabelsAbsent :
      Clight.StatementList.LabelAbsent core.label
        core.clightCodeBefore) :
    LoweredFunctionJoinPlacement (model := model) directContext
      clightContext target lowered core.label where
  definition := emitted.definition
  stringTable := emitted.stringTable
  parameters := emitted.parameters
  parameterState := emitted.parameterState
  bodyInitialLoweringState := core.bodyInitialLoweringState
  bodyFinalLoweringState := core.bodyFinalLoweringState
  codeInitialState := emitted.bodyInitialLoweringState
  codeFinalState := core.codeFinalState
  codeStatement := emitted.body
  body := core.joinBody
  labelBodyStatements := core.labelBodyStatements
  surfaceOuterBefore := emitted.surfaceOuterBefore
  surfaceCodeBefore := core.surfaceCodeBefore
  surfaceCodeAfter := core.surfaceCodeAfter
  entryName := emitted.entryName
  entryLabel := emitted.entryLabel
  clightOuterBefore := emitted.clightOuterBefore
  clightCodeBefore := core.clightCodeBefore
  clightCodeAfter := core.clightCodeAfter
  surfacePlacement := core.surfacePlacement.placement
  definitionBody := emitted.definitionBody
  parametersLowering := emitted.parametersLowering
  entryIdentifier := emitted.entryIdentifier
  targetIdentifier := core.targetIdentifier
  outerBeforeLowering := emitted.outerBeforeLowering
  codeBeforeLowering := core.codeBeforeLowering
  bodyLowering := core.bodyLowering
  codeAfterLowering := core.codeAfterLowering
  functionLowering := emitted.functionLowering
  entryLabel_ne :=
    core.entryLabel_ne sourceIdentifiersInjective entryName_eq
  outerLabelsAbsent :=
    LabelReadiness.Clight.StatementList.LabelAbsent.findLabel
      outerLabelsAbsent
  codeLabelsAbsent :=
    LabelReadiness.Clight.StatementList.LabelAbsent.findLabel
      codeLabelsAbsent

/--
Build the static selected-join placement from function
emission. The reserved entry name and both prefix-absence facts are derived
from checked computations and uniqueness of the complete generated
label inventory.
-/
def EmittedFunctionDeclaredJoinCorePlacement.toLoweredFunctionJoinPlacementOfEmission
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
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
      declaration.value = .code code)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some emitted.definition))
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (labelsUnique :
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        directContext code) :
    LoweredFunctionJoinPlacement (model := model) directContext
      clightContext target lowered core.label :=
  let layout :=
    emitted.emittedLabelLayout hcontext hinfo hactive hvalue
      hemission core.label
  core.toLoweredFunctionJoinPlacement sourceIdentifiersInjective
    layout.1 layout.2
    (core.codeLabelsAbsentOfUnique
      sourceIdentifiersInjective labelsUnique)

/--
All checked-lowering evidence that places one recursively simulated
join body inside the complete generated Clight function.
-/
structure GeneratedFunctionJoinPlacement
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
    (generated :
      GeneratedCodeBodySimulation simulation)
    (label : Clight.Ident) : Type where
  definition : Surface.FunctionDefinition
  stringTable : ToClight.StringTable
  parameters : List (Clight.Ident × Clight.CType)
  parameterState : ToClight.State
  codeInitialState : ToClight.State
  codeFinalState : ToClight.State
  codeStatement : Surface.Statement
  surfaceOuterBefore : List Surface.Statement
  surfaceCodeBefore : List Surface.Statement
  surfaceCodeAfter : List Surface.Statement
  entryName : String
  entryLabel : Clight.Ident
  clightOuterBefore : List Clight.Statement
  clightCodeBefore : List Clight.Statement
  clightCodeAfter : List Clight.Statement
  surfacePlacement :
    SurfaceCodeJoinPlacement directContext target codeStatement
      generated.body surfaceCodeBefore surfaceCodeAfter
  definitionBody :
    definition.body =
      surfaceOuterBefore ++
        [Surface.Statement.label entryName [codeStatement]]
  parametersLowering :
    (definition.parameters.mapM
      (ToClight.addParameter clightContext)).run
        { stringTable := stringTable } =
      .ok (parameters, parameterState)
  entryIdentifier :
    clightContext.identifier entryName = some entryLabel
  targetIdentifier :
    clightContext.identifier
        (Direct.binderName target.binderName) =
      some label
  outerBeforeLowering :
    (ToClight.lowerStatements clightContext surfaceOuterBefore).run
        parameterState =
      .ok (clightOuterBefore, codeInitialState)
  codeBeforeLowering :
    (ToClight.lowerStatements clightContext surfaceCodeBefore).run
        codeInitialState =
      .ok (clightCodeBefore, generated.bodyInitialLoweringState)
  codeAfterLowering :
    (ToClight.lowerStatements clightContext surfaceCodeAfter).run
        generated.bodyFinalLoweringState =
      .ok (clightCodeAfter, codeFinalState)
  functionLowering :
    ToClight.lowerFunction clightContext definition stringTable =
      .ok lowered
  entryLabel_ne :
    entryLabel ≠ label
  outerLabelsAbsent :
    ∀ statement ∈ clightOuterBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel label statement
            nextContinuation =
          none
  codeLabelsAbsent :
    ∀ statement ∈ clightCodeBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel label statement
            nextContinuation =
          none

/--
Forget the recursive execution index and retain the static generated-function
placement that was established entirely by emission and lowering.
-/
def GeneratedFunctionJoinPlacement.toStatic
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
      GeneratedFunctionJoinPlacement generated label) :
    LoweredFunctionJoinPlacement (model := model) directContext
      clightContext target lowered label where
  definition := placement.definition
  stringTable := placement.stringTable
  parameters := placement.parameters
  parameterState := placement.parameterState
  bodyInitialLoweringState := generated.bodyInitialLoweringState
  bodyFinalLoweringState := generated.bodyFinalLoweringState
  codeInitialState := placement.codeInitialState
  codeFinalState := placement.codeFinalState
  codeStatement := placement.codeStatement
  body := generated.body
  labelBodyStatements := generated.labelBodyStatements
  surfaceOuterBefore := placement.surfaceOuterBefore
  surfaceCodeBefore := placement.surfaceCodeBefore
  surfaceCodeAfter := placement.surfaceCodeAfter
  entryName := placement.entryName
  entryLabel := placement.entryLabel
  clightOuterBefore := placement.clightOuterBefore
  clightCodeBefore := placement.clightCodeBefore
  clightCodeAfter := placement.clightCodeAfter
  surfacePlacement := placement.surfacePlacement
  definitionBody := placement.definitionBody
  parametersLowering := placement.parametersLowering
  entryIdentifier := placement.entryIdentifier
  targetIdentifier := placement.targetIdentifier
  outerBeforeLowering := placement.outerBeforeLowering
  codeBeforeLowering := placement.codeBeforeLowering
  bodyLowering := generated.bodyLowering
  codeAfterLowering := placement.codeAfterLowering
  functionLowering := placement.functionLowering
  entryLabel_ne := placement.entryLabel_ne
  outerLabelsAbsent := placement.outerLabelsAbsent
  codeLabelsAbsent := placement.codeLabelsAbsent

/--
The selected static generated-function placement additionally retains the
fact that every parameter of the selected join was declared in the
exact code prefix preceding its label.
-/
structure LoweredFunctionDeclaredJoinPlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {target : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label) : Prop where
  parameterDeclaration :
    ∀ {parameter : Param .impure},
      parameter ∈ target.params.toList →
        ∃ surfaceType,
          Direct.ofImpureType parameter.type = .ok surfaceType ∧
            .declare .automatic surfaceType
                (Direct.binderName parameter.binderName) none ∈
              placement.surfaceCodeBefore

/--
The selected generated-function placement additionally retains the
fact that every parameter of the selected join was declared in the exact code
prefix preceding its label.
-/
structure GeneratedFunctionDeclaredJoinPlacement
    {generated : GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    (target : FunDecl .impure)
    (placement :
      GeneratedFunctionJoinPlacement generated label) : Prop where
  parameterDeclaration :
    ∀ {parameter : Param .impure},
      parameter ∈ target.params.toList →
        ∃ surfaceType,
          Direct.ofImpureType parameter.type = .ok surfaceType ∧
            .declare .automatic surfaceType
                (Direct.binderName parameter.binderName) none ∈
              placement.surfaceCodeBefore

/--
On the boxed path of the real function emitter, the placement's
outer prefix is exactly the emitted boxed-argument declaration list, and its
entry statement is exactly the emitted `_start` code statement.
-/
theorem GeneratedFunctionJoinPlacement.boxedOuterEmission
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
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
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
      declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition)) :
    Direct.boxedArgumentDeclarations directContext declaration =
        .ok placement.surfaceOuterBefore ∧
      ∃ emittedCode,
        Direct.emitCode directContext code = .ok emittedCode ∧
        placement.entryName = "_start" ∧
        placement.codeStatement = emittedCode := by
  obtain
    ⟨unpack, emittedCode, _hparameters, hunpack, hcode, hbody⟩ :=
    emitFunctionDefinition_boxed_body
      hinfo hactive hvalue hboxed hemission
  have bodyLists :
      placement.surfaceOuterBefore ++
          [Surface.Statement.label placement.entryName
            [placement.codeStatement]] =
        unpack ++
          [Surface.Statement.label "_start" [emittedCode]] :=
    placement.definitionBody.symm.trans hbody
  have bodyParts :
      placement.surfaceOuterBefore = unpack ∧
        Surface.Statement.label placement.entryName
            [placement.codeStatement] =
          Surface.Statement.label "_start" [emittedCode] := by
    apply List.concat_inj.mp
    simpa only [List.concat_eq_append] using bodyLists
  have label_eq := bodyParts.2
  injection label_eq with entryName_eq statementList_eq
  injection statementList_eq with codeStatement_eq
  rw [← hcontext] at hunpack hcode
  rw [← bodyParts.1] at hunpack
  exact
    ⟨hunpack, emittedCode, hcode,
      entryName_eq, codeStatement_eq⟩

end LeanCodegen.EmitC.SemanticBridge

namespace LeanCodegen.EmitC.CertifiedJoinPlacement

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open SemanticBridge

/--
Build the selected join placement from an actual member of a certified
function section. Generated-label uniqueness is selected from the
section certificate and transported to the exact per-function emitter context.
-/
def ofFunctionSectionCertificate
    {model : ClightSemantics.Model}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate
        resolved runtime clightContext output)
    {declaration : Decl .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    {directContext : Direct.Context}
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {info : Direct.FunctionInfo}
    (hcontext :
      directContext = {
        resolved.context runtime with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (hinfo :
      Direct.requireFunction
          (resolved.context runtime) declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hemission :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some emitted.definition))
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective) :
    LoweredFunctionJoinPlacement (model := model) directContext
      clightContext target lowered core.label := by
  have labelsUnique :
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        directContext code := by
    rw [hcontext]
    simpa [GeneratedLabelCertificate.declarationContext,
      FunctionContext.forDeclaration] using
      certificate.codeGeneratedLabelsUnique declarationMember hvalue
  exact
    core.toLoweredFunctionJoinPlacementOfEmission
      hcontext hinfo hactive hvalue hemission
      sourceIdentifiersInjective labelsUnique

end LeanCodegen.EmitC.CertifiedJoinPlacement
