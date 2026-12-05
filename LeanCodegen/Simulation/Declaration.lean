/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.Derivation
import LeanCodegen.Simulation.Entry.Exec
import LeanCodegen.Program.Certificate

/-!
# Whole-declaration simulation

A recursive simulation of an impure LCNF body connected to the `_start` body of the
generated function, and then to its occurrence in the assembled program.
-/

/-!
## Global resolution of an assembled function

The occurrence-specific Clight function selected from the complete
generated-C translation unit and retained by checked program assembly
resolves as a Clight global function.
-/

namespace LeanCodegen.EmitC.AssembledSimulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

/--
The exact internal definition selected from an assembled program resolves as
a Clight global function in any corresponding program environment.
-/
def selectedGlobalFunctionResolution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {program : Clight.ProgramInput}
    (selection :
      LeanObjectTagClight.AssembledFunctionResolution
        model clightContext definition program.definitions)
    {memory : model.Memory}
    (environment :
      LeanObjectTagClight.ProgramGlobalEnvironment model program memory)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals selection.identifier = none) :
    InternalFunctionExecution.Resolution model locals memory
      selection.identifier
      (ClightSemantics.functionType selection.loweredFunction.function)
      selection.loweredFunction.function :=
  environment.resolveInternalMember
    selection.definitionMember locals localAbsent

end LeanCodegen.EmitC.AssembledSimulation

/-!
## Whole-declaration simulation

This module connects a recursive simulation indexed by an actual impure LCNF
`Code` value directly to the `_start` body of the generated C function for a
declaration whose value is that same `Code`.

Unlike the join-target theorem, the source body is not supplied through a
separate `FunDecl`: the theorem index itself requires
`declaration.value = .code code`.
-/

namespace LeanCodegen.EmitC.DeclarationSimulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

/--
Execution of the generated outer function prefix up to the `_start` body that
contains the recursively simulated declaration code.
-/
structure GeneratedFunctionStartPrefixExecution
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
    {generated :
      GeneratedCodeBodySimulation simulation}
    (placement : GeneratedFunctionStartPlacement generated)
    (continuation : ClightSemantics.Continuation model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (entryMemory : model.Memory) : Type where
  outer :
    StatementPrefixExecution model clightContext
      placement.parameterState generated.bodyInitialLoweringState
      functionEntry lowered.function continuation
      entryLocals entryTemps entryMemory
      targetLocals targetTemps targetMemory
      placement.surfaceOuterBefore
      [.label placement.entryLabel
        (Clight.Statement.sourceSeq generated.labelBodyStatements)]
  bodyContinuation_eq :
    bodyContinuation = continuation

/--
Build the direct start-prefix execution from the exact boxed-argument list.
The generated stores retain the function-entry locals and temporaries.
-/
def GeneratedFunctionStartPrefixExecution.ofBoxedOuter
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
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory targetMemory : model.Memory}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        continuation entryLocals entryTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {placement : GeneratedFunctionStartPlacement generated}
    {entries : List (Param .impure × Nat)}
    (boxed :
      BoxedArgumentListExecution directContext model clightContext
        placement.parameterState generated.bodyInitialLoweringState
        functionEntry lowered.function continuation
        entryLocals entryTemps entryMemory targetMemory
        entries placement.surfaceOuterBefore
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq generated.labelBodyStatements)]) :
    GeneratedFunctionStartPrefixExecution placement continuation
      entryLocals entryTemps entryMemory where
  outer := boxed.statementPrefix
  bodyContinuation_eq := rfl

/--
The direct generated prefix starts at the exact checked Clight function body
and reaches the recursively simulated declaration body.
-/
theorem GeneratedFunctionStartPrefixExecution.targetExecution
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
    {generated :
      GeneratedCodeBodySimulation simulation}
    {placement : GeneratedFunctionStartPlacement generated}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory : model.Memory}
    (execution :
      GeneratedFunctionStartPrefixExecution placement continuation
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
  have functionBody :
      lowered.function.body =
        Clight.Statement.sourceSeq
          (placement.clightOuterBefore ++
            [.label placement.entryLabel
              (Clight.Statement.sourceSeq
                generated.labelBodyStatements)]) :=
    lowerFunction_generatedStart_body placement.definitionBody
      placement.parametersLowering placement.entryIdentifier
      placement.outerBeforeLowering generated.bodyLowering
      placement.functionLowering
  have outerExecution :
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function lowered.function.body
          continuation entryLocals entryTemps entryMemory)
        execution.outer.traces
        (.executing lowered.function
          (.label placement.entryLabel
            (Clight.Statement.sourceSeq generated.labelBodyStatements))
          continuation targetLocals targetTemps targetMemory) := by
    simpa only [functionBody, outerStatements,
      Clight.Statement.sourceSeq_singleton] using
      execution.outer.execution
  have labelExecution :
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function
          (.label placement.entryLabel
            (Clight.Statement.sourceSeq generated.labelBodyStatements))
          continuation targetLocals targetTemps targetMemory)
        [model.emptyTrace]
        (.executing lowered.function
          (Clight.Statement.sourceSeq generated.labelBodyStatements)
          bodyContinuation targetLocals targetTemps targetMemory) := by
    have labelExecution' :
        ClightSemantics.Steps model functionEntry
          (.executing lowered.function
            (.label placement.entryLabel
              (Clight.Statement.sourceSeq generated.labelBodyStatements))
            continuation targetLocals targetTemps targetMemory)
          [model.emptyTrace]
          (.executing lowered.function
            (Clight.Statement.sourceSeq generated.labelBodyStatements)
            continuation targetLocals targetTemps targetMemory) :=
      ClightSemantics.Steps.single .label
    simpa only [execution.bodyContinuation_eq] using labelExecution'
  exact
    ⟨execution.outer.traces ++ [model.emptyTrace],
      outerExecution.trans labelExecution⟩

/--
Compose the direct generated prefix with the recursively verified declaration
body and its nested join suffix.
-/
theorem GeneratedFunctionStartPrefixExecution.bodyExecution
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
    {generated :
      GeneratedCodeBodySimulation simulation}
    {placement : GeneratedFunctionStartPlacement generated}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory : model.Memory}
    (execution :
      GeneratedFunctionStartPrefixExecution placement continuation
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
Start from the actual Clight internal-call state and execute the complete
generated C function for the recursively simulated declaration body.
-/
theorem GeneratedFunctionStartPrefixExecution.internalFunctionExecution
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
    {generated :
      GeneratedCodeBodySimulation simulation}
    {placement : GeneratedFunctionStartPlacement generated}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    (execution :
      GeneratedFunctionStartPrefixExecution placement continuation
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
  exact
    ⟨model.emptyTrace :: bodyTraces,
      ClightSemantics.Steps.internal_function
        lowered.function arguments continuation
        initialMemory entryMemory entryLocals entryTemps
        bodyTraces simulation.targetState entry bodyExecution⟩

/--
A named generated-function parameter retains its exact binding at the
lowering state where recursive execution of the declaration body begins.
-/
theorem
    GeneratedFunctionStartPlacement.parameterMemberResolvesAtBasicBlock_eq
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
    {generated :
      GeneratedCodeBodySimulation simulation}
    (placement : GeneratedFunctionStartPlacement generated)
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member : parameter ∈ placement.definition.parameters)
    (hname : parameter.name = some name)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext parameter.type = .ok clightType) :
    ToClight.findLocal? name basicInitialLoweringState.locals =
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
      ToClight.findLocal? name placement.parameterState.locals =
        some binding := by
    simpa [binding] using
      ToClight.lowerParameters_member_resolves_eq
        placement.parametersLowering member hname hidentifier htype
  have outerResolution :
      ToClight.findLocal? name
          generated.bodyInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      placement.surfaceOuterBefore placement.parameterState
      placement.clightOuterBefore generated.bodyInitialLoweringState
      name binding placement.outerBeforeLowering parameterResolution
  have declarationResolution :
      ToClight.findLocal? name basicInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      generated.surfaceDeclarations generated.bodyInitialLoweringState
      generated.clightDeclarations basicInitialLoweringState
      name binding generated.declarationsLowering outerResolution
  simpa [binding] using declarationResolution

/--
The direct start placement yields the generated-local certificate for the
actual singleton `_args` parameter on Lean's boxed path.
-/
def GeneratedFunctionStartPlacement.boxedParameterLocalBindingCertificate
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
    {generated :
      GeneratedCodeBodySimulation simulation}
    (placement : GeneratedFunctionStartPlacement generated)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (hinfo :
      Direct.requireFunction baseContext declaration.name = .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue : declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext (.pointer .leanObjectPointer) =
        .ok clightType) :
    GeneratedLocalBindingCertificate clightContext
      basicInitialLoweringState (.pointer .leanObjectPointer) "_args" := by
  let parameter : Surface.Parameter := {
    type := .pointer .leanObjectPointer
    name := some "_args"
  }
  have parameterList :
      placement.definition.parameters = [parameter] := by
    simpa [parameter] using
      emitFunctionDefinition_boxed_parameters
        hinfo hactive hvalue hboxed hemission
  let binding : ToClight.LocalBinding := {
    sourceName := "_args"
    identifier := identifier
    type := clightType
    kind := .variable
  }
  have resolves :
      ToClight.findLocal? "_args" basicInitialLoweringState.locals =
        some binding := by
    simpa [binding] using
      LeanCodegen.EmitC.DeclarationSimulation.GeneratedFunctionStartPlacement.parameterMemberResolvesAtBasicBlock_eq
        placement
        (parameter := parameter)
        (name := "_args")
        (identifier := identifier)
        (clightType := clightType)
        (by rw [parameterList]; simp)
        rfl hidentifier (by simpa [parameter] using htype)
  exact
    GeneratedLocalBindingCertificate.ofResolution
      (clightContext := clightContext)
      (initialLoweringState := basicInitialLoweringState)
      (surfaceType := .pointer .leanObjectPointer)
      (name := "_args")
      binding (by simpa [binding] using htype) rfl resolves

/--
On the boxed path, a simulation-independent emitted start
placement contains exactly the unpacking prefix returned by
`emitFunctionDefinition`, followed by the generated `_start` label.
-/
theorem EmittedFunctionStartPlacement.boxedOuterEmission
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
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition)) :
    Direct.boxedArgumentDeclarations directContext declaration =
        .ok placement.surfaceOuterBefore ∧
      placement.entryName = "_start" := by
  obtain
    ⟨unpack, emittedCode, _hparameters, hunpack, hcode, hbody⟩ :=
    emitFunctionDefinition_boxed_body
      hinfo hactive hvalue hboxed hemission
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
  exact ⟨hunpack, entryName_eq⟩

/--
The checked Clight function retains the exact parameters produced by the
simulation-independent emitted placement.
-/
theorem EmittedFunctionStartPlacement.functionParameters
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) :
    lowered.function.parameters = placement.parameters := by
  apply lowerFunction_parameters placement.parametersLowering
  · rw [placement.definitionBody]
    exact
      lowerStatements_generatedStart placement.entryIdentifier
        placement.outerBeforeLowering placement.bodyLowering
  · exact placement.functionLowering

/--
Every boxed-argument destination emitted before `_start` remains an
automatic variable of the complete checked Clight function.
-/
theorem
    EmittedFunctionStartPlacement.boxedDestinationMembersInFunction
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {argumentBinding : ToClight.LocalBinding}
    {entries : List (Param .impure × Nat)}
    (lowering :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding entries placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.bodyInitialLoweringState) :
    BoxedArgumentDestinationMembers argumentBinding
      lowered.function.variables entries placement.surfaceOuterBefore
      placement.clightOuterBefore := by
  apply lowering.destinationMembers.mono
  intro item member
  have bodyMember :=
    ToClight.lowerStatements_preservesVariable clightContext
      [placement.body] placement.bodyInitialLoweringState
      placement.bodyStatements placement.bodyFinalLoweringState
      item placement.bodyLowering member
  rw [
    LeanCodegen.EmitC.SemanticBridge.EmittedFunctionStartPlacement.functionVariables
      placement]
  simpa using bodyMember

/--
A generated function parameter retains its exact local binding after the
boxed outer prefix, at the lowering state where the emitted `_start` body
begins.
-/
theorem
    EmittedFunctionStartPlacement.parameterMemberResolvesAtBody_eq
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member : parameter ∈ placement.definition.parameters)
    (hname : parameter.name = some name)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext parameter.type = .ok clightType) :
    ToClight.findLocal? name
        placement.bodyInitialLoweringState.locals =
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
      ToClight.findLocal? name placement.parameterState.locals =
        some binding := by
    simpa [binding] using
      ToClight.lowerParameters_member_resolves_eq
        placement.parametersLowering member hname hidentifier htype
  have outerResolution :
      ToClight.findLocal? name
          placement.bodyInitialLoweringState.locals =
        some binding :=
    ToClight.lowerStatements_preservesLocal clightContext
      placement.surfaceOuterBefore placement.parameterState
      placement.clightOuterBefore placement.bodyInitialLoweringState
      name binding placement.outerBeforeLowering parameterResolution
  simpa [binding] using outerResolution

/--
The emitted placement yields the exact generated-local certificate for the
singleton `_args` parameter without depending on a recursive body
simulation.
-/
def EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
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
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (hinfo :
      Direct.requireFunction baseContext declaration.name = .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue : declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext (.pointer .leanObjectPointer) =
        .ok clightType) :
    GeneratedLocalBindingCertificate clightContext
      placement.bodyInitialLoweringState
      (.pointer .leanObjectPointer) "_args" := by
  let parameter : Surface.Parameter := {
    type := .pointer .leanObjectPointer
    name := some "_args"
  }
  have parameterList :
      placement.definition.parameters = [parameter] := by
    simpa [parameter] using
      emitFunctionDefinition_boxed_parameters
        hinfo hactive hvalue hboxed hemission
  let binding : ToClight.LocalBinding := {
    sourceName := "_args"
    identifier := identifier
    type := clightType
    kind := .variable
  }
  have resolves :
      ToClight.findLocal? "_args"
          placement.bodyInitialLoweringState.locals =
        some binding := by
    simpa [binding] using
      LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.parameterMemberResolvesAtBody_eq
        placement
        (parameter := parameter)
        (name := "_args")
        (identifier := identifier)
        (clightType := clightType)
        (by rw [parameterList]; simp)
        rfl hidentifier (by simpa [parameter] using htype)
  exact
    GeneratedLocalBindingCertificate.ofResolution
      (clightContext := clightContext)
      (initialLoweringState := placement.bodyInitialLoweringState)
      (surfaceType := .pointer .leanObjectPointer)
      (name := "_args")
      binding (by simpa [binding] using htype) rfl resolves

/--
The checked function of an emitted boxed placement has exactly the singleton
`_args` parameter used by the C entry.
-/
theorem EmittedFunctionStartPlacement.boxedFunctionParameters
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
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (hinfo :
      Direct.requireFunction baseContext declaration.name = .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue : declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext (.pointer .leanObjectPointer) =
        .ok clightType) :
    lowered.function.parameters = [(identifier, clightType)] :=
  (LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.functionParameters
    placement).trans
    (emitFunctionDefinition_boxed_lowerParameters
      hinfo hactive hvalue hboxed hemission hidentifier htype
      placement.parametersLowering)

/--
The pinned CompCert entry and pointer-memory laws construct every memory
state for the exact boxed prefix of a simulation-independent emitted
placement. The resulting memory is therefore available before choosing the
recursive body simulation.
-/
theorem
    EmittedFunctionStartPlacement.existsBoxedExecutionResourcesWithCompCertMemoryLaws
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {callMemory entryMemory : model.Memory}
    {arguments : List model.Value}
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (compCertLaws :
      RuntimeRefinement.CompCertV318BoxedEntryLaws
        model clightContext allocator)
    (emission :
      RuntimeRefinement.BoxedEntryEmission directContext baseContext declaration
        clightContext placement.definition info code identifier clightType)
    (entry :
      ClightSemantics.FunctionEntry1 model allocator lowered.function
        arguments callMemory entryLocals entryTemps entryMemory)
    (arguments_eq :
      arguments = [model.pointerValue arrayBlock arrayOffset])
    (arrayBlockValid :
      model.validBlock callMemory arrayBlock)
    (initialized :
      RuntimeRefinement.InitializedBoxedArgumentArray model clightContext
        declaration.params.size arrayBlock arrayOffset values entryMemory) :
    let generatedLocal :=
      LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
        placement emission.requireFunction_eq emission.active emission.value_eq
        emission.boxed emission.emit_eq emission.identifier_eq
        emission.ofType_eq
    ∃ outerMemory,
      RuntimeRefinement.GeneratedBoxedArgumentExecutionResources
        directContext model clightContext generatedLocal functionEntry
        lowered.function continuation entryLocals entryTemps arrayBlock
        arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq placement.bodyStatements)]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.bodyInitialLoweringState entryMemory outerMemory := by
  obtain ⟨⟨hcontext, hinfo, hactive, hvalue, hemission⟩, hboxed,
    hidentifier, htype⟩ := emission
  let generatedLocal :=
    LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
      placement hinfo hactive hvalue hboxed hemission hidentifier htype
  have outerEmission :
      Direct.boxedArgumentDeclarations directContext declaration =
        .ok placement.surfaceOuterBefore :=
    (LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedOuterEmission
      placement hcontext hinfo hactive hvalue hboxed hemission).1
  have lowering :
      BoxedArgumentListLowering directContext clightContext
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.bodyInitialLoweringState :=
    boxedArgumentDeclarations_lowering
      outerEmission placement.outerBeforeLowering
  let parameter : Surface.Parameter := {
    type := .pointer .leanObjectPointer
    name := some "_args"
  }
  have parameterList :
      placement.definition.parameters = [parameter] := by
    simpa [parameter] using
      emitFunctionDefinition_boxed_parameters
        hinfo hactive hvalue hboxed hemission
  have argumentAtParameterState :
      ToClight.findLocal? "_args" placement.parameterState.locals =
        some generatedLocal.binding := by
    change
      ToClight.findLocal? "_args" placement.parameterState.locals =
        some {
          sourceName := "_args"
          identifier := identifier
          type := clightType
          kind := .variable
        }
    exact
      ToClight.lowerParameters_member_resolves_eq
        placement.parametersLowering
        (parameter := parameter)
        (by rw [parameterList]; simp)
        rfl hidentifier (by simpa [parameter] using htype)
  have storeLowering :
      BoxedArgumentListStoreLowering directContext clightContext
        generatedLocal.binding
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.bodyInitialLoweringState :=
    BoxedArgumentListStoreLowering.ofLowering
      lowering argumentAtParameterState
  have generatedBinding :
      generatedLocal.binding = {
        sourceName := "_args"
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
    rfl
  have generatedArgumentIdentifier :
      clightContext.identifier "_args" =
        some generatedLocal.binding.identifier := by
    rw [generatedBinding]
    exact hidentifier
  have parametersEq :
      lowered.function.parameters =
        [(generatedLocal.binding.identifier,
          generatedLocal.binding.type)] := by
    rw [generatedBinding]
    exact
      LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedFunctionParameters
        placement hinfo hactive hvalue hboxed hemission hidentifier htype
  have bindingTypeEq :
      generatedLocal.binding.type =
        .pointer
          (ToClight.pointerType clightContext.leanObjectType)
          Clight.noAttr := by
    simpa [ToClight.pointerType] using
      (RuntimeRefinement.boxedArgumentsBindingType
        (generatedLocal := generatedLocal))
  have members :
      BoxedArgumentDestinationMembers generatedLocal.binding
        lowered.function.variables
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.clightOuterBefore :=
    LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedDestinationMembersInFunction
      placement storeLowering
  have suffixNonempty :
      ∀ statements : List Clight.Statement,
        Clight.Statement.sourceSeq
          (statements ++
            [.label placement.entryLabel
              (Clight.Statement.sourceSeq
                placement.bodyStatements)]) ≠ .skip := by
    intro statements
    exact
      Clight.Statement.sourceSeq_append_label_ne_skip statements
        placement.entryLabel
        (Clight.Statement.sourceSeq placement.bodyStatements)
  exact
    RuntimeRefinement.GeneratedBoxedArgumentDestinationLocals.existsExecutionResourcesOfSingletonFunctionEntry
      sourceIdentifiersInjective generatedArgumentIdentifier
      compCertLaws.pointerMemory
      compCertLaws.entryLocalBlocksInjective
      compCertLaws.entryPointerLocalStoresAvailable
      compCertLaws.entryPreexistingBlockDistinctFromLocals
      entry parametersEq bindingTypeEq arguments_eq storeLowering members
      arrayBlockValid initialized
      (fun _entry member => by simpa using List.snd_lt_of_mem_zipIdx member)
      suffixNonempty

/--
Determinism of `emitCode` and checked singleton-statement lowering identifies
the independently emitted body with the body surrounding a recursive
simulation, provided both lowerings start from the same state.
-/
theorem GeneratedCodeBodySimulation.alignsWithEmittedFunctionStart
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
        continuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (initialState_eq :
      generated.bodyInitialLoweringState =
        emitted.bodyInitialLoweringState) :
    generated.body = emitted.body ∧
      generated.labelBodyStatements = emitted.bodyStatements ∧
      generated.bodyFinalLoweringState =
        emitted.bodyFinalLoweringState := by
  have body_eq : generated.body = emitted.body :=
    Except.ok.inj
      (generated.bodyEmission.symm.trans emitted.bodyEmission)
  have generatedLowering := generated.bodyLowering
  rw [body_eq, initialState_eq, emitted.bodyLowering] at generatedLowering
  have loweringResult := Except.ok.inj generatedLowering
  exact
    ⟨body_eq, (congrArg Prod.fst loweringResult).symm,
      (congrArg Prod.snd loweringResult).symm⟩

/--
Attach a recursive generated-body simulation to an independently checked
emitted start placement. All Surface C and Clight body identities follow
from deterministic emission and lowering.
-/
def GeneratedFunctionStartPlacement.ofEmittedFunctionStart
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
        continuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail}
    (generated : GeneratedCodeBodySimulation simulation)
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (initialState_eq :
      generated.bodyInitialLoweringState =
        emitted.bodyInitialLoweringState) :
    GeneratedFunctionStartPlacement generated := by
  have alignment :=
    LeanCodegen.EmitC.DeclarationSimulation.GeneratedCodeBodySimulation.alignsWithEmittedFunctionStart
      generated emitted initialState_eq
  exact {
    definition := emitted.definition
    stringTable := emitted.stringTable
    parameters := emitted.parameters
    parameterState := emitted.parameterState
    surfaceOuterBefore := emitted.surfaceOuterBefore
    entryName := emitted.entryName
    entryLabel := emitted.entryLabel
    clightOuterBefore := emitted.clightOuterBefore
    definitionBody := by
      rw [alignment.1]
      exact emitted.definitionBody
    parametersLowering := emitted.parametersLowering
    entryIdentifier := emitted.entryIdentifier
    outerBeforeLowering := by
      rw [initialState_eq]
      exact emitted.outerBeforeLowering
    functionLowering := emitted.functionLowering
    outerLabelsAbsent := emitted.outerLabelsAbsent
  }

/--
A recursively verified `emitCode` body instantiated at the exact
memory reached after the boxed outer prefix. The body-lowering equality is
the only alignment datum needed to attach it to the independent emitted
function placement.
-/
structure RecursiveGeneratedCodeAtStart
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
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) : Type where
  basicInitialLoweringState : ToClight.State
  sourceResult : ExecResult rt
  bodyTail : List Clight.Statement
  recursive :
    RecursiveSimulation.RecursiveBasicBlockSimulation
      resultRelation directContext clightContext
      basicInitialLoweringState functionEntry lowered.function
      continuation entryLocals entryTemps outerMemory
      sourceJoins sourceState code sourceResult bodyTail
  generated :
    GeneratedCodeBodySimulation recursive.simulation
  bodyInitialLoweringState_eq :
    generated.bodyInitialLoweringState =
      emitted.bodyInitialLoweringState

/--
Construct and execute the actual emitted boxed declaration in the honest
dependency order:

1. validate the independent emitted C/Clight placement;
2. construct the post-unpacking memory from the CompCert entry laws;
3. instantiate the recursive impure-LCNF simulation at exactly that memory;
4. identify its generated body with the emitted body by determinism; and
5. execute the complete internal Clight call.
-/
theorem
    EmittedFunctionStartPlacement.internalExecutionConstructedWithCompCertMemoryLaws
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    (boxedEntry :
      RuntimeRefinement.BoxedDeclarationEntry model allocator functionEntry
        directContext baseContext declaration clightContext emitted.definition
        info code identifier clightType lowered.function arguments arrayBlock
        arrayOffset initialMemory entryLocals entryTemps entryMemory)
    (initialized :
      RuntimeRefinement.InitializedBoxedArgumentArray model clightContext
        declaration.params.size arrayBlock arrayOffset values entryMemory)
    (codeSimulation :
      ∀ outerMemory,
        (let generatedLocal :=
          LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
            emitted boxedEntry.emission.requireFunction_eq
            boxedEntry.emission.active boxedEntry.emission.value_eq
            boxedEntry.emission.boxed boxedEntry.emission.emit_eq
            boxedEntry.emission.identifier_eq boxedEntry.emission.ofType_eq
         RuntimeRefinement.GeneratedBoxedArgumentExecutionResources
          directContext model clightContext generatedLocal functionEntry
          lowered.function continuation entryLocals entryTemps arrayBlock
          arrayOffset
          [.label emitted.entryLabel
            (Clight.Statement.sourceSeq emitted.bodyStatements)]
          declaration.params.toList.zipIdx emitted.surfaceOuterBefore
          emitted.parameterState emitted.clightOuterBefore
          emitted.bodyInitialLoweringState entryMemory outerMemory) →
        RecursiveGeneratedCodeAtStart resultRelation directContext
          clightContext functionEntry lowered continuation
          entryLocals entryTemps outerMemory sourceJoins sourceState
          code emitted) :
    ∃ outerMemory,
      ∃ body :
          RecursiveGeneratedCodeAtStart resultRelation directContext
            clightContext functionEntry lowered continuation
            entryLocals entryTemps outerMemory sourceJoins sourceState
            code emitted,
        ∃ traces,
          ClightSemantics.Steps model functionEntry
            (.calling (.internal lowered.function) arguments
              continuation initialMemory)
            traces body.recursive.simulation.targetState := by
  obtain ⟨compatibility, sourceIdentifiersInjective, compCertLaws, emission,
    ⟨functionEntry_eq, entry, arguments_eq⟩, arrayBlockValid⟩ := boxedEntry
  obtain ⟨⟨hcontext, hinfo, hactive, hvalue, hemission⟩, hboxed,
    hidentifier, htype⟩ := emission
  obtain ⟨outerMemory, resources⟩ :=
    LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.existsBoxedExecutionResourcesWithCompCertMemoryLaws
      emitted sourceIdentifiersInjective compCertLaws
      ⟨⟨hcontext, hinfo, hactive, hvalue, hemission⟩, hboxed, hidentifier,
        htype⟩
      entry
      arguments_eq arrayBlockValid initialized
  let body := codeSimulation outerMemory resources
  let placement :=
    LeanCodegen.EmitC.DeclarationSimulation.GeneratedFunctionStartPlacement.ofEmittedFunctionStart
      body.generated emitted body.bodyInitialLoweringState_eq
  have alignment :=
    LeanCodegen.EmitC.DeclarationSimulation.GeneratedCodeBodySimulation.alignsWithEmittedFunctionStart
      body.generated emitted body.bodyInitialLoweringState_eq
  have alignedResources :
      let generatedLocal :=
        LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
          emitted hinfo hactive hvalue hboxed hemission
            hidentifier htype
      RuntimeRefinement.GeneratedBoxedArgumentExecutionResources
        directContext model clightContext generatedLocal functionEntry
        lowered.function continuation entryLocals entryTemps arrayBlock
        arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            body.generated.labelBodyStatements)]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        body.generated.bodyInitialLoweringState entryMemory outerMemory := by
    simpa only [placement,
      LeanCodegen.EmitC.DeclarationSimulation.GeneratedFunctionStartPlacement.ofEmittedFunctionStart,
      alignment.2.1,
      body.bodyInitialLoweringState_eq] using resources
  have functionEntryRelation :
      functionEntry lowered.function arguments initialMemory
        entryLocals entryTemps entryMemory := by
    rw [functionEntry_eq]
    exact entry
  obtain ⟨boxed, _statements_eq⟩ :=
    alignedResources.execution compatibility
      compCertLaws.pointerAddition.toGeneratedPointerAdditionLaws
  let startExecution :=
    GeneratedFunctionStartPrefixExecution.ofBoxedOuter
      (placement := placement) boxed
  obtain ⟨traces, steps⟩ :=
    startExecution.internalFunctionExecution functionEntryRelation
  exact ⟨outerMemory, body, traces, steps⟩

end LeanCodegen.EmitC.DeclarationSimulation
