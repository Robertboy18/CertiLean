/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Entry.Args

/-!
# Execution of boxed function entry

End-to-end executions of a generated boxed function from its Clight internal-call state.
The first theorem derives the boxed-argument execution resources from the pointer and
`function_entry1` laws of the pinned CompCert 3.18 audit, with every assignment memory
constructed from the emitted prefix.
`GeneratedBoxedArgumentExecutionResources.execution` then runs the complete declaration
prefix, and `emittedFunctionPrefix` plugs it into the
generated-function prefix with the singleton `_args` parameter.

The `emittedInternalFunctionExecution` family carries the emitted function through every
argument declaration and the selected join prefix to the target state of the verified
impure-LCNF body, starting from execution resources (memory-side resources give them by
`GeneratedBoxedArgumentMemoryResources.emittedExecutionResources`), store-only resources (under
either form of `BoxedArgumentMemoryLaws`), or from the audited CompCert memory laws alone; the entry relation, the entry and the single
`_args` pointer come as one `BoxedArgumentEntry`, and the CompCert memory laws as one
`CompCertV318BoxedEntryLaws`. The module ends with `lowerTagEquality`, the
checked lowering of a tag expression compared with a constructor-index literal.
-/

namespace LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Boxed-argument execution with all generated assignment memories
constructed from the exact emitted/checked prefix and pinned CompCert entry
laws. The caller supplies only the incoming array validity and contents.
-/
theorem emittedExecutionResourcesConstructedWithCompCertMemoryLaws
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
    {target : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        clightContext basicInitialLoweringState functionEntry
        lowered.function bodyContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState target.value sourceResult
        bodyTail}
    {generated :
      SemanticBridge.GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      SemanticBridge.GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {callMemory entryMemory : model.Memory}
    {arguments : List model.Value}
    {allocator : ClightSemantics.LocalAllocator model}
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (compCertLaws :
      CompCertV318BoxedEntryLaws model clightContext allocator)
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType)
    (entry :
      ClightSemantics.FunctionEntry1 model allocator lowered.function
        arguments callMemory entryLocals entryTemps entryMemory)
    (arguments_eq :
      arguments =
        [model.pointerValue arrayBlock arrayOffset])
    (arrayBlockValid :
      model.validBlock callMemory arrayBlock)
    (initialized :
      InitializedBoxedArgumentArray model clightContext
        declaration.params.size arrayBlock arrayOffset values entryMemory) :
    let generatedLocal :=
      placement.boxedParameterLocalBindingCertificate
        emission.requireFunction_eq emission.active emission.value_eq
        emission.boxed emission.emit_eq emission.identifier_eq
        emission.ofType_eq
    ∃ outerMemory,
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry lowered.function
        continuation entryLocals entryTemps arrayBlock arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.codeInitialState entryMemory outerMemory := by
  obtain ⟨⟨hcontext, hinfo, hactive, hvalue, hemission⟩, hboxed,
    hidentifier, htype⟩ := emission
  let generatedLocal :=
    placement.boxedParameterLocalBindingCertificate
      hinfo hactive hvalue hboxed hemission hidentifier htype
  have outerEmission :
      Direct.boxedArgumentDeclarations directContext declaration =
        .ok placement.surfaceOuterBefore :=
    (placement.boxedOuterEmission
      hcontext hinfo hactive hvalue hboxed hemission).1
  have lowering :
      SemanticBridge.BoxedArgumentListLowering directContext clightContext
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.codeInitialState :=
    SemanticBridge.boxedArgumentDeclarations_lowering
      outerEmission placement.outerBeforeLowering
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
      (placement.boxedParameter
        hinfo hactive hvalue hboxed hemission hidentifier htype).2
  have storeLowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.codeInitialState :=
    SemanticBridge.BoxedArgumentListStoreLowering.ofLowering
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
      placement.boxedFunctionParameters
        hinfo hactive hvalue hboxed hemission hidentifier htype
  have bindingTypeEq :
      generatedLocal.binding.type =
        .pointer
          (ToClight.pointerType clightContext.leanObjectType)
          Clight.noAttr := by
    simpa [ToClight.pointerType] using
      (boxedArgumentsBindingType (generatedLocal := generatedLocal))
  have members :
      SemanticBridge.BoxedArgumentDestinationMembers generatedLocal.binding
        lowered.function.variables
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.clightOuterBefore :=
    placement.boxedDestinationMembersInFunction storeLowering
  have suffixNonempty :
      ∀ statements : List Clight.Statement,
        Clight.Statement.sourceSeq
          (statements ++
            [.label placement.entryLabel
              (Clight.Statement.sourceSeq
                (placement.clightCodeBefore ++
                  .label label
                      (Clight.Statement.sourceSeq
                        generated.labelBodyStatements) ::
                    placement.clightCodeAfter))]) ≠ .skip := by
    intro statements
    exact
      Clight.Statement.sourceSeq_append_label_ne_skip statements
        placement.entryLabel
        (Clight.Statement.sourceSeq
          (placement.clightCodeBefore ++
            .label label
                (Clight.Statement.sourceSeq
                  generated.labelBodyStatements) ::
              placement.clightCodeAfter))
  exact
    GeneratedBoxedArgumentDestinationLocals.existsExecutionResourcesOfSingletonFunctionEntry
      sourceIdentifiersInjective generatedArgumentIdentifier
      compCertLaws.pointerMemory compCertLaws.entryLocalBlocksInjective
      compCertLaws.entryPointerLocalStoresAvailable
      compCertLaws.entryPreexistingBlockDistinctFromLocals entry parametersEq
      bindingTypeEq arguments_eq storeLowering members arrayBlockValid
      initialized
      (fun _entry member => by
        simpa using List.snd_lt_of_mem_zipIdx member)
      suffixNonempty

/--
The recursive resources execute the exact complete generated declaration
prefix. The result also identifies the internal statement list retained by
`BoxedArgumentListExecution` with the checked lowering index.
-/
theorem GeneratedBoxedArgumentExecutionResources.execution
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {clightSuffix : List Clight.Statement}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialLoweringState finalLoweringState : ToClight.State}
    {clightStatements : List Clight.Statement}
    {initialMemory finalMemory : model.Memory}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (pointerLaws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (resources :
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry function continuation
        locals temps arrayBlock arrayOffset clightSuffix
        entries surfaceStatements initialLoweringState clightStatements
        finalLoweringState initialMemory finalMemory) :
    ∃ execution :
        SemanticBridge.BoxedArgumentListExecution directContext model
          clightContext initialLoweringState finalLoweringState
          functionEntry function continuation locals temps
          initialMemory finalMemory entries surfaceStatements clightSuffix,
      execution.statementPrefix.clightStatements = clightStatements := by
  induction resources with
  | nil loweringState memory =>
      let execution :=
        SemanticBridge.BoxedArgumentListExecution.nil directContext
          clightContext loweringState functionEntry function continuation
          locals temps memory clightSuffix
      exact ⟨execution, rfl⟩
  | @cons entry entries surfaceStatement surfaceStatements
      initialLoweringState middleLoweringState finalLoweringState
      tailClightStatements initialMemory middleMemory finalMemory
      destinationIdentifier destinationBlock indexExpression elementType
      rightValue head argumentCertificate destinationLookup
      elementDereference castedValue assignment tail tailNonempty
      inductionHypothesis =>
      obtain ⟨tailExecution, tailStatementsEq⟩ :=
        inductionHypothesis
      have executionTailNonempty :
          Clight.Statement.sourceSeq
            (tailExecution.statementPrefix.clightStatements ++
              clightSuffix) ≠ .skip := by
        simpa [tailStatementsEq] using tailNonempty
      let execution :=
        consGeneratedParameterStore compatibility pointerLaws
          tailExecution head argumentCertificate destinationLookup
          elementDereference castedValue assignment executionTailNonempty
      refine ⟨execution, ?_⟩
      change
        (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)) ::
          tailExecution.statementPrefix.clightStatements) =
        (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)) ::
          tailClightStatements)
      rw [tailStatementsEq]

/--
The complete recursive boxed-argument resource certificate plugged into the
generated-function prefix of the emitter. The generated local is the
actual singleton `_args` parameter, the entries are exactly the declaration's
indexed parameters, and the outer statement list comes from the successful
real `emitFunctionDefinition` call.
-/
theorem GeneratedBoxedArgumentExecutionResources.emittedFunctionPrefix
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
    {target : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        clightContext basicInitialLoweringState functionEntry
        lowered.function bodyContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState target.value sourceResult
        bodyTail}
    {generated :
      SemanticBridge.GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      SemanticBridge.GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory outerMemory : model.Memory}
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {clightStatements : List Clight.Statement}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (pointerLaws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType)
    (resources :
      let generatedLocal :=
        placement.boxedParameterLocalBindingCertificate
          emission.requireFunction_eq emission.active emission.value_eq
          emission.boxed emission.emit_eq emission.identifier_eq
          emission.ofType_eq
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry lowered.function
        continuation entryLocals entryTemps arrayBlock arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState clightStatements
        placement.codeInitialState entryMemory outerMemory)
    (code :
      SemanticBridge.StatementPrefixExecution model clightContext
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
    ∃ execution :
        SemanticBridge.GeneratedFunctionPrefixExecution placement
          continuation entryLocals entryTemps entryMemory,
      execution.outer.clightStatements = clightStatements := by
  obtain ⟨⟨hcontext, hinfo, hactive, hvalue, hemission⟩, hboxed,
    hidentifier, htype⟩ := emission
  let generatedLocal :=
    placement.boxedParameterLocalBindingCertificate
      hinfo hactive hvalue hboxed hemission hidentifier htype
  have resources' :
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry lowered.function
        continuation entryLocals entryTemps arrayBlock arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState clightStatements
        placement.codeInitialState entryMemory outerMemory :=
    resources
  obtain ⟨boxed, statements_eq⟩ :=
    resources'.execution compatibility pointerLaws
  refine
    ⟨SemanticBridge.GeneratedFunctionPrefixExecution.ofEmittedBoxedFunction
        hcontext hinfo hactive hvalue hboxed hemission
        boxed.statementPrefix code bodyContinuation_eq,
      ?_⟩
  exact statements_eq

/--
The real emitted boxed function executes from its Clight internal-call state,
through every generated argument declaration and the selected join prefix,
to the target state of the recursively verified impure-LCNF basic block.
-/
theorem GeneratedBoxedArgumentExecutionResources.emittedInternalFunctionExecution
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
    {target : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        clightContext basicInitialLoweringState functionEntry
        lowered.function bodyContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState target.value sourceResult
        bodyTail}
    {generated :
      SemanticBridge.GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      SemanticBridge.GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory outerMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {clightStatements : List Clight.Statement}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (pointerLaws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType)
    (resources :
      let generatedLocal :=
        placement.boxedParameterLocalBindingCertificate
          emission.requireFunction_eq emission.active emission.value_eq
          emission.boxed emission.emit_eq emission.identifier_eq
          emission.ofType_eq
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry lowered.function
        continuation entryLocals entryTemps arrayBlock arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState clightStatements
        placement.codeInitialState entryMemory outerMemory)
    (code :
      SemanticBridge.StatementPrefixExecution model clightContext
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
          placement.clightCodeAfter continuation)
    (entry :
      functionEntry lowered.function arguments initialMemory
        entryLocals entryTemps entryMemory) :
    ∃ execution :
        SemanticBridge.GeneratedFunctionPrefixExecution placement
          continuation entryLocals entryTemps entryMemory,
      execution.outer.clightStatements = clightStatements ∧
        ∃ traces,
          ClightSemantics.Steps model functionEntry
            (.calling (.internal lowered.function) arguments
              continuation initialMemory)
            traces simulation.targetState := by
  obtain ⟨execution, statements_eq⟩ :=
    GeneratedBoxedArgumentExecutionResources.emittedFunctionPrefix
      compatibility pointerLaws emission resources code bodyContinuation_eq
  obtain ⟨traces, targetExecution⟩ :=
    execution.internalFunctionExecution entry
  exact
    ⟨execution, statements_eq, traces, targetExecution⟩

/--
End-to-end execution from the store-only boxed-argument resources, the
actual CompCert `function_entry1` relation and either form of
`BoxedArgumentMemoryLaws`. This form derives the `_args` stack value once from
the incoming singleton pointer and preserves it through the complete generated
unpack prefix before entering the verified LCNF body. With the pinned CompCert
3.18 boxed-entry laws `laws`, `pointerLaws` is
`laws.pointerAddition.toGeneratedPointerAdditionLaws` and `memoryLaws` is
`.pointer laws.pointerMemory laws.entryLocalBlocksInjective`.
-/
theorem GeneratedBoxedArgumentStoreResources.emittedInternalFunctionExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        clightContext basicInitialLoweringState functionEntry
        lowered.function bodyContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState target.value sourceResult
        bodyTail}
    {generated :
      SemanticBridge.GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      SemanticBridge.GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory outerMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (pointerLaws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (memoryLaws :
      BoxedArgumentMemoryLaws model allocator entryLocals clightType
        (model.pointerValue arrayBlock arrayOffset))
    (entered :
      BoxedArgumentEntry model allocator functionEntry lowered.function
        arguments arrayBlock arrayOffset initialMemory entryLocals entryTemps
        entryMemory)
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType)
    (storeResources :
      let generatedLocal :=
        placement.boxedParameterLocalBindingCertificate
          emission.requireFunction_eq emission.active emission.value_eq
          emission.boxed emission.emit_eq emission.identifier_eq
          emission.ofType_eq
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal entryLocals arrayBlock arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.clightOuterBefore entryMemory outerMemory)
    (code :
      SemanticBridge.StatementPrefixExecution model clightContext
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
    ∃ execution :
        SemanticBridge.GeneratedFunctionPrefixExecution placement
          continuation entryLocals entryTemps entryMemory,
      execution.outer.clightStatements = placement.clightOuterBefore ∧
        ∃ traces,
          ClightSemantics.Steps model functionEntry
            (.calling (.internal lowered.function) arguments
              continuation initialMemory)
            traces simulation.targetState := by
  have resources :=
    GeneratedBoxedArgumentStoreResources.emittedExecutionResources
      (continuation := continuation)
      sourceIdentifiersInjective memoryLaws emission
      entered.entry entered.arguments_eq storeResources
  have functionEntryRelation :
      functionEntry lowered.function arguments initialMemory
        entryLocals entryTemps entryMemory := by
    rw [entered.functionEntry_eq]
    exact entered.entry
  exact
    GeneratedBoxedArgumentExecutionResources.emittedInternalFunctionExecution
      compatibility pointerLaws emission resources code bodyContinuation_eq
      functionEntryRelation

/--
End-to-end internal-call execution with every memory state for the generated
boxed-argument assignments constructed from the initialized incoming array and
the pinned CompCert 3.18 entry/store laws. The verified body continuation is
required only at the post-unpacking memory actually produced by those laws.
-/
theorem emittedInternalFunctionExecutionConstructedWithCompCertMemoryLaws
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        clightContext basicInitialLoweringState functionEntry
        lowered.function bodyContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState target.value sourceResult
        bodyTail}
    {generated :
      SemanticBridge.GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      SemanticBridge.GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory initialMemory : model.Memory}
    {arguments : List model.Value}
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (compCertLaws :
      CompCertV318BoxedEntryLaws model clightContext allocator)
    (entered :
      BoxedArgumentEntry model allocator functionEntry lowered.function
        arguments arrayBlock arrayOffset initialMemory entryLocals entryTemps
        entryMemory)
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType)
    (arrayBlockValid :
      model.validBlock initialMemory arrayBlock)
    (initialized :
      InitializedBoxedArgumentArray model clightContext
        declaration.params.size arrayBlock arrayOffset values entryMemory)
    (code :
      ∀ outerMemory,
        (let generatedLocal :=
          placement.boxedParameterLocalBindingCertificate
            emission.requireFunction_eq emission.active emission.value_eq
            emission.boxed emission.emit_eq emission.identifier_eq
            emission.ofType_eq
         GeneratedBoxedArgumentExecutionResources directContext model
          clightContext generatedLocal functionEntry lowered.function
          continuation entryLocals entryTemps arrayBlock arrayOffset
          [.label placement.entryLabel
            (Clight.Statement.sourceSeq
              (placement.clightCodeBefore ++
                .label label
                    (Clight.Statement.sourceSeq
                      generated.labelBodyStatements) ::
                  placement.clightCodeAfter))]
          declaration.params.toList.zipIdx placement.surfaceOuterBefore
          placement.parameterState placement.clightOuterBefore
          placement.codeInitialState entryMemory outerMemory) →
        SemanticBridge.StatementPrefixExecution model clightContext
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
    ∃ execution :
        SemanticBridge.GeneratedFunctionPrefixExecution placement
          continuation entryLocals entryTemps entryMemory,
      execution.outer.clightStatements = placement.clightOuterBefore ∧
        ∃ traces,
          ClightSemantics.Steps model functionEntry
            (.calling (.internal lowered.function) arguments
              continuation initialMemory)
            traces simulation.targetState := by
  obtain ⟨outerMemory, resources⟩ :=
    emittedExecutionResourcesConstructedWithCompCertMemoryLaws
      (functionEntry := functionEntry)
      (continuation := continuation)
      sourceIdentifiersInjective compCertLaws
      emission entered.entry entered.arguments_eq arrayBlockValid initialized
  have functionEntryRelation :
      functionEntry lowered.function arguments initialMemory
        entryLocals entryTemps entryMemory := by
    rw [entered.functionEntry_eq]
    exact entered.entry
  exact
    GeneratedBoxedArgumentExecutionResources.emittedInternalFunctionExecution
      compatibility
      compCertLaws.pointerAddition.toGeneratedPointerAdditionLaws
      emission resources (code outerMemory resources) bodyContinuation_eq
      functionEntryRelation

/--
Checked lowering composes an already-lowered tag expression with
the emitted constructor-index literal and the equality result type. Integer
literal lowering contributes no setup statements, so the complete condition
has exactly the tag prelude and finishes in the same lowering state.
-/
theorem lowerTagEquality
    {context : ToClight.Context}
    {initialState tagState : ToClight.State}
    {surfaceTag surfaceLiteral : Surface.Expr}
    {tagResult : ToClight.LoweredExpr}
    {clightLiteral : Clight.Expr}
    {conditionType : Clight.CType}
    (htag :
      (ToClight.lowerExpr context surfaceTag).run initialState =
        .ok (tagResult, tagState))
    (hliteral :
      (ToClight.lowerExpr context surfaceLiteral).run tagState =
        .ok
          ({ setup := [], value := clightLiteral },
            tagState))
    (htype :
      ToClight.ofType context (.int .signed) =
        .ok conditionType) :
    (ToClight.lowerExpr context
      (.binary .equal surfaceTag surfaceLiteral
        (.int .signed))).run initialState =
      .ok
        ({ setup := tagResult.setup
           value :=
            .binary .equal tagResult.value clightLiteral
              conditionType },
          tagState) := by
  rw [ToClight.lowerExpr]
  simp only [ToClight.ofBinaryOperation]
  rw [StateT.run_bind, htag]
  change
    (do
      let right' ← ToClight.lowerExpr context surfaceLiteral
      let resultType ←
        ToClight.ofType context (.int .signed)
      pure ({
        setup := tagResult.setup ++ right'.setup
        value :=
          .binary .equal tagResult.value right'.value
            resultType
      } : ToClight.LoweredExpr)).run tagState = _
  rw [StateT.run_bind, hliteral]
  rw [htype]
  simp [Bind.bind, Pure.pure, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift]
  unfold Except.bind
  dsimp
  unfold StateT.bind StateT.lift StateT.pure StateT.run
  dsimp [Except.bind, Except.pure]
  simp [Bind.bind, Pure.pure, Except.bind, Except.pure]

universe u

end LeanCodegen.EmitC.RuntimeRefinement
