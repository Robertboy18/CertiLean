/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Locals.Captured

/-!
# Erased jump arguments and preserved reads

The representation of an erased jump argument and the reads that survive jump
assignments. `ErasedJumpRuntimeRefinement` states that the emitted `lean_box(0)` call
preserves the state relation and returns a value related to the erased source value, and
`BufferedTailDeclarationHeadResources.erased` builds the head resources of one buffered
`_tmp_i = lean_box(0)` declaration.

The rest concerns prepared target reads of captured variables. `CapturedLocalRead`
survives changes of temporaries and of lowering state and the `lean_box(0)` call, and
can be relocated to another lowering state. `RemainingFVarReads` aligns the remaining
LCNF arguments with their values; real argument evaluation supplies it, and it is
preserved by stores whose destination is separated from every later source name
(`LaterArgumentNamesSeparated`), by the erased step, and by the separation that
whole-jump readiness provides. `refinedJumpAssignments` is the assignment list fixed by
successful parameter emission.
-/

namespace LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Runtime obligation for the representation of an erased jump
argument. The emitted `lean_box(0)` call preserves the source state relation
and returns a target value related to `RuntimeModel.erased`.
-/
structure ErasedJumpRuntimeRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    extends JumpRuntimeRefinement rt model clightContext where
  NaturalRelation : Nat → model.Value → Prop
  boxErased :
    ∀ {sourceState : rt.State}
      {external : Clight.ExternalFunction}
      {zeroValue resultValue : model.Value}
      {targetMemory callMemory : model.Memory}
      {trace : model.Trace},
      toJumpRuntimeRefinement.StateRelation sourceState targetMemory →
      NamedExternal clightContext "lean_box" external →
      NaturalRelation 0 zeroValue →
      model.externalCall external [zeroValue] targetMemory
        trace resultValue callMemory →
      toJumpRuntimeRefinement.StateRelation sourceState callMemory ∧
        toJumpRuntimeRefinement.ValueRelation rt.erased resultValue

/--
Construct the complete head resources for one erased buffered argument from
the `_tmp_i = lean_box(0)` declaration.

The retained parameter has the impure erased type, so both the call result and
the declared local lower to the Lean-object pointer type. Canonicality of the
returned pointer therefore turns the generated cast into an identity, letting
the runtime relation returned by `boxErased` describe the value stored in the
new local exactly.
-/
noncomputable def BufferedTailDeclarationHeadResources.erased
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {sourceState : rt.State}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {initialLoweringState identifierLoweringState
      addedLoweringState functionLoweringState argumentLoweringState
      middleLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory middleMemory : model.Memory}
    {index : Nat}
    {surfaceType completeType : Surface.CType}
    {surfaceZero : Surface.Expr}
    {declarationType : Clight.CType}
    {identifier : Clight.Ident}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue zeroValue resultValue converted : model.Value}
    {trace : model.Trace}
    {block : model.Block}
    (argumentReady :
      Readiness.TailCallTripleReady
        ((parameter, .erased),
          Direct.boxCall surfaceZero))
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState initialMemory)
    (loweringIdentifiers :
      initialLoweringState.SourceIdentifiersAgree clightContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (typeEmission :
      Direct.ofImpureType parameter.type = .ok surfaceType)
    (lowerDeclarationType :
      ToClight.declarationType clightContext surfaceType
          (some
            (.expression
              (Direct.boxCall surfaceZero))) =
        .ok (completeType, declarationType, .variable))
    (typeTranslation :
      ToClight.ofType clightContext surfaceType =
        .ok declarationType)
    (lowerIdentifier :
      (ToClight.resolveIdentifier clightContext
        ("_tmp_" ++ toString index)).run initialLoweringState =
        .ok (identifier, identifierLoweringState))
    (addLocal :
      (ToClight.addDeclaredLocal {
        sourceName := "_tmp_" ++ toString index
        identifier := identifier
        type := declarationType
        kind := .variable
      }).run identifierLoweringState =
        .ok ((), addedLoweringState))
    (lowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_box" .leanObjectPointer
          Direct.boxParameterTypes)).run addedLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext [surfaceZero]).run
          functionLoweringState =
        .ok (([], clightArguments), argumentLoweringState))
    (lowerResult :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok clightResult)
    (fresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model targetLocals initialTemps
        initialMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model targetLocals initialTemps
        initialMemory clightArguments argumentTypes [zeroValue])
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (zeroRelated :
      refinement.NaturalRelation 0 zeroValue)
    (externalCall :
      model.externalCall external [zeroValue] initialMemory
        trace resultValue callMemory)
    (localLookup :
      targetLocals identifier = some (block, declarationType))
    (cast :
      model.cast resultValue clightResult declarationType
          callMemory =
        some converted)
    (assign :
      model.assign declarationType callMemory block
        model.zeroOffset model.fullBitfield converted middleMemory)
    (readback :
      ClightSemantics.AssignmentReadback model declarationType
        converted)
    (convertedCasted :
      ClightSemantics.CastedValue model declarationType converted)
    (resultCasted :
      ClightSemantics.CastedValue model clightResult resultValue) :
    BufferedTailDeclarationHeadResources
      refinement.toJumpRuntimeRefinement parameter .erased
      initialLoweringState middleLoweringState targetLocals
      initialTemps (initialTemps.set result resultValue)
      initialMemory middleMemory index surfaceType
      (Direct.boxCall surfaceZero)
      rt.erased := by
  have parameterType :
      parameter.type = Lean.Compiler.LCNF.ImpureType.erased :=
    argumentReady
  let binding : ToClight.LocalBinding := {
    sourceName := "_tmp_" ++ toString index
    identifier := identifier
    type := declarationType
    kind := .variable
  }
  have identifierResolution :
      clightContext.identifier ("_tmp_" ++ toString index) =
        some identifier :=
    (ToClight.resolveIdentifier_success lowerIdentifier).1
  have evalLeft :
      ClightSemantics.EvalLValue model targetLocals
        (initialTemps.set result resultValue) callMemory
        (ToClight.localExpr binding)
        block model.zeroOffset model.fullBitfield := by
    simpa [binding, ToClight.localExpr] using
      (ClightSemantics.EvalLValue.local localLookup)
  have headStep :
      LeanCodegen.EmitC.SemanticBridge.GeneratedStatementStep
        model clightContext initialLoweringState middleLoweringState
        targetLocals targetLocals initialTemps
        (initialTemps.set result resultValue)
        initialMemory middleMemory
        (.declare .automatic surfaceType
          ("_tmp_" ++ toString index)
          (some
            (.expression
              (Direct.boxCall surfaceZero)))) := by
    simpa only [Direct.boxCall,
      Direct.runtimeCallWithPrototype] using
      LeanCodegen.EmitC.SemanticBridge.GeneratedStatementStep.externalCallDeclaration
        (model := model)
        (clightContext := clightContext)
        (initialLoweringState := initialLoweringState)
        (identifierLoweringState := identifierLoweringState)
        (addedLoweringState := addedLoweringState)
        (functionLoweringState := functionLoweringState)
        (argumentLoweringState := argumentLoweringState)
        (finalLoweringState := middleLoweringState)
        (targetLocals := targetLocals)
        (targetTemps := initialTemps)
        (targetMemory := initialMemory)
        (callMemory := callMemory)
        (finalMemory := middleMemory)
        (surfaceType := surfaceType)
        (completeType := completeType)
        (declarationName := "_tmp_" ++ toString index)
        (surfaceFunction :=
          Direct.runtimeFunctionWithPrototype
            "lean_box" .leanObjectPointer
            Direct.boxParameterTypes)
        (surfaceArguments := [surfaceZero])
        (surfaceResult := .leanObjectPointer)
        (declarationType := declarationType)
        (identifier := identifier)
        (clightFunction := clightFunction)
        (clightArguments := clightArguments)
        (clightResult := clightResult)
        (result := result)
        (argumentTypes := argumentTypes)
        (convention := convention)
        (external := external)
        (functionValue := functionValue)
        (resultValue := resultValue)
        (converted := converted)
        (argumentValues := [zeroValue])
        (trace := trace)
        (block := block)
        (offset := model.zeroOffset)
        (bitfield := model.fullBitfield)
        (by simp [Surface.CType.leanObjectPointer])
        lowerDeclarationType lowerIdentifier addLocal
        lowerFunction lowerArguments lowerResult fresh classify
        evalFunction evalArguments findFunction externalCall
        evalLeft cast assign
  let generatedLocal :=
    LeanCodegen.EmitC.SemanticBridge.GeneratedLocalBindingCertificate.ofDeclarationLowering
      lowerDeclarationType identifierResolution typeTranslation
      headStep.lowering
  have generatedBinding_eq :
      generatedLocal.binding = binding := by
    rfl
  have surfaceType_eq :
      surfaceType = .leanObjectPointer := by
    have emitted := typeEmission
    rw [parameterType] at emitted
    have erasedEmission :
        Direct.ofImpureType Lean.Compiler.LCNF.ImpureType.erased =
          .ok .leanObjectPointer := by
      rfl
    rw [erasedEmission] at emitted
    exact (Except.ok.inj emitted).symm
  have declarationType_eq :
      declarationType = clightResult := by
    have translated := typeTranslation
    rw [surfaceType_eq, lowerResult] at translated
    exact (Except.ok.inj translated).symm
  have converted_eq :
      converted = resultValue := by
    have castSame := cast
    rw [declarationType_eq] at castSame
    exact Option.some.inj
      (castSame.symm.trans (resultCasted.cast callMemory))
  have boxedRelation :=
    refinement.boxErased relation externalName zeroRelated externalCall
  have convertedRelated :
      refinement.toJumpRuntimeRefinement.ValueRelation
        rt.erased converted := by
    simpa [converted_eq] using boxedRelation.2
  have valueCertificate :
      LeanCodegen.EmitC.SemanticBridge.GeneratedLocalValueCertificate
        model generatedLocal targetLocals middleMemory converted :=
    have generatedLookup :
        targetLocals generatedLocal.binding.identifier =
          some (block, generatedLocal.binding.type) := by
      rw [generatedBinding_eq]
      simpa [binding] using localLookup
    have generatedAssignment :
        model.assign generatedLocal.binding.type callMemory block
          model.zeroOffset model.fullBitfield converted middleMemory := by
      rw [generatedBinding_eq]
      simpa [binding] using assign
    have generatedReadback :
        ClightSemantics.AssignmentReadback model
          generatedLocal.binding.type converted := by
      rw [generatedBinding_eq]
      change
        ClightSemantics.AssignmentReadback model declarationType
          converted
      exact readback
    have generatedCast :
        model.cast converted generatedLocal.binding.type
            generatedLocal.binding.type middleMemory =
          some converted := by
      rw [generatedBinding_eq]
      simpa [binding] using convertedCasted.cast middleMemory
    LeanCodegen.EmitC.SemanticBridge.GeneratedLocalValueCertificate.ofAssignment
      generatedLocal generatedLookup generatedAssignment
      generatedReadback generatedCast
  have temporaryRead :
      BufferedTemporaryRead refinement.toJumpRuntimeRefinement
        middleLoweringState targetLocals
        (initialTemps.set result resultValue) middleMemory index
        surfaceType rt.erased :=
    BufferedTemporaryRead.ofGeneratedLocalValueCertificate
      (leanType := parameter.type)
      generatedLocal valueCertificate convertedRelated typeEmission
  exact {
    argumentReady := argumentReady
    typeEmission := typeEmission
    step := headStep
    read := temporaryRead
    preservesEarlier := by
      intro earlierIndex earlierSurfaceType earlierSourceValue
        earlierIndex_lt earlierRead
      have afterCall :
          BufferedTemporaryRead refinement.toJumpRuntimeRefinement
            initialLoweringState targetLocals
            (initialTemps.set result resultValue) callMemory
            earlierIndex earlierSurfaceType earlierSourceValue :=
        earlierRead.preservedByBoxErased boundary
          externalName externalCall
      have afterStore :
          BufferedTemporaryRead refinement.toJumpRuntimeRefinement
            initialLoweringState targetLocals
            (initialTemps.set result resultValue) middleMemory
            earlierIndex earlierSurfaceType earlierSourceValue :=
        afterCall.preservedByResolvedAssignment boundary
          (tailTemporaryName_ne (Nat.ne_of_gt earlierIndex_lt))
          loweringIdentifiers identifierResolution localBlocksInjective
          localLookup assign
      exact afterStore.rebaseLoweringState
        (fun resolved =>
          ToClight.lowerStatement_preservesLocal clightContext
            (.declare .automatic surfaceType
              ("_tmp_" ++ toString index)
              (some
                (.expression
                  (Direct.boxCall surfaceZero))))
            initialLoweringState headStep.clightStatement
            middleLoweringState _ _ headStep.lowering resolved)
  }

/--
The `lean_box(0)` call preserves one prepared stack-local read and
the result temporary may be added independently of that local.
-/
def CapturedLocalRead.preservedByBoxErased
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : rt.Value}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {external : Clight.ExternalFunction}
    {zeroValue resultValue : model.Value}
    {trace : model.Trace}
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (externalCall :
      model.externalCall external [zeroValue] memory
        trace resultValue memory')
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory argumentId sourceValue) :
    CapturedLocalRead refinement directContext loweringState
      targetLocals targetTemps' memory' argumentId sourceValue := by
  exact {
    sourceName := read.sourceName
    sourceSurfaceType := read.sourceSurfaceType
    sourceBinding := read.sourceBinding
    readBlock := read.readBlock
    targetValue := read.targetValue
    argumentEmission := read.argumentEmission
    sourceBindingLookup := read.sourceBindingLookup
    sourceTypeTranslation := read.sourceTypeTranslation
    sourceKind := read.sourceKind
    sourceLocalLookup := read.sourceLocalLookup
    valueRelated := read.valueRelated
    targetObjectCasted := read.targetObjectCasted
    evaluation := by
      have readEvaluation := read.evaluation
      have sourceLocalLookup := read.sourceLocalLookup
      generalize hreadType : read.sourceBinding.type = readType at sourceLocalLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            sourceLocalLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact .lvalue
          (.local sourceLocalLookup)
          (boundary.boxErasedPreservesDereference
            externalName externalCall
            (ClightSemantics.EvalExpr.local_variable_dereference
              sourceLocalLookup readEvaluation))
  }

/--
The target-side read prepared for one LCNF argument with source value `sourceValue`: nothing
(`Unit`) for an erased argument, and the `CapturedLocalRead` of the variable for a variable argument
`.fvar argumentId`.
-/
def CapturedArgumentRead
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (sourceValue : rt.Value) :
    Lean.Compiler.LCNF.Arg .impure → Type
  | .erased =>
      Unit
  | .fvar argumentId =>
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory argumentId sourceValue

/--
Prepared target reads for every variable argument in two structurally aligned
LCNF argument/value lists.
-/
def RemainingFVarReads
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    List (Lean.Compiler.LCNF.Arg .impure) →
      List rt.Value → Type
  | [], [] =>
      Unit
  | argument :: arguments, sourceValue :: sourceValues =>
      CapturedArgumentRead refinement directContext loweringState
          targetLocals targetTemps memory sourceValue argument ×
        RemainingFVarReads refinement directContext loweringState
          targetLocals targetTemps memory arguments sourceValues
  | _, _ =>
      Empty

/--
Actual LCNF argument evaluation and the function-entry correspondence ensure
that the target local reads required by progressive argument execution exist.
-/
theorem evalArgsRemainingFVarReadsNonempty
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {sourceState : rt.State}
    (boundary :
      JumpCapturedReadBoundary refinement directContext loweringState
        targetLocals targetTemps memory sourceState)
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    (evaluation :
      EvalArgs rt sourceState arguments sourceValues) :
    Nonempty
      (RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory arguments sourceValues) := by
  induction evaluation with
  | nil =>
      exact ⟨()⟩
  | cons head tail induction =>
      rcases induction with ⟨tailReads⟩
      cases head with
      | erased =>
          exact ⟨(), tailReads⟩
      | fvar read =>
          exact ⟨boundary.capture read, tailReads⟩

/--
Choose the exact prepared reads whose existence follows from real argument
evaluation and the function-entry correspondence.
-/
noncomputable def evalArgsRemainingFVarReads
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {sourceState : rt.State}
    (boundary :
      JumpCapturedReadBoundary refinement directContext loweringState
        targetLocals targetTemps memory sourceState)
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    (evaluation :
      EvalArgs rt sourceState arguments sourceValues) :
    RemainingFVarReads refinement directContext loweringState
      targetLocals targetTemps memory arguments sourceValues :=
  Classical.choice
    (evalArgsRemainingFVarReadsNonempty boundary evaluation)

/-- Expose the prepared current read for a captured-variable head argument. -/
def RemainingFVarReads.fvarHead
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (reads :
      RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory
        (.fvar argumentId :: arguments)
        (sourceValue :: sourceValues)) :
    CapturedLocalRead refinement directContext loweringState
      targetLocals targetTemps memory argumentId sourceValue :=
  reads.1

/-- Drop the aligned argument/value head from a prepared-read certificate. -/
def RemainingFVarReads.tail
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argument : Lean.Compiler.LCNF.Arg .impure}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (reads :
      RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory
        (argument :: arguments) (sourceValue :: sourceValues)) :
    RemainingFVarReads refinement directContext loweringState
      targetLocals targetTemps memory arguments sourceValues :=
  reads.2

/--
Prepared source-local reads can be reused after lowering changes temporary or
string-bookkeeping state while leaving the local-binding list unchanged.
-/
def CapturedLocalRead.rebaseLoweringState
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : rt.Value}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (read :
      CapturedLocalRead refinement directContext initialLoweringState
        targetLocals targetTemps memory argumentId sourceValue) :
    CapturedLocalRead refinement directContext finalLoweringState
      targetLocals targetTemps memory argumentId sourceValue where
  sourceName := read.sourceName
  sourceSurfaceType := read.sourceSurfaceType
  sourceBinding := read.sourceBinding
  readBlock := read.readBlock
  targetValue := read.targetValue
  argumentEmission := read.argumentEmission
  sourceBindingLookup := by
    simpa only [localsEqual] using read.sourceBindingLookup
  sourceTypeTranslation := read.sourceTypeTranslation
  sourceKind := read.sourceKind
  sourceLocalLookup := read.sourceLocalLookup
  valueRelated := read.valueRelated
  targetObjectCasted := read.targetObjectCasted
  evaluation := read.evaluation

/--
Prepared source-local reads can also be reused when lowering extends the local
stack, provided the exact old lookup remains resolvable in the final state.
-/
def CapturedLocalRead.rebaseLoweringStatePreserving
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : rt.Value}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (read :
      CapturedLocalRead refinement directContext initialLoweringState
        targetLocals targetTemps memory argumentId sourceValue) :
    CapturedLocalRead refinement directContext finalLoweringState
      targetLocals targetTemps memory argumentId sourceValue where
  sourceName := read.sourceName
  sourceSurfaceType := read.sourceSurfaceType
  sourceBinding := read.sourceBinding
  readBlock := read.readBlock
  targetValue := read.targetValue
  argumentEmission := read.argumentEmission
  sourceBindingLookup := preserves read.sourceBindingLookup
  sourceTypeTranslation := read.sourceTypeTranslation
  sourceKind := read.sourceKind
  sourceLocalLookup := read.sourceLocalLookup
  valueRelated := read.valueRelated
  targetObjectCasted := read.targetObjectCasted
  evaluation := read.evaluation

/--
Relocate one prepared captured read to another lowering state once the exact
generated-local binding used by that read is known to resolve there.

Unlike `rebaseLoweringStatePreserving`, this theorem asks only for the single
lookup needed by the read.  That is the appropriate boundary for transfers to
an enclosing generated label, where unrelated inner-block locals disappear.
-/
def CapturedLocalRead.relocateLoweringState
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext initialLoweringState
        targetLocals targetTemps memory argumentId sourceValue)
    (finalLookup :
      ToClight.findLocal? read.sourceName finalLoweringState.locals =
        some read.sourceBinding) :
    CapturedLocalRead refinement directContext finalLoweringState
      targetLocals targetTemps memory argumentId sourceValue where
  sourceName := read.sourceName
  sourceSurfaceType := read.sourceSurfaceType
  sourceBinding := read.sourceBinding
  readBlock := read.readBlock
  targetValue := read.targetValue
  argumentEmission := read.argumentEmission
  sourceBindingLookup := finalLookup
  sourceTypeTranslation := read.sourceTypeTranslation
  sourceKind := read.sourceKind
  sourceLocalLookup := read.sourceLocalLookup
  valueRelated := read.valueRelated
  targetObjectCasted := read.targetObjectCasted
  evaluation := read.evaluation

/-- Transport every aligned prepared read across an unchanged local list. -/
noncomputable def RemainingFVarReads.rebaseLoweringState
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (reads :
      RemainingFVarReads refinement directContext initialLoweringState
        targetLocals targetTemps memory arguments sourceValues) :
    RemainingFVarReads refinement directContext finalLoweringState
      targetLocals targetTemps memory arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil =>
          exact ()
      | cons =>
          nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil =>
          nomatch reads
      | cons sourceValue sourceValues =>
          change
            CapturedArgumentRead refinement directContext
                initialLoweringState targetLocals targetTemps memory
                sourceValue argument ×
              RemainingFVarReads refinement directContext
                initialLoweringState targetLocals targetTemps memory
                arguments sourceValues at reads
          change
            CapturedArgumentRead refinement directContext
                finalLoweringState targetLocals targetTemps memory
                sourceValue argument ×
              RemainingFVarReads refinement directContext
                finalLoweringState targetLocals targetTemps memory
                arguments sourceValues
          refine ⟨?_, inductionHypothesis reads.2⟩
          cases argument with
          | erased =>
              exact ()
          | fvar argumentId =>
              exact
                CapturedLocalRead.rebaseLoweringState
                  localsEqual reads.1
          | type type impossible =>
              cases impossible

/--
Generated-name separation between one assignment destination and every
captured variable still waiting in an argument list.
-/
def LaterArgumentNamesSeparated
    (directContext : Direct.Context)
    (destinationName : String)
    (arguments : List (Lean.Compiler.LCNF.Arg .impure)) : Prop :=
  ∀ {argumentId sourceName sourceSurfaceType},
    Lean.Compiler.LCNF.Arg.fvar argumentId ∈ arguments →
    directContext.local argumentId =
      .ok (.local sourceName sourceSurfaceType) →
    destinationName ≠ sourceName

/--
One generated store preserves all prepared captured-variable reads when its
exact generated destination name is separated from every remaining source
name.
-/
noncomputable def RemainingFVarReads.preservedByDistinctAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    {destinationName : String}
    {loweringState : ToClight.State}
    {destinationBinding : ToClight.LocalBinding}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    {assignedValue : model.Value}
    (namesSeparated :
      LaterArgumentNamesSeparated directContext destinationName
        arguments)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (reads :
      RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory arguments sourceValues) :
    RemainingFVarReads refinement directContext loweringState
      targetLocals targetTemps memory' arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil =>
          exact ()
      | cons =>
          nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil =>
          nomatch reads
      | cons sourceValue sourceValues =>
          change
            CapturedArgumentRead refinement directContext loweringState
                targetLocals targetTemps memory sourceValue argument ×
              RemainingFVarReads refinement directContext loweringState
                targetLocals targetTemps memory arguments sourceValues
              at reads
          change
            CapturedArgumentRead refinement directContext loweringState
                targetLocals targetTemps memory' sourceValue argument ×
              RemainingFVarReads refinement directContext loweringState
                targetLocals targetTemps memory' arguments sourceValues
          refine ⟨?_, inductionHypothesis
            (fun membership argumentEmission =>
              namesSeparated (by simp [membership])
                argumentEmission)
            reads.2⟩
          cases argument with
          | erased =>
              exact ()
          | fvar argumentId =>
              change
                CapturedLocalRead refinement directContext loweringState
                    targetLocals targetTemps memory argumentId sourceValue ×
                  RemainingFVarReads refinement directContext loweringState
                    targetLocals targetTemps memory arguments sourceValues
                at reads
              change
                CapturedLocalRead refinement directContext loweringState
                    targetLocals targetTemps memory' argumentId sourceValue
              exact {
                sourceName := reads.1.sourceName
                sourceSurfaceType := reads.1.sourceSurfaceType
                sourceBinding := reads.1.sourceBinding
                readBlock := reads.1.readBlock
                targetValue := reads.1.targetValue
                argumentEmission := reads.1.argumentEmission
                sourceBindingLookup := reads.1.sourceBindingLookup
                sourceTypeTranslation := reads.1.sourceTypeTranslation
                sourceKind := reads.1.sourceKind
                sourceLocalLookup := reads.1.sourceLocalLookup
                valueRelated := reads.1.valueRelated
                targetObjectCasted := reads.1.targetObjectCasted
                evaluation :=
                  preserveFVarReadByDistinctAssignment boundary
                    (namesSeparated (by simp)
                      reads.1.argumentEmission)
                    loweringIdentifiers destinationBindingLookup
                    reads.1.sourceBindingLookup reads.1.sourceKind
                    localBlocksInjective destinationLocalLookup
                    reads.1.sourceLocalLookup assignment
                    reads.1.evaluation
              }
          | type type impossible =>
              cases impossible

/--
The ordinary join-jump store obtains the local separation premise from the
stronger whole-jump readiness certificate.
-/
noncomputable def RemainingFVarReads.preservedByAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    {loweringState : ToClight.State}
    {destinationBinding : ToClight.LocalBinding}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    {assignedValue : model.Value}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) arguments)
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok
          (.local destinationName destinationSurfaceType))
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (reads :
      RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory arguments sourceValues) :
    RemainingFVarReads refinement directContext loweringState
      targetLocals targetTemps memory' arguments sourceValues :=
  reads.preservedByDistinctAssignment boundary
    (fun membership argumentEmission =>
      stable.parameter_fvar_emitted_names_ne membership
        parameterEmission argumentEmission)
    loweringIdentifiers destinationBindingLookup localBlocksInjective
    destinationLocalLookup assignment

/--
The `lean_box(0)` call preserves every prepared captured-variable
read, even though it updates memory and installs a fresh result temporary.
-/
noncomputable def RemainingFVarReads.preservedByBoxErased
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {external : Clight.ExternalFunction}
    {zeroValue resultValue : model.Value}
    {trace : model.Trace}
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (externalCall :
      model.externalCall external [zeroValue] memory
        trace resultValue memory')
    (reads :
      RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory arguments sourceValues) :
    RemainingFVarReads refinement directContext loweringState
      targetLocals targetTemps' memory' arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil =>
          exact ()
      | cons =>
          nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil =>
          nomatch reads
      | cons sourceValue sourceValues =>
          change
            CapturedArgumentRead refinement directContext loweringState
                targetLocals targetTemps memory sourceValue argument ×
              RemainingFVarReads refinement directContext loweringState
                targetLocals targetTemps memory arguments sourceValues
              at reads
          change
            CapturedArgumentRead refinement directContext loweringState
                targetLocals targetTemps' memory' sourceValue argument ×
              RemainingFVarReads refinement directContext loweringState
                targetLocals targetTemps' memory' arguments sourceValues
          refine ⟨?_, inductionHypothesis reads.2⟩
          cases argument with
          | erased =>
              exact ()
          | fvar argumentId =>
              exact
                CapturedLocalRead.preservedByBoxErased boundary
                  externalName externalCall reads.1
          | type type impossible =>
              cases impossible

/--
The complete generated erased-argument step preserves all later captured
reads: first across `lean_box(0)`, then across the parameter store.
-/
noncomputable def RemainingFVarReads.preservedByErasedDistinctAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    {destinationName : String}
    {loweringState : ToClight.State}
    {destinationBinding : ToClight.LocalBinding}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {memory callMemory memory' : model.Memory}
    {external : Clight.ExternalFunction}
    {zeroValue resultValue assignedValue : model.Value}
    {trace : model.Trace}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    (namesSeparated :
      LaterArgumentNamesSeparated directContext destinationName
        arguments)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (externalCall :
      model.externalCall external [zeroValue] memory
        trace resultValue callMemory)
    (assignment :
      model.assign assignedType callMemory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (reads :
      RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory arguments sourceValues) :
    RemainingFVarReads refinement directContext loweringState
      targetLocals targetTemps' memory' arguments sourceValues :=
  let afterCall :=
    reads.preservedByBoxErased boundary externalName externalCall
  afterCall.preservedByDistinctAssignment boundary namesSeparated
    loweringIdentifiers destinationBindingLookup
    localBlocksInjective destinationLocalLookup assignment

/--
The ordinary join-jump erased step obtains exact local separation from its
whole-jump readiness certificate.
-/
noncomputable def RemainingFVarReads.preservedByErasedAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    {loweringState : ToClight.State}
    {destinationBinding : ToClight.LocalBinding}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {memory callMemory memory' : model.Memory}
    {external : Clight.ExternalFunction}
    {zeroValue resultValue assignedValue : model.Value}
    {trace : model.Trace}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) (.erased :: arguments))
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok
          (.local destinationName destinationSurfaceType))
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (externalCall :
      model.externalCall external [zeroValue] memory
        trace resultValue callMemory)
    (assignment :
      model.assign assignedType callMemory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (reads :
      RemainingFVarReads refinement directContext loweringState
        targetLocals targetTemps memory arguments sourceValues) :
    RemainingFVarReads refinement directContext loweringState
      targetLocals targetTemps' memory' arguments sourceValues :=
  reads.preservedByErasedDistinctAssignment boundary
    (fun membership argumentEmission =>
      stable.arguments_tail.parameter_fvar_emitted_names_ne membership
        parameterEmission argumentEmission)
    loweringIdentifiers destinationBindingLookup localBlocksInjective
    destinationLocalLookup externalName externalCall assignment

/-- The exact assignment list determined by successful parameter emission. -/
def refinedJumpAssignments
    (parameters : List (Lean.Compiler.LCNF.Param .impure))
    (surfaceValues : List Surface.Expr) : List Surface.Statement :=
  (parameters.zip surfaceValues).map fun assignment =>
    Surface.Statement.assign
      (match Direct.parameterExpression assignment.1 with
      | .ok expression => expression
      | .error _ => assignment.2)
      assignment.2

universe u

end LeanCodegen.EmitC.RuntimeRefinement

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas (`eq_<n>`) of the definition below. -/
attribute [local simp] LeanCodegen.EmitC.RuntimeRefinement.refinedJumpAssignments
