/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Jump.Progress

/-!
# The buffered self-tail call

The self-tail path taken when overwrite detection finds that a direct parameter copy
would clobber a value a later argument still reads: each changed argument is first saved
in a `_tmp_i` temporary, and the temporaries are then copied into the parameters before
the jump to `_start`. `BufferedTailDeclarationExecution` and
`BufferedTailDeclarationStatementResources` give the checked execution of the
temporary-declaration pass (captured variables, and erased arguments through
`lean_box(0)`), including preservation of earlier temporaries and the final prepared
reads. `BufferedTailCopyExecution`, `BufferedTailCopyHeadResources` and
`BufferedTailCopyStatementResources` do the same for the copy pass, and both recover the
`filterMapM` certificates.

`tailCallPrefix_eq_buffered_of_overwrite` identifies the buffered prefix,
`bufferedTailCallPrefixResources` and its variants join the two passes, and
`selfTailCallBufferedFromExecution` through
`selfTailCallBufferedFromValidatedImpureDeclaration` compose the whole simulation, the
last directly from a validated impure declaration. The module ends with projections of
`RefinedJumpAssignmentExecution`.
-/

namespace LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Recursive checked execution of the exact temporary-declaration pass used by
the buffered self-tail branch.
-/
inductive BufferedTailDeclarationExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) :
    List ConstructorCorrespondence.IndexedTailCallTriple →
      ToClight.State → ToClight.State →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.TempEnvironment model →
      ClightSemantics.TempEnvironment model →
      model.Memory → model.Memory →
      List Surface.Statement → Type where
  | done
      (loweringState : ToClight.State)
      (locals : ClightSemantics.LocalEnvironment model)
      (temps : ClightSemantics.TempEnvironment model)
      (memory : model.Memory) :
      BufferedTailDeclarationExecution model clightContext
        [] loweringState loweringState locals locals temps temps
        memory memory []
  | skip
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {argument : Lean.Compiler.LCNF.Arg .impure}
      {surfaceArgument : Surface.Expr}
      {index : Nat}
      {triples :
        List ConstructorCorrespondence.IndexedTailCallTriple}
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory finalMemory : model.Memory}
      {surfaceStatements : List Surface.Statement}
      (same :
        Direct.parameterEqualsArgument parameter argument = true)
      (tail :
        BufferedTailDeclarationExecution model clightContext
          triples initialLoweringState finalLoweringState
          initialLocals finalLocals initialTemps finalTemps
          initialMemory finalMemory surfaceStatements) :
      BufferedTailDeclarationExecution model clightContext
        ((((parameter, argument), surfaceArgument), index) :: triples)
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements
  | declaration
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {argument : Lean.Compiler.LCNF.Arg .impure}
      {surfaceArgument : Surface.Expr}
      {index : Nat}
      {surfaceType : Surface.CType}
      {triples :
        List ConstructorCorrespondence.IndexedTailCallTriple}
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialLocals middleLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps middleTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatements : List Surface.Statement}
      (changed :
        Direct.parameterEqualsArgument parameter argument = false)
      (typeEmission :
        Direct.ofImpureType parameter.type = .ok surfaceType)
      (head :
        LeanCodegen.EmitC.SemanticBridge.GeneratedStatementStep
          model clightContext initialLoweringState middleLoweringState
          initialLocals middleLocals initialTemps middleTemps
          initialMemory middleMemory
          (.declare .automatic surfaceType
            ("_tmp_" ++ toString index)
            (some (.expression surfaceArgument))))
      (tail :
        BufferedTailDeclarationExecution model clightContext
          triples middleLoweringState finalLoweringState
          middleLocals finalLocals middleTemps finalTemps
          middleMemory finalMemory surfaceStatements) :
      BufferedTailDeclarationExecution model clightContext
        ((((parameter, argument), surfaceArgument), index) :: triples)
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory
        (.declare .automatic surfaceType
            ("_tmp_" ++ toString index)
            (some (.expression surfaceArgument)) ::
          surfaceStatements)

/-- Recover the declaration `filterMapM` certificate. -/
noncomputable def BufferedTailDeclarationExecution.toFilterMap
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (execution :
      BufferedTailDeclarationExecution model clightContext triples
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements) :
    LeanCodegen.EmitC.SemanticBridge.FilterMapGeneratedStatementResources
      model clightContext
      ConstructorCorrespondence.emitTailDeclaration triples
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory surfaceStatements := by
  induction execution with
  | done loweringState locals temps memory =>
      exact .nil loweringState locals temps memory
  | skip same tail inductionHypothesis =>
      exact
        .skip
          (ConstructorCorrespondence.emitTailDeclaration_same same)
          inductionHypothesis
  | declaration changed typeEmission head tail inductionHypothesis =>
      exact
        .statement
          (ConstructorCorrespondence.emitTailDeclaration_changed
            changed typeEmission)
          head inductionHypothesis

/--
Recursive resources for the buffered declaration pass, indexed by the
unindexed triples and the starting `zipIdx` position. Each changed
entry carries the exact generated declaration step and the readable temporary
that step establishes. The head also preserves every temporary whose index is
smaller than the current index.
-/
noncomputable def BufferedTailDeclarationStatementResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext) :
    (triples : List ConstructorCorrespondence.TailCallTriple) →
      (readiness : Readiness.TailCallTriplesReady triples) →
      (startIndex : Nat) →
      (sourceValues : List rt.Value) →
      (initialLoweringState finalLoweringState : ToClight.State) →
      (targetLocals : ClightSemantics.LocalEnvironment model) →
      (initialTemps finalTemps :
        ClightSemantics.TempEnvironment model) →
      (initialMemory finalMemory : model.Memory) →
      (surfaceStatements : List Surface.Statement) →
      Type
  | [], _readiness, _startIndex, [], initialLoweringState, finalLoweringState,
      _targetLocals, initialTemps, finalTemps, initialMemory, finalMemory,
      surfaceStatements =>
      PSigma fun _loweringEq :
          initialLoweringState = finalLoweringState =>
        PSigma fun _tempsEq : initialTemps = finalTemps =>
          PSigma fun _memoryEq : initialMemory = finalMemory =>
            PSigma fun _statementsEq : surfaceStatements = [] =>
              Unit
  | ((parameter, argument), surfaceArgument) :: triples, readiness, startIndex,
      sourceValue :: sourceValues, initialLoweringState,
      finalLoweringState, targetLocals, initialTemps, finalTemps,
      initialMemory, finalMemory, surfaceStatements =>
      if _same :
          Direct.parameterEqualsArgument parameter argument = true then
          BufferedTailDeclarationStatementResources refinement triples
            readiness.tail
            (startIndex + 1) sourceValues initialLoweringState
            finalLoweringState targetLocals initialTemps finalTemps
            initialMemory finalMemory surfaceStatements
      else
        PSigma fun surfaceType : Surface.CType =>
          PSigma fun middleLoweringState : ToClight.State =>
            PSigma fun middleTemps :
                ClightSemantics.TempEnvironment model =>
              PSigma fun middleMemory : model.Memory =>
                PSigma fun _head :
                    BufferedTailDeclarationHeadResources refinement
                      parameter argument initialLoweringState middleLoweringState
                      targetLocals initialTemps middleTemps initialMemory
                      middleMemory startIndex surfaceType surfaceArgument
                      sourceValue =>
                  PSigma fun tailStatements : List Surface.Statement =>
                    PSigma fun _statementsEq :
                        surfaceStatements =
                          (.declare .automatic surfaceType
                              ("_tmp_" ++ toString startIndex)
                              (some (.expression surfaceArgument)) ::
                            tailStatements) =>
                      BufferedTailDeclarationStatementResources refinement
                        triples readiness.tail (startIndex + 1) sourceValues
                        middleLoweringState finalLoweringState targetLocals
                        middleTemps finalTemps middleMemory finalMemory
                        tailStatements
  | [], _readiness, _startIndex, _ :: _, _initialLoweringState,
      _finalLoweringState, _targetLocals, _initialTemps, _finalTemps,
      _initialMemory, _finalMemory, _surfaceStatements =>
      Empty
  | _ :: _, _readiness, _startIndex, [], _initialLoweringState,
      _finalLoweringState, _targetLocals, _initialTemps, _finalTemps,
      _initialMemory, _finalMemory, _surfaceStatements =>
      Empty

/--
Turn the structurally recursive declaration resources into the exact checked
execution of the `triples.zipIdx startIndex` declaration pass.
-/
noncomputable def BufferedTailDeclarationStatementResources.toExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {readiness : Readiness.TailCallTriplesReady triples}
    {startIndex : Nat}
    {sourceValues : List rt.Value}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      BufferedTailDeclarationStatementResources refinement triples
        readiness startIndex sourceValues initialLoweringState
        finalLoweringState
        targetLocals initialTemps finalTemps initialMemory finalMemory
        surfaceStatements) :
    BufferedTailDeclarationExecution model clightContext
      (triples.zipIdx startIndex)
      initialLoweringState finalLoweringState targetLocals targetLocals
      initialTemps finalTemps initialMemory finalMemory
      surfaceStatements := by
  induction triples generalizing startIndex sourceValues
      initialLoweringState finalLoweringState initialTemps finalTemps
      initialMemory finalMemory surfaceStatements with
  | nil =>
      cases sourceValues with
      | nil =>
          simp only [BufferedTailDeclarationStatementResources] at resources
          rcases resources with
            ⟨loweringEq, tempsEq, memoryEq, statementsEq, ⟨⟩⟩
          subst finalLoweringState
          subst finalTemps
          subst finalMemory
          subst surfaceStatements
          exact
            .done initialLoweringState targetLocals initialTemps
              initialMemory
      | cons =>
          nomatch resources
  | cons triple triples inductionHypothesis =>
      rcases triple with
        ⟨⟨parameter, argument⟩, surfaceArgument⟩
      cases sourceValues with
      | nil =>
          nomatch resources
      | cons sourceValue sourceValues =>
          cases same :
              Direct.parameterEqualsArgument parameter argument with
          | true =>
              simp only [BufferedTailDeclarationStatementResources, same]
                at resources
              exact .skip same (inductionHypothesis resources)
          | false =>
              simp only [BufferedTailDeclarationStatementResources, same]
                at resources
              rcases resources with
                ⟨surfaceType, middleLoweringState, middleTemps,
                  middleMemory, head, tailStatements, statementsEq,
                  tailResources⟩
              subst surfaceStatements
              exact
                .declaration same head.typeEmission head.step
                  (inductionHypothesis tailResources)

/--
Every declaration in the recursive suffix preserves a buffered temporary
whose index is smaller than the suffix's starting index.
-/
noncomputable def
    BufferedTailDeclarationStatementResources.preserveEarlier
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {readiness : Readiness.TailCallTriplesReady triples}
    {startIndex : Nat}
    {sourceValues : List rt.Value}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      BufferedTailDeclarationStatementResources refinement triples
        readiness startIndex sourceValues initialLoweringState
        finalLoweringState
        targetLocals initialTemps finalTemps initialMemory finalMemory
        surfaceStatements)
    {earlierIndex : Nat}
    {earlierSurfaceType : Surface.CType}
    {earlierSourceValue : rt.Value}
    (earlierIndex_lt : earlierIndex < startIndex)
    (read :
      BufferedTemporaryRead refinement initialLoweringState targetLocals
        initialTemps initialMemory earlierIndex earlierSurfaceType
        earlierSourceValue) :
    BufferedTemporaryRead refinement finalLoweringState targetLocals
      finalTemps finalMemory earlierIndex earlierSurfaceType
      earlierSourceValue := by
  induction triples generalizing startIndex sourceValues
      initialLoweringState finalLoweringState initialTemps finalTemps
      initialMemory finalMemory surfaceStatements with
  | nil =>
      cases sourceValues with
      | nil =>
          simp only [BufferedTailDeclarationStatementResources] at resources
          rcases resources with
            ⟨loweringEq, tempsEq, memoryEq, statementsEq, ⟨⟩⟩
          subst finalLoweringState
          subst finalTemps
          subst finalMemory
          exact read
      | cons =>
          nomatch resources
  | cons triple triples inductionHypothesis =>
      rcases triple with
        ⟨⟨parameter, argument⟩, surfaceArgument⟩
      cases sourceValues with
      | nil =>
          nomatch resources
      | cons sourceValue sourceValues =>
          cases same :
              Direct.parameterEqualsArgument parameter argument with
          | true =>
              simp only [BufferedTailDeclarationStatementResources, same]
                at resources
              exact
                inductionHypothesis resources
                  (Nat.lt_trans earlierIndex_lt
                    (Nat.lt_succ_self startIndex))
                  read
          | false =>
              simp only [BufferedTailDeclarationStatementResources, same]
                at resources
              rcases resources with
                ⟨surfaceType, middleLoweringState, middleTemps,
                  middleMemory, head, tailStatements, statementsEq,
                  tailResources⟩
              exact
                inductionHypothesis tailResources
                  (Nat.lt_trans earlierIndex_lt
                    (Nat.lt_succ_self startIndex))
                  (head.preservesEarlier earlierIndex_lt read)

/--
Derive the final prepared reads directly from the declaration resources.
Later declarations preserve each earlier head because their `zipIdx`
positions strictly increase.
-/
noncomputable def BufferedTailDeclarationStatementResources.reads
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {readiness : Readiness.TailCallTriplesReady triples}
    {startIndex : Nat}
    {sourceValues : List rt.Value}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      BufferedTailDeclarationStatementResources refinement triples
        readiness startIndex sourceValues initialLoweringState
        finalLoweringState
        targetLocals initialTemps finalTemps initialMemory finalMemory
        surfaceStatements) :
    BufferedTemporaryReads refinement finalLoweringState targetLocals
      finalTemps finalMemory (triples.zipIdx startIndex) sourceValues := by
  induction triples generalizing startIndex sourceValues
      initialLoweringState finalLoweringState initialTemps finalTemps
      initialMemory finalMemory surfaceStatements with
  | nil =>
      cases sourceValues with
      | nil =>
          simp only [BufferedTailDeclarationStatementResources] at resources
          rcases resources with
            ⟨loweringEq, tempsEq, memoryEq, statementsEq, ⟨⟩⟩
          exact BufferedTemporaryReads.done
      | cons =>
          nomatch resources
  | cons triple triples inductionHypothesis =>
      rcases triple with
        ⟨⟨parameter, argument⟩, surfaceArgument⟩
      cases sourceValues with
      | nil =>
          nomatch resources
      | cons sourceValue sourceValues =>
          cases same :
              Direct.parameterEqualsArgument parameter argument with
          | true =>
              simp only [BufferedTailDeclarationStatementResources, same]
                at resources
              exact
                BufferedTemporaryReads.skip same
                  (inductionHypothesis resources)
          | false =>
              simp only [BufferedTailDeclarationStatementResources, same]
                at resources
              rcases resources with
                ⟨surfaceType, middleLoweringState, middleTemps,
                  middleMemory, head, tailStatements, statementsEq,
                  tailResources⟩
              have finalHead :
                  BufferedTemporaryRead refinement finalLoweringState
                    targetLocals finalTemps finalMemory startIndex
                    surfaceType sourceValue :=
                tailResources.preserveEarlier
                  (Nat.lt_succ_self startIndex) head.read
              exact
                BufferedTemporaryReads.changed same head.typeEmission
                  finalHead (inductionHypothesis tailResources)

/--
Recursive checked execution of the exact temporary-copy pass used by the
buffered self-tail branch.
-/
inductive BufferedTailCopyExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) :
    List ConstructorCorrespondence.IndexedTailCallTriple →
      ToClight.State → ToClight.State →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.TempEnvironment model →
      ClightSemantics.TempEnvironment model →
      model.Memory → model.Memory →
      List Surface.Statement → Type where
  | done
      (loweringState : ToClight.State)
      (locals : ClightSemantics.LocalEnvironment model)
      (temps : ClightSemantics.TempEnvironment model)
      (memory : model.Memory) :
      BufferedTailCopyExecution model clightContext
        [] loweringState loweringState locals locals temps temps
        memory memory []
  | skip
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {argument : Lean.Compiler.LCNF.Arg .impure}
      {surfaceArgument : Surface.Expr}
      {index : Nat}
      {triples :
        List ConstructorCorrespondence.IndexedTailCallTriple}
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory finalMemory : model.Memory}
      {surfaceStatements : List Surface.Statement}
      (same :
        Direct.parameterEqualsArgument parameter argument = true)
      (tail :
        BufferedTailCopyExecution model clightContext triples
          initialLoweringState finalLoweringState
          initialLocals finalLocals initialTemps finalTemps
          initialMemory finalMemory surfaceStatements) :
      BufferedTailCopyExecution model clightContext
        ((((parameter, argument), surfaceArgument), index) :: triples)
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements
  | copy
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {argument : Lean.Compiler.LCNF.Arg .impure}
      {surfaceArgument surfaceParameter : Surface.Expr}
      {index : Nat}
      {surfaceType : Surface.CType}
      {triples :
        List ConstructorCorrespondence.IndexedTailCallTriple}
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialLocals middleLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps middleTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatements : List Surface.Statement}
      (changed :
        Direct.parameterEqualsArgument parameter argument = false)
      (typeEmission :
        Direct.ofImpureType parameter.type = .ok surfaceType)
      (parameterEmission :
        Direct.parameterExpression parameter = .ok surfaceParameter)
      (head :
        LeanCodegen.EmitC.SemanticBridge.GeneratedStatementStep
          model clightContext initialLoweringState middleLoweringState
          initialLocals middleLocals initialTemps middleTemps
          initialMemory middleMemory
          (.assign surfaceParameter
            (.local ("_tmp_" ++ toString index) surfaceType)))
      (tail :
        BufferedTailCopyExecution model clightContext triples
          middleLoweringState finalLoweringState
          middleLocals finalLocals middleTemps finalTemps
          middleMemory finalMemory surfaceStatements) :
      BufferedTailCopyExecution model clightContext
        ((((parameter, argument), surfaceArgument), index) :: triples)
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory
        (.assign surfaceParameter
            (.local ("_tmp_" ++ toString index) surfaceType) ::
          surfaceStatements)

/--
Construct one changed buffered copy directly from the prepared `_tmp_i` read
and concrete destination store.
-/
def BufferedTailCopyExecution.fromTemporary
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {argument : Lean.Compiler.LCNF.Arg .impure}
    {surfaceArgument : Surface.Expr}
    {sourceValue : rt.Value}
    {index : Nat}
    {surfaceType destinationSurfaceType : Surface.CType}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {loweringState finalLoweringState : ToClight.State}
    {targetLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    {destinationName : String}
    {destinationBinding : ToClight.LocalBinding}
    {converted : model.Value}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (changed :
      Direct.parameterEqualsArgument parameter argument = false)
    (typeEmission :
      Direct.ofImpureType parameter.type = .ok surfaceType)
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType))
    (read :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps initialMemory index surfaceType sourceValue)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (destinationKind :
      destinationBinding.kind = .variable)
    (evalLeft :
      ClightSemantics.EvalLValue model targetLocals targetTemps
        initialMemory (ToClight.localExpr destinationBinding)
        block offset bitfield)
    (cast :
      model.cast read.targetValue
          (ToClight.decayArray
            (ToClight.localExpr read.binding)).typeOf
          (ToClight.localExpr destinationBinding).typeOf
          initialMemory =
        some converted)
    (assign :
      model.assign
          (ToClight.localExpr destinationBinding).typeOf
          initialMemory block offset bitfield converted middleMemory)
    (tail :
      BufferedTailCopyExecution model clightContext triples
        loweringState finalLoweringState
        targetLocals finalLocals targetTemps finalTemps
        middleMemory finalMemory surfaceStatements) :
    BufferedTailCopyExecution model clightContext
      ((((parameter, argument), surfaceArgument), index) :: triples)
      loweringState finalLoweringState
      targetLocals finalLocals targetTemps finalTemps
      initialMemory finalMemory
      (.assign
          (.local destinationName destinationSurfaceType)
          (.local ("_tmp_" ++ toString index) surfaceType) ::
        surfaceStatements) :=
  .copy changed typeEmission parameterEmission
    (read.tailCopyStep destinationBindingLookup destinationKind
      evalLeft cast assign)
    tail

/--
Concrete destination-side resources for one retained buffered copy. The
source expression and source value are fixed by the prepared temporary read.
-/
structure BufferedTailCopyHeadResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (parameter : Lean.Compiler.LCNF.Param .impure)
    (initialMemory : model.Memory)
    (index : Nat)
    (surfaceType : Surface.CType)
    (sourceValue : rt.Value)
    (read :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps initialMemory index surfaceType sourceValue) where
  destinationName : String
  destinationSurfaceType : Surface.CType
  destinationBinding : ToClight.LocalBinding
  converted : model.Value
  block : model.Block
  offset : model.Offset
  bitfield : model.Bitfield
  middleMemory : model.Memory
  parameterEmission :
    Direct.parameterExpression parameter =
      .ok (.local destinationName destinationSurfaceType)
  destinationBindingLookup :
    ToClight.findLocal? destinationName loweringState.locals =
      some destinationBinding
  destinationKind :
    destinationBinding.kind = .variable
  destinationLocalLookup :
    targetLocals destinationBinding.identifier =
      some (block, destinationBinding.type)
  evalLeft :
    ClightSemantics.EvalLValue model targetLocals targetTemps
      initialMemory (ToClight.localExpr destinationBinding)
      block offset bitfield
  cast :
    model.cast read.targetValue
        (ToClight.decayArray
          (ToClight.localExpr read.binding)).typeOf
        (ToClight.localExpr destinationBinding).typeOf
        initialMemory =
      some converted
  assign :
    model.assign
        (ToClight.localExpr destinationBinding).typeOf
        initialMemory block offset bitfield converted middleMemory

/--
Recursive resources for the buffered copy pass. The changed branch records
one concrete head store and requires the suffix resources at exactly the
memory and prepared-read invariant produced by that store.
-/
noncomputable def BufferedTailCopyStatementResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective) :
    (triples :
      List ConstructorCorrespondence.IndexedTailCallTriple) →
      (sourceValues : List rt.Value) →
      (initialMemory finalMemory : model.Memory) →
      (surfaceStatements : List Surface.Statement) →
      BufferedTemporaryReads refinement loweringState targetLocals
        targetTemps initialMemory triples sourceValues →
      Type
  | [], [], initialMemory, finalMemory, surfaceStatements, _reads =>
      PSigma fun _memoryEq : initialMemory = finalMemory =>
        PSigma fun _statementsEq : surfaceStatements = [] =>
          Unit
  | ((((parameter, argument), _surfaceArgument), index) :: triples),
      sourceValue :: sourceValues, initialMemory, finalMemory,
      surfaceStatements, reads =>
      if same :
          Direct.parameterEqualsArgument parameter argument = true then
          BufferedTailCopyStatementResources refinement boundary
            loweringState targetLocals targetTemps loweringIdentifiers
            localBlocksInjective triples sourceValues
            initialMemory finalMemory surfaceStatements reads.tail
      else
          let changed :
              Direct.parameterEqualsArgument parameter argument =
                false := by
            cases equality :
                Direct.parameterEqualsArgument parameter argument <;>
              simp_all
          let entry := reads.changedEntry changed
          PSigma fun head :
              BufferedTailCopyHeadResources refinement loweringState
                targetLocals targetTemps parameter initialMemory index
                entry.surfaceType sourceValue entry.read =>
            PSigma fun tailStatements : List Surface.Statement =>
              PSigma fun _statementsEq :
                  surfaceStatements =
                    (.assign
                        (.local head.destinationName
                          head.destinationSurfaceType)
                        (.local ("_tmp_" ++ toString index)
                          entry.surfaceType) ::
                      tailStatements) =>
                BufferedTailCopyStatementResources refinement boundary
                  loweringState targetLocals targetTemps
                  loweringIdentifiers localBlocksInjective
                  triples sourceValues head.middleMemory finalMemory
                  tailStatements
                  (reads.tail.preservedByParameterAssignment boundary
                    head.parameterEmission loweringIdentifiers
                    head.destinationBindingLookup localBlocksInjective
                    head.destinationLocalLookup head.assign)
  | [], _ :: _, _initialMemory, _finalMemory, _surfaceStatements,
      reads =>
      nomatch reads
  | _ :: _, [], _initialMemory, _finalMemory, _surfaceStatements,
      reads =>
      nomatch reads

/--
Turn the structurally recursive copy resources into the
copy execution.
-/
noncomputable def BufferedTailCopyStatementResources.toExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {boundary :
      JumpLocalMemoryBoundary model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext}
    {localBlocksInjective :
      targetLocals.BlocksInjective}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {sourceValues : List rt.Value}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    {reads :
      BufferedTemporaryReads refinement loweringState targetLocals
        targetTemps initialMemory triples sourceValues}
    (resources :
      BufferedTailCopyStatementResources refinement boundary
        loweringState targetLocals targetTemps loweringIdentifiers
        localBlocksInjective triples sourceValues
        initialMemory finalMemory surfaceStatements reads) :
    BufferedTailCopyExecution model clightContext triples
      loweringState loweringState targetLocals targetLocals
      targetTemps targetTemps initialMemory finalMemory
      surfaceStatements := by
  induction triples generalizing sourceValues initialMemory finalMemory
      surfaceStatements with
  | nil =>
      cases sourceValues with
      | nil =>
          simp only [BufferedTailCopyStatementResources] at resources
          rcases resources with
            ⟨memoryEq, statementsEq, ⟨⟩⟩
          subst finalMemory
          subst surfaceStatements
          exact .done loweringState targetLocals targetTemps initialMemory
      | cons =>
          nomatch reads
  | cons triple triples inductionHypothesis =>
      rcases triple with
        ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
      cases sourceValues with
      | nil =>
          nomatch reads
      | cons sourceValue sourceValues =>
          cases changed :
              Direct.parameterEqualsArgument parameter argument with
          | true =>
              simp only [BufferedTailCopyStatementResources, changed]
                at resources
              exact .skip changed (inductionHypothesis resources)
          | false =>
              simp only [BufferedTailCopyStatementResources, changed]
                at resources
              let entry := reads.changedEntry changed
              rcases resources with
                ⟨head, tailStatements, statementsEq, tailResources⟩
              subst surfaceStatements
              exact .fromTemporary changed entry.typeEmission
                head.parameterEmission entry.read
                head.destinationBindingLookup head.destinationKind
                head.evalLeft head.cast head.assign
                (inductionHypothesis tailResources)

/-- Recover the copy `filterMapM` certificate. -/
noncomputable def BufferedTailCopyExecution.toFilterMap
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (execution :
      BufferedTailCopyExecution model clightContext triples
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements) :
    LeanCodegen.EmitC.SemanticBridge.FilterMapGeneratedStatementResources
      model clightContext ConstructorCorrespondence.emitTailCopy triples
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory surfaceStatements := by
  induction execution with
  | done loweringState locals temps memory =>
      exact .nil loweringState locals temps memory
  | skip same tail inductionHypothesis =>
      exact
        .skip
          (ConstructorCorrespondence.emitTailCopy_same same)
          inductionHypothesis
  | copy changed typeEmission parameterEmission head tail
      inductionHypothesis =>
      exact
        .statement
          (ConstructorCorrespondence.emitTailCopy_changed
            changed typeEmission parameterEmission)
          head inductionHypothesis

/--
When overwrite detection selected the buffered branch, deterministic
`filterMapM` results identify its declaration list, copy list, and scoped
prefix exactly.
-/
theorem tailCallPrefix_eq_buffered_of_overwrite
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {triples :
      List ConstructorCorrespondence.TailCallTriple}
    {assignments prefixStatements declarations copies :
      List Surface.Statement}
    (prefixEmission :
      LeanCodegen.EmitC.SemanticBridge.TailCallPrefixEmission
        parameters arguments triples assignments prefixStatements)
    (hoverwrite :
      Direct.overwritesLaterParameter parameters arguments = true)
    (declarationEmission :
      triples.zipIdx.filterMapM
          ConstructorCorrespondence.emitTailDeclaration =
        .ok declarations)
    (copyEmission :
      triples.zipIdx.filterMapM
          ConstructorCorrespondence.emitTailCopy =
        .ok copies) :
    prefixStatements = [.block (declarations ++ copies)] := by
  cases prefixEmission with
  | direct directOverwrite =>
      rw [hoverwrite] at directOverwrite
      contradiction
  | buffered emittedDeclarations emittedCopies bufferedOverwrite
      emittedDeclarationEmission emittedCopyEmission =>
      have declarationsEq :
          emittedDeclarations = declarations := by
        rw [declarationEmission] at emittedDeclarationEmission
        injection emittedDeclarationEmission with equality
        exact equality.symm
      have copiesEq :
          emittedCopies = copies := by
        rw [copyEmission] at emittedCopyEmission
        injection emittedCopyEmission with equality
        exact equality.symm
      subst emittedDeclarations
      subst emittedCopies
      rfl

/--
Join the exact declaration and copy recursions into the scoped buffered
prefix stored by a tail-call decomposition.
-/
noncomputable def bufferedTailCallPrefixResources
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {tailStatements : List Surface.Statement}
    (tailCall :
      LeanCodegen.EmitC.SemanticBridge.TailCallEmission
        directContext declaration tailStatements)
    {declarations copies : List Surface.Statement}
    {initialLoweringState declarationFinalLoweringState
      bodyFinalLoweringState : ToClight.State}
    {initialLocals declarationFinalLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps declarationFinalTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory declarationFinalMemory finalMemory : model.Memory}
    (declarationExecution :
      BufferedTailDeclarationExecution model clightContext
        tailCall.triples.zipIdx
        initialLoweringState declarationFinalLoweringState
        initialLocals declarationFinalLocals
        initialTemps declarationFinalTemps
        initialMemory declarationFinalMemory declarations)
    (copyExecution :
      BufferedTailCopyExecution model clightContext
        tailCall.triples.zipIdx
        declarationFinalLoweringState bodyFinalLoweringState
        declarationFinalLocals finalLocals
        declarationFinalTemps finalTemps
        declarationFinalMemory finalMemory copies)
    (hoverwrite :
      Direct.overwritesLaterParameter
          tailCall.parameters tailCall.arguments =
        true)
    (nonempty : declarations ++ copies ≠ []) :
    LeanCodegen.EmitC.SemanticBridge.FilteredTailCallPrefixExecutionResources
      model clightContext tailCall.prefixStatements
      tailCall.prefixEmission
      initialLoweringState
      { bodyFinalLoweringState with
        locals := initialLoweringState.locals }
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory := by
  let declarationResources := declarationExecution.toFilterMap
  let copyResources := copyExecution.toFilterMap
  have prefixEq :
      tailCall.prefixStatements =
        [.block (declarations ++ copies)] :=
    tailCallPrefix_eq_buffered_of_overwrite
      tailCall.prefixEmission hoverwrite
      declarationResources.emission copyResources.emission
  let bufferedResources :
      LeanCodegen.EmitC.SemanticBridge.FilteredTailCallPrefixExecutionResources
        model clightContext
        (parameters := tailCall.parameters)
        (arguments := tailCall.arguments)
        (triples := tailCall.triples)
        (assignments := tailCall.assignments)
        [.block (declarations ++ copies)]
        (LeanCodegen.EmitC.SemanticBridge.TailCallPrefixEmission.buffered
          declarations copies hoverwrite
          declarationResources.emission copyResources.emission)
        initialLoweringState
        { bodyFinalLoweringState with
          locals := initialLoweringState.locals }
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory :=
    .buffered declarations copies hoverwrite
      declarationResources copyResources nonempty
  have allBufferedProofs :
      ∀ prefixEmission :
          LeanCodegen.EmitC.SemanticBridge.TailCallPrefixEmission
            tailCall.parameters tailCall.arguments tailCall.triples
            tailCall.assignments [.block (declarations ++ copies)],
        LeanCodegen.EmitC.SemanticBridge.FilteredTailCallPrefixExecutionResources
          model clightContext [.block (declarations ++ copies)]
          prefixEmission initialLoweringState
          { bodyFinalLoweringState with
            locals := initialLoweringState.locals }
          initialLocals finalLocals initialTemps finalTemps
          initialMemory finalMemory := by
    intro prefixEmission
    exact bufferedResources
  let PrefixFamily :=
    fun prefixStatements =>
      ∀ prefixEmission :
          LeanCodegen.EmitC.SemanticBridge.TailCallPrefixEmission
            tailCall.parameters tailCall.arguments tailCall.triples
            tailCall.assignments prefixStatements,
        LeanCodegen.EmitC.SemanticBridge.FilteredTailCallPrefixExecutionResources
          model clightContext
          (parameters := tailCall.parameters)
          (arguments := tailCall.arguments)
          (triples := tailCall.triples)
          (assignments := tailCall.assignments)
          prefixStatements prefixEmission initialLoweringState
          { bodyFinalLoweringState with
            locals := initialLoweringState.locals }
          initialLocals finalLocals initialTemps finalTemps
          initialMemory finalMemory
  have allPrefixProofs : PrefixFamily tailCall.prefixStatements :=
    Eq.mp (congrArg PrefixFamily prefixEq.symm) allBufferedProofs
  exact allPrefixProofs tailCall.prefixEmission

/--
Compose the actual buffered self-tail emission from its recursive
temporary-declaration and copy executions through the generated `_start`
jump, resumed body execution, and source call/return semantics.
-/
noncomputable def selfTailCallBufferedFromExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState declarationFinalLoweringState
      bodyFinalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals declarationFinalLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps declarationFinalTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory declarationFinalMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {rootCode : Lean.Compiler.LCNF.Code .impure}
    {surfaceStatements declarations copies :
      List Surface.Statement}
    {clightTail : List Clight.Statement}
    (emission :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBasicBlockEmission
        directContext declaration next surfaceStatements)
    (sourceExecution :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallSourceExecution
        rt directContext declaration next surfaceStatements emission
        sourceJoins sourceState)
    (placement :
      LeanCodegen.EmitC.SemanticBridge.EmittedFunctionStartPlacement
        directContext rootCode clightContext lowered continuation)
    (hentryName :
      placement.entryName = "_start")
    (declarationExecution :
      BufferedTailDeclarationExecution model clightContext
        emission.tailCall.triples.zipIdx
        initialLoweringState declarationFinalLoweringState
        initialLocals declarationFinalLocals
        initialTemps declarationFinalTemps
        initialMemory declarationFinalMemory declarations)
    (copyExecution :
      BufferedTailCopyExecution model clightContext
        emission.tailCall.triples.zipIdx
        declarationFinalLoweringState bodyFinalLoweringState
        declarationFinalLocals finalLocals
        declarationFinalTemps finalTemps
        declarationFinalMemory finalMemory copies)
    (hoverwrite :
      Direct.overwritesLaterParameter
          emission.tailCall.parameters emission.tailCall.arguments =
        true)
    (nonempty : declarations ++ copies ≠ [])
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
    (bodyRefinement :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBodyRefinement
        resultRelation sourceExecution functionEntry lowered.function
        bodyContinuation finalLocals finalTemps finalMemory
        placement.bodyStatements) :
    LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
      resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      initialLocals initialTemps initialMemory sourceJoins sourceState
      (.let declaration next)
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      clightTail :=
  LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.selfTailCallFromFilteredStoreResources
    emission sourceExecution placement hentryName
    (bufferedTailCallPrefixResources emission.tailCall
      declarationExecution copyExecution hoverwrite nonempty)
    bodyContinuation_eq bodyRefinement

/--
Compose the buffered self-tail path while deriving the copy
execution from the exact generated temporary reads and destination stores.
-/
noncomputable def selfTailCallBufferedFromStatementResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState declarationFinalLoweringState :
      ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals declarationFinalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps declarationFinalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory declarationFinalMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {rootCode : Lean.Compiler.LCNF.Code .impure}
    {surfaceStatements declarations copies :
      List Surface.Statement}
    {clightTail : List Clight.Statement}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (emission :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBasicBlockEmission
        directContext declaration next surfaceStatements)
    (sourceExecution :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallSourceExecution
        rt directContext declaration next surfaceStatements emission
        sourceJoins sourceState)
    (placement :
      LeanCodegen.EmitC.SemanticBridge.EmittedFunctionStartPlacement
        directContext rootCode clightContext lowered continuation)
    (hentryName :
      placement.entryName = "_start")
    (declarationExecution :
      BufferedTailDeclarationExecution model clightContext
        emission.tailCall.triples.zipIdx
        initialLoweringState declarationFinalLoweringState
        initialLocals declarationFinalLocals
        initialTemps declarationFinalTemps
        initialMemory declarationFinalMemory declarations)
    (loweringIdentifiers :
      declarationFinalLoweringState.SourceIdentifiersAgree clightContext)
    (localBlocksInjective :
      declarationFinalLocals.BlocksInjective)
    {sourceValues : List rt.Value}
    (reads :
      BufferedTemporaryReads refinement declarationFinalLoweringState
        declarationFinalLocals declarationFinalTemps
        declarationFinalMemory emission.tailCall.triples.zipIdx
        sourceValues)
    (copyResources :
      BufferedTailCopyStatementResources refinement boundary
        declarationFinalLoweringState declarationFinalLocals
        declarationFinalTemps loweringIdentifiers localBlocksInjective
        emission.tailCall.triples.zipIdx sourceValues
        declarationFinalMemory finalMemory copies reads)
    (hoverwrite :
      Direct.overwritesLaterParameter
          emission.tailCall.parameters emission.tailCall.arguments =
        true)
    (nonempty : declarations ++ copies ≠ [])
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
    (bodyRefinement :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBodyRefinement
        resultRelation sourceExecution functionEntry lowered.function
        bodyContinuation declarationFinalLocals declarationFinalTemps
        finalMemory placement.bodyStatements) :
    LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
      resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      initialLocals initialTemps initialMemory sourceJoins sourceState
      (.let declaration next)
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      clightTail :=
  selfTailCallBufferedFromExecution emission sourceExecution
    placement hentryName declarationExecution copyResources.toExecution
    hoverwrite nonempty bodyContinuation_eq bodyRefinement

/--
Compose the buffered self-tail path from a single recursive
declaration resource. The exact declaration execution and all temporary reads
used by the copy pass are derived internally.
-/
noncomputable def
    selfTailCallBufferedFromRecursiveStatementResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState declarationFinalLoweringState :
      ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps declarationFinalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory declarationFinalMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {rootCode : Lean.Compiler.LCNF.Code .impure}
    {surfaceStatements declarations copies :
      List Surface.Statement}
    {clightTail : List Clight.Statement}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (emission :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBasicBlockEmission
        directContext declaration next surfaceStatements)
    (tailCallReadiness :
      TailCallReadinessCertificate emission.tailCall)
    (sourceExecution :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallSourceExecution
        rt directContext declaration next surfaceStatements emission
        sourceJoins sourceState)
    (placement :
      LeanCodegen.EmitC.SemanticBridge.EmittedFunctionStartPlacement
        directContext rootCode clightContext lowered continuation)
    (hentryName :
      placement.entryName = "_start")
    {sourceValues : List rt.Value}
    (declarationResources :
      BufferedTailDeclarationStatementResources refinement
        emission.tailCall.triples tailCallReadiness.triplesReady 0
        sourceValues initialLoweringState
        declarationFinalLoweringState targetLocals initialTemps
        declarationFinalTemps initialMemory declarationFinalMemory
        declarations)
    (loweringIdentifiers :
      declarationFinalLoweringState.SourceIdentifiersAgree clightContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (copyResources :
      BufferedTailCopyStatementResources refinement boundary
        declarationFinalLoweringState targetLocals
        declarationFinalTemps loweringIdentifiers localBlocksInjective
        emission.tailCall.triples.zipIdx sourceValues
        declarationFinalMemory finalMemory copies
        declarationResources.reads)
    (hoverwrite :
      Direct.overwritesLaterParameter
          emission.tailCall.parameters emission.tailCall.arguments =
        true)
    (nonempty : declarations ++ copies ≠ [])
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
    (bodyRefinement :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBodyRefinement
        resultRelation sourceExecution functionEntry lowered.function
        bodyContinuation targetLocals declarationFinalTemps finalMemory
        placement.bodyStatements) :
    LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
      resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      targetLocals initialTemps initialMemory sourceJoins sourceState
      (.let declaration next)
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      clightTail :=
  selfTailCallBufferedFromStatementResources refinement boundary
    emission sourceExecution placement hentryName
    declarationResources.toExecution loweringIdentifiers
    localBlocksInjective declarationResources.reads copyResources
    hoverwrite nonempty bodyContinuation_eq bodyRefinement

/--
Compose the buffered self-tail simulation directly from validation of the
complete impure declaration emitted by `emitFunctionDefinition`.

The declaration certificate fixes readiness of the original IR self-call.
That evidence is transported through the decomposition and
indexes every recursive `_tmp_i` declaration resource used below.
-/
noncomputable def
    selfTailCallBufferedFromValidatedImpureDeclaration
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {baseContext directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState declarationFinalLoweringState :
      ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps declarationFinalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory declarationFinalMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {functionDeclaration : Lean.Compiler.LCNF.Decl .impure}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {rootCode : Lean.Compiler.LCNF.Code .impure}
    {surfaceStatements declarations copies :
      List Surface.Statement}
    {clightTail : List Clight.Statement}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (emission :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBasicBlockEmission
        directContext declaration next surfaceStatements)
    (certificate :
      LeanCodegen.Passes.ToImpureReadiness.DeclarationCertificate
        functionDeclaration)
    (context_eq :
      directContext = {
        baseContext with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (value_eq :
      functionDeclaration.value = .code (.let declaration next))
    (sourceExecution :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallSourceExecution
        rt directContext declaration next surfaceStatements emission
        sourceJoins sourceState)
    (placement :
      LeanCodegen.EmitC.SemanticBridge.EmittedFunctionStartPlacement
        directContext rootCode clightContext lowered continuation)
    (hentryName :
      placement.entryName = "_start")
    {sourceValues : List rt.Value}
    (declarationResources :
      BufferedTailDeclarationStatementResources refinement
        emission.tailCall.triples
        (TailCallReadinessCertificate.ofDeclarationCertificate
          emission certificate context_eq value_eq).triplesReady
        0 sourceValues initialLoweringState
        declarationFinalLoweringState targetLocals initialTemps
        declarationFinalTemps initialMemory declarationFinalMemory
        declarations)
    (loweringIdentifiers :
      declarationFinalLoweringState.SourceIdentifiersAgree clightContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (copyResources :
      BufferedTailCopyStatementResources refinement boundary
        declarationFinalLoweringState targetLocals
        declarationFinalTemps loweringIdentifiers localBlocksInjective
        emission.tailCall.triples.zipIdx sourceValues
        declarationFinalMemory finalMemory copies
        declarationResources.reads)
    (hoverwrite :
      Direct.overwritesLaterParameter
          emission.tailCall.parameters emission.tailCall.arguments =
        true)
    (nonempty : declarations ++ copies ≠ [])
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
    (bodyRefinement :
      LeanCodegen.EmitC.SemanticBridge.SelfTailCallBodyRefinement
        resultRelation sourceExecution functionEntry lowered.function
        bodyContinuation targetLocals declarationFinalTemps finalMemory
        placement.bodyStatements) :
    LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
      resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      targetLocals initialTemps initialMemory sourceJoins sourceState
      (.let declaration next)
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      clightTail :=
  selfTailCallBufferedFromRecursiveStatementResources
    refinement boundary emission
    (TailCallReadinessCertificate.ofDeclarationCertificate
      emission certificate context_eq value_eq)
    sourceExecution placement hentryName declarationResources
    loweringIdentifiers localBlocksInjective copyResources
    hoverwrite nonempty bodyContinuation_eq bodyRefinement

/--
Forget the runtime relation while retaining the exact generated assignment
list, checked lowering, and Clight execution.
-/
noncomputable def RefinedJumpAssignmentExecution.targetExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement : JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {sourceValues : List rt.Value}
    {surfaceValues : List Surface.Expr}
    {sourceState finalSourceState : rt.State}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {relation :
      refinement.StateRelation sourceState initialMemory}
    (execution :
      RefinedJumpAssignmentExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters sourceValues surfaceValues
        sourceState finalSourceState initialLoweringState
        finalLoweringState initialLocals finalLocals
        initialTemps finalTemps initialMemory finalMemory relation) :
    LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution
      model clightContext initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      (refinedJumpAssignments parameters surfaceValues)
      clightSuffix := by
  induction execution with
  | done =>
      simpa [refinedJumpAssignments] using
        LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.nil
          clightContext _ functionEntry function continuation
          (locals := _) (temps := _) (memory := _) clightSuffix
  | step _ parameterEmission _ _ _ lowerLeft lowerRight evalLeft evalRight
      cast assign _ suffixNonempty inductionHypothesis =>
      simp only [refinedJumpAssignments, List.zip_cons_cons,
        List.map_cons]
      rw [parameterEmission]
      exact
        LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.cons
          inductionHypothesis
          (ToClight.lower_assignment_no_setup clightContext
            _ _ _ _ _ (.variable _) _ lowerLeft lowerRight)
          (by clight_steps [evalLeft, evalRight, cast, assign])
          (by
            intro hequality
            cases hequality)
          (suffixNonempty inductionHypothesis.clightStatements)
  | stepCall _ parameterEmission _ _ _ lowerLeft resultNonvoid
      lowerFunction lowerArguments lowerResult fresh classify evalFunction
      evalArguments findFunction externalCall _ evalLeft cast assign _
      suffixNonempty inductionHypothesis =>
      simp only [refinedJumpAssignments, List.zip_cons_cons,
        List.map_cons]
      rw [parameterEmission]
      exact
        LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.cons
          inductionHypothesis
          (ToClight.lower_assignment_call_no_setup
            (context := clightContext)
            (initialState := _)
            (leftState := _)
            (functionState := _)
            (argumentState := _)
            (finalState := _)
            (surfaceLeft := _)
            (surfaceFunction := _)
            (surfaceArguments := _)
            (surfaceResult := _)
            (clightLeft := .variable _)
            (clightFunction := _)
            (clightArguments := _)
            (clightResult := _)
            (result := _)
            resultNonvoid lowerLeft lowerFunction lowerArguments
            lowerResult fresh)
          (by
            clight_steps [classify, evalFunction, evalArguments,
              findFunction, externalCall, evalLeft, cast, assign])
          (by
            intro hequality
            cases hequality)
          (suffixNonempty inductionHypothesis.clightStatements)

/-! ## Projections of `RefinedJumpAssignmentExecution`

The emitted assignment list, the source parameter binding and the final state
relation of one assignment certificate. The three share the implicit arguments
of the certificate. -/

section Projections

variable
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement : JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {sourceValues : List rt.Value}
    {surfaceValues : List Surface.Expr}
    {sourceState finalSourceState : rt.State}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {relation :
      refinement.StateRelation sourceState initialMemory}

/-- The exact assignment list accepted by `mapM` emission. -/
theorem RefinedJumpAssignmentExecution.emission
    (execution :
      RefinedJumpAssignmentExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters sourceValues surfaceValues
        sourceState finalSourceState initialLoweringState
        finalLoweringState initialLocals finalLocals
        initialTemps finalTemps initialMemory finalMemory relation) :
    (parameters.zip surfaceValues).mapM
        (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) =
      .ok
        (refinedJumpAssignments parameters surfaceValues) := by
  induction execution with
  | done =>
      rfl
  | step _ parameterEmission _ _ _ _ _ _ _ _ _ _ _
      inductionHypothesis =>
      simp only [List.zip_cons_cons, List.mapM_cons, parameterEmission]
      rw [inductionHypothesis]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp [refinedJumpAssignments, parameterEmission]
  | stepCall _ parameterEmission _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ inductionHypothesis =>
      simp only [List.zip_cons_cons, List.mapM_cons, parameterEmission]
      rw [inductionHypothesis]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp [refinedJumpAssignments, parameterEmission]

/-- The source writes performed by the same indexed assignment certificate. -/
theorem RefinedJumpAssignmentExecution.sourceBinding
    (execution :
      RefinedJumpAssignmentExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters sourceValues surfaceValues
        sourceState finalSourceState initialLoweringState
        finalLoweringState initialLocals finalLocals
        initialTemps finalTemps initialMemory finalMemory relation) :
    bindParams rt parameters sourceValues sourceState =
      some finalSourceState := by
  induction execution with
  | done =>
      rfl
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ inductionHypothesis =>
      exact inductionHypothesis
  | stepCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      inductionHypothesis =>
      exact inductionHypothesis

/-- Completion exposes the state relation after all parameter writes. -/
theorem RefinedJumpAssignmentExecution.stateRelation
    (execution :
      RefinedJumpAssignmentExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters sourceValues surfaceValues
        sourceState finalSourceState initialLoweringState
        finalLoweringState initialLocals finalLocals
        initialTemps finalTemps initialMemory finalMemory relation) :
    refinement.StateRelation finalSourceState finalMemory := by
  induction execution with
  | done relation =>
      exact relation
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ inductionHypothesis =>
      exact inductionHypothesis
  | stepCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      inductionHypothesis =>
      exact inductionHypothesis

end Projections

end LeanCodegen.EmitC.RuntimeRefinement
