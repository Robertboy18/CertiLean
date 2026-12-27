/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Jump.Progress

/-!
# The direct self-tail call

The self-tail path taken when no parameter assignment overwrites a value that a later
argument still reads, so each changed argument is copied straight into its parameter
before the jump back to `_start`. `DirectTailCallStatementExecution` is the recursive
target execution of this assignment pass, indexed by the aligned triples and
by the statement list retained by `filterMapM`; the self-tail edge resources of
`CertiLean.Simulation.SelfTail.Edge` carry it.
`tailCallPrefix_eq_assignments_of_no_overwrite` shows that on this branch the prefix is
exactly the assignment list.
-/

@[expose] public section

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
Recursive target execution for the direct self-tail assignment pass. Its
indices are the actual aligned triples, and its statement index is
exactly the list retained by `filterMapM`.
-/
inductive DirectTailCallStatementExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement rt model clightContext)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (directContext : Direct.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model) :
    (parameters : List (Lean.Compiler.LCNF.Param .impure)) →
      (arguments : List (Lean.Compiler.LCNF.Arg .impure)) →
      (sourceValues : List rt.Value) →
      (surfaceValues : List Surface.Expr) →
      (initialLoweringState finalLoweringState : ToClight.State) →
      (initialTemps finalTemps :
        ClightSemantics.TempEnvironment model) →
      (initialMemory finalMemory : model.Memory) →
      (surfaceStatements : List Surface.Statement) →
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext initialLoweringState targetLocals initialTemps
        initialMemory arguments sourceValues →
      Type where
  | done
      (loweringState : ToClight.State)
      (targetTemps : ClightSemantics.TempEnvironment model)
      (targetMemory : model.Memory)
      (reads :
        RemainingFVarReads refinement.toJumpRuntimeRefinement
          directContext loweringState targetLocals targetTemps
          targetMemory [] []) :
      DirectTailCallStatementExecution refinement boundary directContext
        targetLocals [] [] [] []
        loweringState loweringState targetTemps targetTemps
        targetMemory targetMemory [] reads
  | skip
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {parameters : List (Lean.Compiler.LCNF.Param .impure)}
      {argument : Lean.Compiler.LCNF.Arg .impure}
      {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
      {sourceValue : rt.Value}
      {sourceValues : List rt.Value}
      {surfaceValue : Surface.Expr}
      {surfaceValues : List Surface.Expr}
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory finalMemory : model.Memory}
      {surfaceStatements : List Surface.Statement}
      (same :
        Direct.parameterEqualsArgument parameter argument = true)
      (reads :
        RemainingFVarReads refinement.toJumpRuntimeRefinement
          directContext initialLoweringState targetLocals initialTemps
          initialMemory (argument :: arguments)
          (sourceValue :: sourceValues))
      (tail :
        DirectTailCallStatementExecution refinement boundary
          directContext targetLocals
          parameters arguments sourceValues surfaceValues
          initialLoweringState finalLoweringState
          initialTemps finalTemps initialMemory finalMemory
          surfaceStatements reads.tail) :
      DirectTailCallStatementExecution refinement boundary directContext
        targetLocals
        (parameter :: parameters) (argument :: arguments)
        (sourceValue :: sourceValues) (surfaceValue :: surfaceValues)
        initialLoweringState finalLoweringState
        initialTemps finalTemps initialMemory finalMemory
        surfaceStatements reads
  | fvar
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {parameters : List (Lean.Compiler.LCNF.Param .impure)}
      {argumentId : Lean.FVarId}
      {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
      {sourceValue : rt.Value}
      {sourceValues : List rt.Value}
      {surfaceValues : List Surface.Expr}
      {loweringState finalLoweringState : ToClight.State}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatements : List Surface.Statement}
      {destinationName : String}
      {destinationSurfaceType : Surface.CType}
      {destinationBinding : ToClight.LocalBinding}
      {converted : model.Value}
      {block : model.Block}
      {offset : model.Offset}
      {bitfield : model.Bitfield}
      (changed :
        Direct.parameterEqualsArgument parameter (.fvar argumentId) =
          false)
      (parameterEmission :
        Direct.parameterExpression parameter =
          .ok (.local destinationName destinationSurfaceType))
      (namesSeparated :
        LaterArgumentNamesSeparated directContext destinationName
          arguments)
      (loweringIdentifiers :
        loweringState.SourceIdentifiersAgree clightContext)
      (destinationBindingLookup :
        ToClight.findLocal? destinationName loweringState.locals =
          some destinationBinding)
      (destinationKind :
        destinationBinding.kind = .variable)
      (localBlocksInjective :
        targetLocals.BlocksInjective)
      (destinationLocalLookup :
        targetLocals destinationBinding.identifier =
          some (block, destinationBinding.type))
      (reads :
        RemainingFVarReads refinement.toJumpRuntimeRefinement
          directContext loweringState targetLocals initialTemps
          initialMemory (.fvar argumentId :: arguments)
          (sourceValue :: sourceValues))
      (evalLeft :
        ClightSemantics.EvalLValue model targetLocals initialTemps
          initialMemory (ToClight.localExpr destinationBinding)
          block offset bitfield)
      (cast :
        model.cast reads.fvarHead.targetValue
            (ToClight.decayArray
              (ToClight.localExpr
                reads.fvarHead.sourceBinding)).typeOf
            (ToClight.localExpr destinationBinding).typeOf
            initialMemory =
          some converted)
      (assign :
        model.assign
            (ToClight.localExpr destinationBinding).typeOf
            initialMemory block offset bitfield converted middleMemory)
      (tail :
        DirectTailCallStatementExecution refinement boundary
          directContext targetLocals
          parameters arguments sourceValues surfaceValues
          loweringState finalLoweringState
          initialTemps finalTemps middleMemory finalMemory
          surfaceStatements
          (RemainingFVarReads.preservedByDistinctAssignment (reads := reads.tail) boundary
            namesSeparated
            loweringIdentifiers destinationBindingLookup
            localBlocksInjective destinationLocalLookup assign)) :
      DirectTailCallStatementExecution refinement boundary directContext
        targetLocals
        (parameter :: parameters) (.fvar argumentId :: arguments)
        (sourceValue :: sourceValues)
        (.local reads.fvarHead.sourceName
            reads.fvarHead.sourceSurfaceType ::
          surfaceValues)
        loweringState finalLoweringState
        initialTemps finalTemps initialMemory finalMemory
        (.assign
            (.local destinationName destinationSurfaceType)
            (.local reads.fvarHead.sourceName
              reads.fvarHead.sourceSurfaceType) ::
          surfaceStatements)
        reads
  | erased
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {parameters : List (Lean.Compiler.LCNF.Param .impure)}
      {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
      {sourceValues : List rt.Value}
      {surfaceValues : List Surface.Expr}
      {initialLoweringState functionLoweringState
        argumentLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory callMemory middleMemory finalMemory :
        model.Memory}
      {surfaceStatements : List Surface.Statement}
      {destinationName : String}
      {destinationSurfaceType : Surface.CType}
      {destinationBinding : ToClight.LocalBinding}
      {surfaceZero : Surface.Expr}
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
      {offset : model.Offset}
      {bitfield : model.Bitfield}
      (parameterEmission :
        Direct.parameterExpression parameter =
          .ok (.local destinationName destinationSurfaceType))
      (namesSeparated :
        LaterArgumentNamesSeparated directContext destinationName
          arguments)
      (loweringIdentifiers :
        initialLoweringState.SourceIdentifiersAgree clightContext)
      (destinationBindingLookup :
        ToClight.findLocal? destinationName
            initialLoweringState.locals =
          some destinationBinding)
      (destinationKind :
        destinationBinding.kind = .variable)
      (localBlocksInjective :
        targetLocals.BlocksInjective)
      (destinationLocalLookup :
        targetLocals destinationBinding.identifier =
          some (block, destinationBinding.type))
      (zeroEmission :
        Direct.natLiteral directContext 0 = .ok surfaceZero)
      (lowerFunction :
        (ToClight.lowerExpr clightContext
          (Direct.runtimeFunctionWithPrototype
            "lean_box" .leanObjectPointer
            Direct.boxParameterTypes)).run initialLoweringState =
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
      (externalCall :
        model.externalCall external [zeroValue] initialMemory
          trace resultValue callMemory)
      (reads :
        RemainingFVarReads refinement.toJumpRuntimeRefinement
          directContext initialLoweringState targetLocals initialTemps
          initialMemory (.erased :: arguments)
          (rt.erased :: sourceValues))
      (evalLeft :
        ClightSemantics.EvalLValue model targetLocals
          (initialTemps.set result resultValue)
          callMemory (ToClight.localExpr destinationBinding)
          block offset bitfield)
      (cast :
        model.cast resultValue clightResult
            (ToClight.localExpr destinationBinding).typeOf
            callMemory =
          some converted)
      (assign :
        model.assign
            (ToClight.localExpr destinationBinding).typeOf
            callMemory block offset bitfield converted middleMemory)
      (tail :
        DirectTailCallStatementExecution refinement boundary
          directContext targetLocals
          parameters arguments sourceValues surfaceValues
          middleLoweringState finalLoweringState
          (initialTemps.set result resultValue) finalTemps
          middleMemory finalMemory surfaceStatements
          (Simulation.ArgReads.rebaseLoweringState
            (erasedArgumentLowering_preserves_locals
              directContext clightContext initialLoweringState
              functionLoweringState argumentLoweringState
              middleLoweringState surfaceZero clightFunction
              clightArguments clightResult result zeroEmission
              lowerFunction lowerArguments fresh)
            (RemainingFVarReads.preservedByErasedDistinctAssignment (reads := reads.tail) boundary
              namesSeparated loweringIdentifiers
              destinationBindingLookup localBlocksInjective
              destinationLocalLookup externalName externalCall assign))) :
      DirectTailCallStatementExecution refinement boundary directContext
        targetLocals
        (parameter :: parameters) (.erased :: arguments)
        (rt.erased :: sourceValues)
        (Direct.boxCall surfaceZero ::
          surfaceValues)
        initialLoweringState finalLoweringState
        initialTemps finalTemps initialMemory finalMemory
        (.assign
            (.local destinationName destinationSurfaceType)
            (Direct.boxCall surfaceZero) ::
          surfaceStatements)
        reads

/--
When overwrite detection selected the direct branch, the prefix
certificate cannot be buffered and its prefix is the assignment list.
-/
theorem tailCallPrefix_eq_assignments_of_no_overwrite
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {triples :
      List ConstructorCorrespondence.TailCallTriple}
    {assignments prefixStatements : List Surface.Statement}
    (prefixEmission :
      CertiLean.EmitC.SemanticBridge.TailCallPrefixEmission
        parameters arguments triples assignments prefixStatements)
    (hoverwrite :
      Direct.overwritesLaterParameter parameters arguments = false) :
    prefixStatements = assignments := by
  cases prefixEmission with
  | direct =>
      rfl
  | buffered declarations copies bufferedOverwrite
      declarationEmission copyEmission =>
      rw [hoverwrite] at bufferedOverwrite
      contradiction

universe u

end CertiLean.EmitC.RuntimeRefinement
