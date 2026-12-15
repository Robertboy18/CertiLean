/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.Root

/-!
# Located entries across the generated `sset` and `uset` calls

The emitter lowers `sset x[n, k] : t := y; next` and `uset x[i] := y; next`
to one void call of a runtime setter followed by the code of `next`. This
module advances the concrete lexical entry of the update to that of `next`
(`AllocationLexicalEntry.scalarSetNext`, `.usizeSetNext`), given the captured
reads after the update at a later world, and advances a located entry across
the call (`LocatedEntryRelation.afterSetter`): for any block that emits one
void call, whose function and arguments lower without setup, before the
statements of `next`, given the generated-function state relation at the later
world and the restrictions of the lexical entry, the return and
partial-application readiness, and the declared locals to `next`. The callers
in `Data.ScalarSet` and `Data.ScalarSetInternal` pass the restrictions of
`sset` and `uset`. The lowering state and temporaries are unchanged.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace AllocationLexicalEntry

/--
Advance the lexical certificate of `sset x[n, k] : t := y; next` to `next` at
the same lexical root `root`, given the captured reads after the update at a
world `laterAllocation`. The lowering state, target locals and temporaries, and
lexical tables are unchanged.
-/
def scalarSetNext
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation laterAllocation : BlockAllocation}
    {targetMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Lean.Expr}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.sset objectId wordIndex offset valueId type next) root)
    (capturedReads :
      ScopedCapturedReadBoundary program runtime directContext
        entry.scope loweringState targetLocals targetTemps laterAllocation laterMemory
        laterState) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType loweringState targetLocals targetTemps laterAllocation
      laterMemory sourceJoins laterState next root where
  globals := entry.globals
  globalsCovered := entry.globalsCovered
  limits := entry.limits
  limits_eq_lean64 := entry.limits_eq_lean64
  scope := entry.scope
  lexicalJoins := entry.lexicalJoins
  ready :=
    (CodeReadinessTransition.scalarSetNext
      (directContext := directContext)).source entry.ready
  cNamesReady :=
    (CodeReadinessTransition.scalarSetNext
      (directContext := directContext)).cNames entry.cNamesReady
  joinResolutionReady :=
    (CodeReadinessTransition.scalarSetNext
      (directContext := directContext)).joinResolution
      entry.joinResolutionReady
  jumpTypesReady :=
    (CodeReadinessTransition.scalarSetNext
      (directContext := directContext)).jumpTypes
      entry.jumpTypesReady
  selfCallsReady :=
    (CodeReadinessTransition.scalarSetNext
      (directContext := directContext)).selfCalls
      entry.selfCallsReady
  partialApplicationsReady :=
    (CodeReadinessTransition.scalarSetNext
      (directContext := directContext)).partialApplications
      entry.partialApplicationsReady
  objectRepresentationsReady :=
    (CodeReadinessTransition.scalarSetNext
      (directContext := directContext)).objectRepresentations
      entry.objectRepresentationsReady
  scalarBoxingReady :=
    ScalarBoxingReadiness.CodeReady.scalarSet_next entry.scalarBoxingReady
  history := entry.history
  spine := entry.spine.scalarSetNext
  localOrigins := entry.localOrigins
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  scalarJoinReadiness := entry.scalarJoinReadiness
  returnJoinReadiness := entry.returnJoinReadiness
  joinLocals := entry.joinLocals
  capturedReads := capturedReads

/--
Advance the lexical certificate of `uset x[i] := y; next` to `next` at the same
lexical root `root`, given the captured reads after the update at a world
`laterAllocation`. The lowering state, target locals and temporaries, and
lexical tables are unchanged.
-/
def usizeSetNext
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation laterAllocation : BlockAllocation}
    {targetMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.uset objectId index valueId next) root)
    (capturedReads :
      ScopedCapturedReadBoundary program runtime directContext
        entry.scope loweringState targetLocals targetTemps laterAllocation laterMemory
        laterState) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType loweringState targetLocals targetTemps laterAllocation
      laterMemory sourceJoins laterState next root where
  globals := entry.globals
  globalsCovered := entry.globalsCovered
  limits := entry.limits
  limits_eq_lean64 := entry.limits_eq_lean64
  scope := entry.scope
  lexicalJoins := entry.lexicalJoins
  ready :=
    (CodeReadinessTransition.usizeSetNext
      (directContext := directContext)).source entry.ready
  cNamesReady :=
    (CodeReadinessTransition.usizeSetNext
      (directContext := directContext)).cNames entry.cNamesReady
  joinResolutionReady :=
    (CodeReadinessTransition.usizeSetNext
      (directContext := directContext)).joinResolution
      entry.joinResolutionReady
  jumpTypesReady :=
    (CodeReadinessTransition.usizeSetNext
      (directContext := directContext)).jumpTypes
      entry.jumpTypesReady
  selfCallsReady :=
    (CodeReadinessTransition.usizeSetNext
      (directContext := directContext)).selfCalls
      entry.selfCallsReady
  partialApplicationsReady :=
    (CodeReadinessTransition.usizeSetNext
      (directContext := directContext)).partialApplications
      entry.partialApplicationsReady
  objectRepresentationsReady :=
    (CodeReadinessTransition.usizeSetNext
      (directContext := directContext)).objectRepresentations
      entry.objectRepresentationsReady
  scalarBoxingReady :=
    ScalarBoxingReadiness.CodeReady.usizeSet_next entry.scalarBoxingReady
  history := entry.history
  spine := entry.spine.usizeSetNext
  localOrigins := entry.localOrigins
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  scalarJoinReadiness := entry.scalarJoinReadiness
  returnJoinReadiness := entry.returnJoinReadiness
  joinLocals := entry.joinLocals
  capturedReads := capturedReads

end AllocationLexicalEntry

namespace LocatedEntryRelation

/--
Advance a located entry of `code` across its generated void call to the
located entry of `next` at a later world, under lexical entries anchored at
the same root `root`: `code` emits one void call, whose
function and arguments lower without setup, before the statements of `next`,
and `code` and `next` have the same join points. `state` is the
generated-function state relation at the later world, and `lexicalNext`,
`returnsNext`, `partialNext` and `declaredNext` carry the lexical entry, the
return and partial-application readiness, and the declared locals from `code`
to `next`. The lowering state and temporaries are unchanged.
-/
theorem afterSetter
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation laterAllocation : BlockAllocation}
    {targetMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {childSurface : List Surface.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState code clightTail root)
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals laterAllocation laterState laterMemory)
    (lexicalNext :
      AllocationLexicalEntry program runtime directContext
          function.returnType loweringState targetLocals targetTemps allocation
          targetMemory sourceJoins sourceState code root →
        AllocationLexicalEntry program runtime directContext
          function.returnType loweringState targetLocals targetTemps
          laterAllocation laterMemory sourceJoins laterState next root)
    (returnsNext :
      ReturnReadiness directContext function.returnType code →
        ReturnReadiness directContext function.returnType next)
    (partialNext :
      PartialApplicationLocalReadiness.Environment directContext
          LP64ClightContext.context function sourceJoins code →
        PartialApplicationLocalReadiness.Environment directContext
          LP64ClightContext.context function sourceJoins next)
    (declaredNext :
      DeclaredLocals directContext LP64ClightContext.context loweringState
          code →
        DeclaredLocals directContext LP64ClightContext.context loweringState
          next)
    (joinPoints :
      Direct.emitJoinPoints directContext code =
        Direct.emitJoinPoints directContext next)
    (parentEmission :
      Direct.emitBasicBlock directContext code =
        .ok
          (.expression (.call surfaceFunction surfaceArguments .void) ::
            childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next = .ok childSurface)
    (functionLowering :
      (ToClight.lowerExpr LP64ClightContext.context surfaceFunction).run
          loweringState =
        .ok ({ setup := [], value := clightFunction }, loweringState))
    (argumentsLowering :
      (ToClight.lowerExprList LP64ClightContext.context
          surfaceArguments).run loweringState =
        .ok (([], clightArguments), loweringState)) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps laterAllocation laterMemory
      sourceJoins laterState next clightTail root := by
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    rw [← joinPoints]
    exact region.joinLowering.emission
  rcases
      region.afterVoidCall parentEmission childEmission childJoinEmission
        functionLowering argumentsLowering with
    ⟨childRegion⟩
  exact {
    entry := {
      invariant :=
        located.entry.invariant.afterTargetStep rfl state
          ⟨lexicalNext lexicalEntry⟩
          (returnsNext located.entry.invariant.returnsReady)
          (partialNext located.entry.invariant.partialApplicationLocalsReady)
      checkedLowering := childRegion.checkedBasic
      declaredLocals := declaredNext located.entry.declaredLocals
    }
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
