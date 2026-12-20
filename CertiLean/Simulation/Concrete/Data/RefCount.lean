/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Tracked
import CertiLean.Simulation.Concrete.Layers.CountedIncrement

/-!
# Reference-count increments in recursive generated-body simulations

`LocatedEntryRelation.exists_incrementStep` is the step of a
nonpersistent increment `inc x n c false` by any `n ≤ LEAN_RC_INC_MAX`, for every
result relation, under any runtime that includes the reference-count layer
(`RefCountRuntimeLayer.Includes`).  The emitted statement is the void call of
`lean_inc` (`c = true`) or `lean_inc_ref` (`c = false`) on the local of `x` for
`n = 1`, and of `lean_inc_n` or `lean_inc_ref_n` on the local and `(size_t)n`
otherwise (`incrementArgumentValues`, `incrementArguments_evaluate`).  On a
tagged scalar the call is the `taggedInc` or `taggedIncN` rule and leaves memory
unchanged; on a heap object it is the `heapInc` or `heapIncN` rule, whose memory
effect `RefCountRuntimeLayer.IncrementMemory` stores `RcModel.incRefN rc n` at
byte 0 of the object's block, or leaves memory unchanged when the count does not
move (`exists_incrementCount_externalCall`).  The write keeps every block set
that the world avoids (`IncrementTarget.preservesReservedBlocks`), which the
framed form of `Heap/Counted.lean` uses.  `LocatedEntryRelation.countedIncRecursive`
(`Heap/Counted.lean`) extends a counted recursive simulation of a continuation `next` to
`inc x n c false; next`, at every root frame; the unframed `FactLocatedRecursive` and
`CountedLocatedRecursive` are its case of no reserved block.

The count facts these steps use are in `Heap/Counts.lean` and `Heap/Tracked.lean`: the
per-object premise `CountsReady headroom world sourceState targetMemory` (for every heap object, of
any kind, the `m_rc` field at byte 0 of its block holds the encoding of its count, the count has
room for increments by `headroom` in total, and the field is writable), at headroom 0 a premise
that asks no room (`RefCount.Encodes.incrementFits_zero`), and the constructor heap relation
through the count writes (`AllocationStateRelation.increment`,
`GeneratedFunctionStateRelation.increment`).  The increment
step keeps `CountsReady 0` for every count (`CountsReady.increment_zero`), and an increment by one
turns room for `headroom + 1` into room for `headroom` (`CountsFit.increment`), so
`CountsReady (headroom + 1)` becomes `CountsReady headroom`: an increment takes a counted
simulation of `next` at `headroom` to one of `inc x 1 c false; next` at `headroom + 1`, and
increments chain.
`CountedLocatedRecursive.of_locatedRecursive` starts a chain from a plain `LocatedRecursive`.

A counted simulation also takes the source premise `CountsAbove floor
sourceState`: every local `y` with `0 < floor y` that reads a heap object has
an object count above `floor y`.  An increment keeps it
(`CountsAbove.increment`); a non-final decrement turns `CountsAbove floor`
into `CountsAbove (fun y => floor y - 1)` (`CountsAbove.decrementNonfinal`),
which is how the `dec` step of `Data/Decrement.lean` learns that the count it
decrements is above 1.  `CountsAbove.zero` holds in every state.
`LocatedRoot.body_of_factRecursive` attaches a recursive
simulation of a function body at a fact to the emitted body, with `CountsReady`
and the fact at the root entry; a `CountedLocatedRecursive` simulation is the
case of the fact `CountsAbove floor`.

The count write also preserves captured reads of locals
(`AllocationCapturedLocalRead.frameAgrees`), since the written block is not a local
(`CountWrite.agreesAt`), and the lexical and located entries
(`LocatedEntryRelation.afterIncrement`).

A persistent increment `inc x n c true` emits no statement: its located entry
is one of `next` at the same state and memory
(`LocatedEntryRelation.afterPersistent`, `Data/Decrement.lean`), and
`RecursiveBasicBlockSimulation.persistentIncrement` extends every recursive
simulation of `next` to it.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace AllocationCapturedLocalRead

/--
A captured local read survives every change of target memory that leaves each block of the
local frame as it was.
-/
noncomputable def frameAgrees
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : CertiLean.Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (agree :
      ∀ block, LocalBlock targetLocals block → memory.AgreesAt laterMemory block) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals targetTemps allocation laterMemory argumentId sourceValue := by
  have agreement :=
    agree read.readBlock
      ⟨read.sourceBinding.identifier, read.sourceBinding.type, read.sourceLocalLookup⟩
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
      generalize hreadType : read.sourceBinding.type = readType
        at sourceLocalLookup readEvaluation ⊢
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
          (by
            have before :=
              ClightSemantics.EvalExpr.local_variable_dereference
                sourceLocalLookup readEvaluation
            simp only [Clight.Expr.typeOf, clightModel,
              Memory.dereference] at before ⊢
            rw [← agreement.dereferenceLocation]
            exact before)
  }

end AllocationCapturedLocalRead

namespace ScopedCapturedReadBoundary

/--
Scoped captured reads survive a source step that keeps every local read and a change of
target memory that leaves each block of the local frame as it was.
-/
noncomputable def frameAgrees
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    {source later : CertiLean.Runtime.State}
    (boundary :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation memory source)
    (reads : ∀ fvarId, later.read fvarId = source.read fvarId)
    (agree :
      ∀ block, LocalBlock targetLocals block → memory.AgreesAt laterMemory block) :
    ScopedCapturedReadBoundary program runtime directContext scope
      loweringState targetLocals targetTemps allocation laterMemory later where
  capture := fun inScope sourceRead =>
    (boundary.capture inScope (by rw [← reads]; exact sourceRead)).frameAgrees
      agree

end ScopedCapturedReadBoundary

namespace AllocationLexicalEntry

/--
Advance the lexical certificate of `inc x n c p; next` to `next`, given the
captured reads after the increment. The lowering state, target locals and
temporaries, world, and lexical tables are unchanged.
-/
def incrementNext
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.inc objectId count check persistent next) root)
    (capturedReads :
      ScopedCapturedReadBoundary program runtime directContext
        entry.scope loweringState targetLocals targetTemps allocation laterMemory
        laterState) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType loweringState targetLocals targetTemps allocation
      laterMemory sourceJoins laterState next root :=
  { entry with
    ready :=
      (CodeReadinessTransition.incrementNext
        (directContext := directContext)).source entry.ready
    cNamesReady :=
      (CodeReadinessTransition.incrementNext
        (directContext := directContext)).cNames entry.cNamesReady
    joinResolutionReady :=
      (CodeReadinessTransition.incrementNext
        (directContext := directContext)).joinResolution
        entry.joinResolutionReady
    jumpTypesReady :=
      (CodeReadinessTransition.incrementNext
        (directContext := directContext)).jumpTypes
        entry.jumpTypesReady
    selfCallsReady :=
      (CodeReadinessTransition.incrementNext
        (directContext := directContext)).selfCalls
        entry.selfCallsReady
    partialApplicationsReady :=
      (CodeReadinessTransition.incrementNext
        (directContext := directContext)).partialApplications
        entry.partialApplicationsReady
    objectRepresentationsReady :=
      (CodeReadinessTransition.incrementNext
        (directContext := directContext)).objectRepresentations
        entry.objectRepresentationsReady
    scalarBoxingReady :=
      ScalarBoxingReadiness.CodeReady.increment_next entry.scalarBoxingReady
    spine := entry.spine.incrementNext
    capturedReads := capturedReads }

end AllocationLexicalEntry

namespace LocatedEntryRelation

section AfterIncrement

variable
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
    {allocation : BlockAllocation}

include program runtime projectionIds directContext function functionStringTable
    functionContinuation loweringState targetLocals targetTemps allocation

/--
Advance a located entry of `inc x n c false; next` through the exact
generated void call to the located entry of `next`. The source step is an
increment and the target memory changes by a count write outside the local
frame; the lowering state, temporaries, and world are unchanged.  `state` is
the generated-function state relation after the increment
(`GeneratedFunctionStateRelation.increment`).
-/
theorem afterIncrement
    {targetMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {sourceValue : CertiLean.Runtime.Value}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {childSurface : List Surface.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState (.inc objectId count check false next) clightTail root)
    (step :
      CertiLean.Runtime.Increment sourceValue count check false sourceState
        laterState)
    (write : CountWrite targetLocals targetMemory laterMemory)
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation laterState laterMemory)
    (parentEmission :
      Direct.emitBasicBlock directContext
          (.inc objectId count check false next) =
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
      loweringState targetLocals targetTemps allocation laterMemory sourceJoins
      laterState next clightTail root := by
  have reads :
      ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  rcases
      region.afterVoidCall parentEmission childEmission childJoinEmission
        functionLowering argumentsLowering with
    ⟨childRegion⟩
  exact {
    entry := {
      invariant :=
        located.entry.invariant.afterTargetStep rfl
          state
          ⟨lexicalEntry.incrementNext
            (lexicalEntry.capturedReads.frameAgrees reads write.agreesAt)⟩
          located.entry.invariant.returnsReady.increment_next
          (located.entry.invariant.partialApplicationLocalsReady.mapCurrent
            (fun ⟨ready⟩ => ⟨ready.increment_next⟩))
      checkedLowering := childRegion.checkedBasic
      declaredLocals :=
        DeclaredLocals.incrementNext located.entry.declaredLocals
    }
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

/--
Advance a located entry of `code` to the located entry of `next` at the same lowering state,
locals, temporaries, allocation, target memory and source state, when the emitter prints the
same basic block and the same join points for `code` as for `next`, and the lexical certificate,
the return and partial-application readiness and the declared locals of `code` give those of
`next`. The persistent `inc` and `dec` are the instances (`afterPersistent`, `Data/Decrement.lean`).
-/
theorem afterSilent
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : CertiLean.Runtime.State}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState code clightTail root)
    (basicBlock :
      Direct.emitBasicBlock directContext code = Direct.emitBasicBlock directContext next)
    (joinPoints :
      Direct.emitJoinPoints directContext code = Direct.emitJoinPoints directContext next)
    (lexicalEntry :
      AllocationLexicalEntry program runtime directContext function.returnType loweringState
          targetLocals targetTemps allocation targetMemory sourceJoins sourceState code root →
        AllocationLexicalEntry program runtime directContext function.returnType loweringState
          targetLocals targetTemps allocation targetMemory sourceJoins sourceState next root)
    (returnsReady :
      ReturnReadiness directContext function.returnType code →
        ReturnReadiness directContext function.returnType next)
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment directContext LP64ClightContext.context
          function sourceJoins code →
        PartialApplicationLocalReadiness.Environment directContext LP64ClightContext.context
          function sourceJoins next)
    (declaredLocals :
      DeclaredLocals directContext LP64ClightContext.context loweringState code →
        DeclaredLocals directContext LP64ClightContext.context loweringState next) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation targetMemory sourceJoins
      sourceState next clightTail root := by
  rcases located.entry.invariant.lexicalEntry with ⟨entry⟩
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  rcases
      region.afterPrefix (surfacePrefix := []) (clightPrefix := [])
        (by simpa only [List.nil_append] using region.lowering.emission)
        (basicBlock.symm.trans region.lowering.emission)
        (joinPoints.symm.trans region.joinLowering.emission)
        (by rw [ToClight.lowerStatements]; rfl) rfl with
    ⟨childRegion⟩
  exact {
    entry := {
      invariant :=
        located.entry.invariant.afterTargetStep rfl located.entry.invariant.state
          ⟨lexicalEntry entry⟩ (returnsReady located.entry.invariant.returnsReady)
          (partialApplicationLocalsReady located.entry.invariant.partialApplicationLocalsReady)
      checkedLowering := childRegion.checkedBasic
      declaredLocals := declaredLocals located.entry.declaredLocals
    }
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

end AfterIncrement

end LocatedEntryRelation

/--
A persistent increment `inc x n c true` extends a recursive simulation of its continuation `next`,
for any runtime model, result relation, source result and statement tail, to one of
`inc x n c true; next` from the same target state, given a read of `x` and the runtime's
persistent increment step to the source state of the simulation of `next`. The emitter prints no
statement for a persistent increment (`Resources.persistentIncrement`).
-/
def _root_.CertiLean.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation.persistentIncrement
    {rt : CertiLean.RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation : ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState laterState : rt.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    {value : rt.Value}
    (valueRead : rt.read sourceState objectId = some value)
    (step : rt.increment value count check true sourceState laterState)
    (child :
      RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        clightContext loweringState functionEntry function continuation targetLocals targetTemps
        targetMemory sourceJoins laterState next sourceResult clightTail) :
    RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext clightContext
      loweringState functionEntry function continuation targetLocals targetTemps targetMemory
      sourceJoins sourceState (.inc objectId count check true next) sourceResult clightTail :=
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.persistentIncrement valueRead step
      child.simulation
  { simulation := resources.toSimulation
    derivation := .successor child.derivation .increment resources }

/--
The join refinement whose state and value relations always hold, with target
locals `targetLocals`. Its only use is to restate a world-indexed captured
read as a `CapturedLocalRead`, the input type of the increment lowering
certificate.
-/
def trivialJumpRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model) :
    JumpRuntimeRefinement rt model clightContext where
  StateRelation := fun _ _ => True
  ValueRelation := fun _ _ => True
  TargetLocals := targetLocals
  ParameterTarget := fun _ _ => True
  bind := by
    intros
    trivial
  bindConverted := by
    intros
    trivial

/--
A world-indexed captured read is a captured read for `trivialJumpRefinement`,
with the same binding, block, value and evaluation.
-/
def AllocationCapturedLocalRead.toCapturedLocalRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue) :
    CapturedLocalRead
      (trivialJumpRefinement (Runtime.model primitives)
        (clightModel program runtime) LP64ClightContext.context targetLocals)
      directContext loweringState targetLocals targetTemps memory argumentId
      sourceValue :=
  { read with
    valueRelated := trivial }

/-- The `size_t` word of a count below `2 ^ 32` converts back to the count on every platform. -/
theorem toNat_toUSize_ofNat {count : Nat} (small : count < 2 ^ 32) :
    (UInt64.ofNat count).toUSize.toNat = count := by
  rw [UInt64.toNat_toUSize, UInt64.toNat_ofNat']
  cases System.Platform.numBits_eq <;> simp_all <;> omega

/--
The argument values of the emitted increment of a local with value `target` by `count`:
`lean_inc(x)` and `lean_inc_ref(x)` take `[target]` when `count = 1`, and `lean_inc_n(x, n)` and
`lean_inc_ref_n(x, n)` take `[target, (size_t)count]` otherwise.
-/
def incrementArgumentValues (count : Nat) (target : Value) : List Value :=
  if count = 1 then [target] else [target, .long (UInt64.ofNat count)]

/--
The lowered arguments of an increment of a captured object local by `count < 2 ^ 63` evaluate to
`incrementArgumentValues count`, converted to the parameter types of the selected runtime
function: the local's value as `lean_object *`, and for `count ≠ 1` the emitted literal as
`size_t`.
-/
theorem incrementArguments_evaluate
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    {count : Nat}
    {surfaceArguments : List Surface.Expr}
    {clightArguments : List Clight.Expr}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (arguments :
      ArgumentCertificate (read.toCapturedLocalRead (primitives := primitives))
        count surfaceArguments clightArguments)
    (objectType : read.sourceSurfaceType = .leanObjectPointer)
    (fit : count < 2 ^ 63) :
    ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
      targetTemps memory clightArguments
      (clightParameters LP64ClightContext.context count)
      (incrementArgumentValues count read.targetValue) := by
  cases arguments with
  | single count_eq =>
      subst count_eq
      exact
        ClightSemantics.EvalExprList.cons read.evaluation
          (read.toTargetRead.objectPointerCast
            objectType)
          (ClightSemantics.EvalExprList.nil
            (model := clightModel program runtime) (locals := targetLocals)
            (temps := targetTemps) (memory := memory))
  | counted count_ne literal literalEmission =>
      rw [show clightParameters LP64ClightContext.context count =
          countedClightParameters LP64ClightContext.context from ite_eq_right count_ne,
        show incrementArgumentValues count read.targetValue =
          [read.targetValue, .long (UInt64.ofNat count)] from ite_eq_right count_ne]
      exact
        ClightSemantics.EvalExprList.cons read.evaluation
          (read.toTargetRead.objectPointerCast
            objectType)
          (ClightSemantics.EvalExprList.cons
            (evalEmittedNatLiteral _ _ _ _ _ count)
            (emittedNatLiteralSizeCast_of_lt program runtime memory count fit)
            (ClightSemantics.EvalExprList.nil
              (model := clightModel program runtime) (locals := targetLocals)
              (temps := targetTemps) (memory := memory)))

/-- A tagged word is odd. -/
theorem taggedWord_mod_two (payload : Nat) : taggedWord payload % 2 = 1 := by
  apply UInt64.toNat_inj.mp
  simp [taggedWord, UInt64.toNat_mod, UInt64.toNat_ofNat]

/-- A value related to a tagged scalar is its tagged word. -/
theorem ValueRelation.eq_long_of_tagged
    {blocks : SourceAddress → Block}
    {payload : Nat}
    {target : Value}
    (relation : ValueRelation blocks (.tagged payload) target) :
    target = .long (taggedWord payload) := by
  cases relation
  rfl

/-- A store into a block outside `reserved` keeps the `reserved` blocks. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.store
    {reserved : Block → Prop}
    {memory stored : Memory.State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (unreserved : ¬ reserved block)
    (storedEquation : memory.store chunk block offset value = some stored) :
    memory.PreservesReservedBlocks reserved stored where
  frontierMonotone := by
    rw [Memory.State.nextBlock_store storedEquation]
    exact Nat.le_refl _
  agrees observed member :=
    Memory.State.store_agreesAt_of_ne
      (fun equal : observed = block => unreserved (equal ▸ member)) storedEquation

/--
The count write of an increment keeps every block set `reserved` that the world avoids: it writes
at most the block of the heap object the source value names, an address below the source frontier.
-/
theorem IncrementTarget.preservesReservedBlocks
    {allocation : BlockAllocation}
    {reserved : Block → Prop}
    {sourceValue : CertiLean.Runtime.Value}
    {n : USize}
    {memory laterMemory : Memory.State}
    (avoids : allocation.embedding.Avoids reserved)
    (below : ∀ address, sourceValue = .heap address → address < allocation.sourceNext)
    (effect : IncrementTarget allocation sourceValue n memory laterMemory) :
    memory.PreservesReservedBlocks reserved laterMemory := by
  cases sourceValue with
  | heap address =>
      obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
      · exact Memory.State.PreservesReservedBlocks.store (avoids address (below address rfl)) stored
      · exact Memory.State.PreservesReservedBlocks.refl reserved _
  | _ =>
      have laterEq : laterMemory = memory := effect
      subst laterEq
      exact Memory.State.PreservesReservedBlocks.refl reserved laterMemory

/--
Under a runtime that includes the reference-count layer, a nonpersistent source increment by
`count ≤ LEAN_RC_INC_MAX` of a related value, at a state where `CountsReady 0` holds, has a
matching call of the selected runtime function (`lean_inc` or `lean_inc_ref` for count 1,
`lean_inc_n` or `lean_inc_ref_n` otherwise) on `incrementArgumentValues count`, for every count of
the object. After the call the generated-function state relation holds of the incremented source
state, the memory effect is a count write outside the local frame, `CountsReady 0` holds
(`CountsReady.increment_zero`; it accepts stuck objects, and a count without room becomes
`RefCount.stuck`), every block set that the world avoids is preserved, and every further entry
premise kept by the pair of the increment and its count write (`KeepsIncrementZero`) holds after
the call when it holds before.
-/
theorem exists_incrementCount_externalCall
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {runtime : Runtime.Interface}
    {targetLocals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {sourceState laterState : Runtime.State}
    {targetMemory : Memory.State}
    {sourceValue : Runtime.Value}
    {targetValue : Value}
    {count : Nat}
    {check : Bool}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (relation :
      GeneratedFunctionStateRelation ids composites targetLocals allocation
        sourceState targetMemory)
    (step :
      CertiLean.Runtime.Increment sourceValue count check false sourceState
        laterState)
    (valueRelated : allocation.ValueRelation sourceValue targetValue)
    (small : count ≤ 0x10000)
    (counts : CountsReady 0 allocation sourceState targetMemory) :
    ∃ laterMemory,
      runtime.externalCall
          (selectedExternalCertificate LP64ClightContext.context count check).external
          (incrementArgumentValues count targetValue) targetMemory runtime.emptyTrace
          .undefined laterMemory ∧
        GeneratedFunctionStateRelation ids composites targetLocals allocation
          laterState laterMemory ∧
        CountWrite targetLocals targetMemory laterMemory ∧
        CountsReady 0 allocation laterState laterMemory ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        ∀ premise, KeepsIncrementZero premise →
          premise allocation sourceState targetMemory →
            premise allocation laterState laterMemory := by
  have finish :
      ∀ (n : USize), n.toNat = count →
        ∀ laterMemory,
          IncrementTarget allocation sourceValue n targetMemory laterMemory →
            GeneratedFunctionStateRelation ids composites targetLocals allocation
                laterState laterMemory ∧
              CountWrite targetLocals targetMemory laterMemory ∧
              CountsReady 0 allocation laterState laterMemory ∧
              (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
                targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
              ∀ premise, KeepsIncrementZero premise →
                premise allocation sourceState targetMemory →
                  premise allocation laterState laterMemory := by
    intro n nEq laterMemory effect
    have nSmall : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
      rw [USize.le_iff_toNat_le, nEq, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
      exact small
    have countedStep :
        CertiLean.Runtime.Increment sourceValue n.toNat check false
          sourceState laterState := by
      rw [nEq]
      exact step
    obtain ⟨state, write⟩ := relation.increment nSmall countedStep effect
    have laterCounts := counts.increment_zero relation.runtime nSmall countedStep effect
    refine
      ⟨state, write, laterCounts, fun reserved avoids => ?_,
        fun _ keeps holds => keeps relation.runtime nSmall countedStep effect holds⟩
    refine IncrementTarget.preservesReservedBlocks avoids ?_ effect
    intro address valueEq
    subst valueEq
    cases step with
    | heap lookup => exact relation.runtime.heapAddressBelow lookup
  have embedded : EmbeddedValueRelation allocation.embedding sourceValue targetValue :=
    valueRelated
  have counted :
      count ≠ 1 →
        (selectedExternalCertificate LP64ClightContext.context count check).external =
          RefCountRuntimeLayer.countedExternal LP64ClightContext.context
            (countedOperation check) := by
    intro count_ne
    simp [selectedExternalCertificate, NamedVoidExternal.ofExternalFunction, operation,
      clightParameters, count_ne,
      RefCountRuntimeLayer.countedExternal, countedClightParameters]
    rfl
  have smallWord : count < 2 ^ 32 := by omega
  cases step with
  | taggedChecked payload =>
      have targetEq := ValueRelation.eq_long_of_tagged embedded.representation
      subst targetEq
      refine ⟨targetMemory, ?_,
        finish (UInt64.ofNat count).toUSize (toNat_toUSize_ofNat smallWord) targetMemory rfl⟩
      by_cases count_eq : count = 1
      · subst count_eq
        exact includes.call (.taggedInc (taggedWord_mod_two payload))
      · rw [counted count_eq,
          show incrementArgumentValues count (.long (taggedWord payload)) =
            [.long (taggedWord payload), .long (UInt64.ofNat count)] from
            ite_eq_right count_eq]
        exact includes.call (.taggedIncN (taggedWord_mod_two payload))
  | @heap object address _ _ _ lookup =>
      have targetEq := (EmbeddedValueRelation.heap_iff.mp embedded).2
      subst targetEq
      obtain ⟨⟨_, read, countEncodes⟩, _, writable⟩ := counts address object lookup
      by_cases count_eq : count = 1
      · subst count_eq
        have one : (1 : USize).toNat = 1 := USize.toNat_one
        obtain ⟨laterMemory, increment⟩ :=
          RefCountRuntimeLayer.exists_incrementMemory_of_encodes read countEncodes writable
        refine
          ⟨laterMemory, includes.call (.heapInc ?_ increment),
            finish 1 one laterMemory increment⟩
        cases check
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have nEq := toNat_toUSize_ofNat smallWord
        obtain ⟨laterMemory, increment⟩ :=
          RefCountRuntimeLayer.exists_incrementMemory_of_encodes read countEncodes writable
        refine ⟨laterMemory, ?_, finish _ nEq laterMemory increment⟩
        rw [counted count_eq,
          show incrementArgumentValues count (.pointer (allocation.embedding address) Offset.zero) =
            [.pointer (allocation.embedding address) Offset.zero, .long (UInt64.ofNat count)] from
            ite_eq_right count_eq]
        refine includes.call (.heapIncN ?_ increment)
        cases check
        · exact Or.inr rfl
        · exact Or.inl rfl

/--
`CountsFit headroom source`: every count of the heap of `source` has room for increments by
`headroom` in total (`RefCount.IncrementFits`). A stuck count has room for every increment, so
`CountsFit` accepts stuck objects; the floors (`CountsAbove`) exclude them.
-/
def CountsFit (headroom : Nat) (source : Runtime.State) : Prop :=
  ∀ address object, source.heap address = some object →
    object.header.references.IncrementFits headroom

namespace CountsFit

/-- Room for increments by `headroom` in total is room for every smaller total. -/
theorem mono {headroom smaller : Nat} {source : Runtime.State}
    (fits : CountsFit headroom source) (le : smaller ≤ headroom) : CountsFit smaller source :=
  fun address object lookup => (fits address object lookup).mono le

/-- `CountsReady headroom` gives the room of its counts. -/
theorem of_countsReady {headroom : Nat} {allocation : BlockAllocation} {source : Runtime.State}
    {memory : Memory.State} (counts : CountsReady headroom allocation source memory) :
    CountsFit headroom source :=
  fun address object lookup => (counts address object lookup).2.1

/-- `CountsFit` depends on the heap only. -/
theorem of_heap_eq {headroom : Nat} {source later : Runtime.State}
    (fits : CountsFit headroom source) (heap_eq : later.heap = source.heap) :
    CountsFit headroom later := by
  intro address object lookup
  rw [heap_eq] at lookup
  exact fits address object lookup

/-- Writing a local keeps the heap, so it keeps `CountsFit`. -/
theorem write {headroom : Nat} {source : Runtime.State} (fits : CountsFit headroom source)
    (fvarId : FVarId) (value : Runtime.Value) : CountsFit headroom (source.write fvarId value) :=
  fits

/-- Replacing the object at `address` by one whose count has room for `headroom` keeps
`CountsFit headroom`. -/
theorem replaceObject {headroom : Nat} {source : Runtime.State}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (fits : CountsFit headroom source)
    (replaced : object.header.references.IncrementFits headroom) :
    CountsFit headroom (source.replaceObject address object) := by
  intro candidate found lookup
  change (if candidate = address then some object else source.heap candidate) = some found
    at lookup
  split at lookup
  · cases lookup
    exact replaced
  · exact fits candidate found lookup

/-- Allocating an object keeps room for increments by `headroom` in total when the count of the
new object has it: the new object is the only one whose lookup changes. For every state and
object. -/
theorem allocate {headroom : Nat} {source : Runtime.State} {object : Runtime.HeapObject}
    (fits : CountsFit headroom source)
    (room : object.header.references.IncrementFits headroom) :
    CountsFit headroom (source.allocate object).1 := by
  intro address found lookup
  by_cases same : address = source.next
  · subst same
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    exact Option.some.inj lookup ▸ room
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup source _ address same] at lookup
    exact fits address found lookup

/-- An increment by `count` from room for `headroom + count` leaves room for `headroom`. -/
theorem increment {headroom count : Nat} {value : Runtime.Value} {check persistent : Bool}
    {source later : Runtime.State} (fits : CountsFit (headroom + count) source)
    (step : CertiLean.Runtime.Increment value count check persistent source later) :
    CountsFit headroom later := by
  cases step with
  | persistent => exact fits.mono (Nat.le_add_right headroom count)
  | taggedChecked => exact fits.mono (Nat.le_add_right headroom count)
  | heap lookup =>
      have own := fits _ _ lookup
      rw [Nat.add_comm] at own
      exact (fits.mono (Nat.le_add_right headroom count)).replaceObject
        (CertiLean.Runtime.RefCount.IncrementFits.increment own)

/-- An increment keeps `CountsFit 0` at every count: an increment never spends room 0
(`RefCount.IncrementFits.increment_zero`). -/
theorem incrementZero {count : Nat} {value : Runtime.Value} {check persistent : Bool}
    {source later : Runtime.State} (fits : CountsFit 0 source)
    (step : CertiLean.Runtime.Increment value count check persistent source later) :
    CountsFit 0 later := by
  cases step with
  | persistent => exact fits
  | taggedChecked => exact fits
  | heap => exact fits.replaceObject (CertiLean.Runtime.RefCount.IncrementFits.increment_zero _ _)

/-- A non-final decrement keeps `CountsFit`: the count it changes gets smaller. -/
theorem decrementNonfinal {headroom : Nat} {value : Runtime.Value} {check persistent : Bool}
    {knownObjects : Option Nat} {source later : Runtime.State} (fits : CountsFit headroom source)
    (step :
      CertiLean.Runtime.DecrementNonfinal value check persistent knownObjects source later) :
    CountsFit headroom later := by
  cases step with
  | persistent => exact fits
  | taggedChecked => exact fits
  | heap lookup decrement =>
      exact fits.replaceObject ((fits _ _ lookup).decrementNonfinal decrement)

end CountsFit

/--
`CountsAbove floor source`: every local `x` with `0 < floor x` that `source`
binds to a heap object names an object whose count is single-threaded and
above `floor x`. The zero floor constrains nothing.
-/
def CountsAbove (floor : FVarId → Nat) (source : Runtime.State) : Prop :=
  ∀ fvarId address, 0 < floor fvarId →
    source.read fvarId = some (.heap address) →
      ∃ object references,
        source.heap address = some object ∧
          object.header.references = .singleThreaded references ∧
            floor fvarId < references

namespace CountsAbove

/-- The zero floor holds of every source state. -/
theorem zero (source : Runtime.State) : CountsAbove (fun _ => 0) source :=
  fun _ _ positive => absurd positive (Nat.lt_irrefl 0)

/-- A pointwise lower floor holds wherever a higher one does. -/
theorem mono {floor lower : FVarId → Nat} {source : Runtime.State}
    (above : CountsAbove floor source)
    (le : ∀ fvarId, lower fvarId ≤ floor fvarId) :
    CountsAbove lower source := by
  intro fvarId address positive read
  obtain ⟨object, references, lookup, single, gt⟩ :=
    above fvarId address (Nat.lt_of_lt_of_le positive (le fvarId)) read
  exact ⟨object, references, lookup, single, Nat.lt_of_le_of_lt (le fvarId) gt⟩

/--
Replacing the count of the object at `address` keeps a lower floor `lower`
when, for every local whose `lower` floor is positive, a single-threaded old
count `n` above its old floor becomes a single-threaded count above its
`lower` floor.
-/
theorem replaceObject {floor lower : FVarId → Nat} {source : Runtime.State}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {references : CertiLean.Runtime.RefCount}
    (above : CountsAbove floor source)
    (lookup : source.heap address = some object)
    (le : ∀ fvarId, lower fvarId ≤ floor fvarId)
    (replaced :
      ∀ fvarId n, 0 < lower fvarId →
        object.header.references = .singleThreaded n → floor fvarId < n →
          ∃ m, references = .singleThreaded m ∧ lower fvarId < m) :
    CountsAbove lower
      (source.replaceObject address (object.withReferences references)) := by
  intro fvarId candidate positive read
  have sourceRead : source.read fvarId = some (.heap candidate) := by
    simpa only [CertiLean.Runtime.State.replaceObject_read] using read
  obtain ⟨found, n, foundLookup, single, gt⟩ :=
    above fvarId candidate (Nat.lt_of_lt_of_le positive (le fvarId))
      sourceRead
  by_cases same : candidate = address
  · subst same
    obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
    obtain ⟨m, replacedEq, replacedGt⟩ := replaced fvarId n positive single gt
    exact
      ⟨found.withReferences references, m,
        by simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert], replacedEq,
        replacedGt⟩
  · exact
      ⟨found, n,
        by simp [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, same,
          foundLookup],
        single, Nat.lt_of_le_of_lt (le fvarId) gt⟩

/-- An increment of an object with room for it (`RefCount.IncrementFits`) keeps every floor: it
only raises the count it changes. Without room the count becomes `stuck`, which `CountsAbove`
excludes. -/
theorem increment {floor : FVarId → Nat} {value : Runtime.Value}
    {count : Nat} {check persistent : Bool} {source later : Runtime.State}
    (above : CountsAbove floor source)
    (step :
      CertiLean.Runtime.Increment value count check persistent source
        later)
    (room : CountsFit count source) :
    CountsAbove floor later := by
  cases step with
  | persistent => exact above
  | taggedChecked => exact above
  | heap lookup =>
      have fits := room _ _ lookup
      refine above.replaceObject lookup (fun _ => Nat.le_refl _) ?_
      intro fvarId n _ single gt
      rw [single] at fits
      refine ⟨n + count, ?_, Nat.lt_of_lt_of_le gt (Nat.le_add_right n count)⟩
      rw [single]
      exact CertiLean.Runtime.RefCount.increment_singleThreaded_of_lt fits

/--
A non-final decrement lowers every floor by one: it lowers at most one count,
by one.
-/
theorem decrementNonfinal {floor : FVarId → Nat} {value : Runtime.Value}
    {check persistent : Bool} {knownObjects : Option Nat}
    {source later : Runtime.State}
    (above : CountsAbove floor source)
    (step :
      CertiLean.Runtime.DecrementNonfinal value check persistent
        knownObjects source later) :
    CountsAbove (fun fvarId => floor fvarId - 1) later := by
  cases step with
  | persistent => exact above.mono (fun _ => Nat.sub_le _ _)
  | taggedChecked => exact above.mono (fun _ => Nat.sub_le _ _)
  | heap lookup decrement =>
      refine above.replaceObject lookup (fun _ => Nat.sub_le _ _) ?_
      intro fvarId n positive single gt
      have positiveFloor : 0 < floor fvarId - 1 := positive
      rw [single] at decrement
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      simp only [CertiLean.Runtime.RefCount.decrementNonfinal,
        Option.some.injEq] at decrement
      exact ⟨k + 1, decrement.symm, show floor fvarId - 1 < k + 1 by omega⟩

end CountsAbove

/--
`FactLocatedRecursive … headroom fact code` is `LocatedRecursive … code` with
the further entry premises `CountsReady headroom allocation sourceState
targetMemory` on the entry allocation, source state and target memory, and
`fact sourceState` on the source state: `LocatedRecursiveWith` with no root frame
and no invariant at these two entry premises (`withEntryPremises`).
`CountedLocatedRecursive` is the case `fact = CountsAbove floor`.
-/
def FactLocatedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (headroom : Nat)
    (fact : Runtime.State → Prop)
    (code : Code .impure) : Prop :=
  LocatedRecursiveWith none none program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation sourceJoins sourceResult
    (ResultRelation program runtime primitives
      projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
    code (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState])

/--
`CountedLocatedRecursive … headroom floor code` is `FactLocatedRecursive`
at the fact `CountsAbove floor`: the entry premises are `CountsReady headroom
world sourceState targetMemory` and `CountsAbove floor sourceState`.
-/
abbrev CountedLocatedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (headroom : Nat)
    (floor : FVarId → Nat)
    (code : Code .impure) : Prop :=
  FactLocatedRecursive program runtime primitives projectionIds directContext
    lowered functionContinuation executionContinuation targetLocals rootAllocation
    sourceJoins sourceResult headroom (CountsAbove floor) code

/--
A recursive simulation of `code` is a counted one at every headroom and
floor: it ignores the `CountsReady` and `CountsAbove` premises.
-/
theorem CountedLocatedRecursive.of_locatedRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    (headroom : Nat)
    (floor : FVarId → Nat)
    (recursive :
      LocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult code) :
    CountedLocatedRecursive program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult headroom floor code :=
  LocatedRecursiveWith.append_entryPremises
    [CountsReady headroom, fun _ sourceState _ => CountsAbove floor sourceState] @recursive

namespace LocatedEntryRelation

/--
One step of a nonpersistent increment `inc x n c false` by any `n ≤ LEAN_RC_INC_MAX`, for every
result relation, under any runtime that includes the reference-count layer. From a located entry
of the `inc` at `targetMemory` where `CountsReady 0` holds, a typed source state and a source
increment of the value of `x` to `laterState`, for every count of the object, there is a memory
`laterMemory` after the emitted call of the selected `lean_inc` or `lean_inc_ref` (`n = 1`) or
`lean_inc_n` or `lean_inc_ref_n` (otherwise) at which the located entry of `next`, `CountsReady 0`
and the source typing hold in the same world. `CountsReady 0` accepts stuck objects, and a count
without room for `n` becomes `RefCount.stuck`; from `CountsReady (headroom + n)` the callers get
`CountsReady headroom` after the step by `CountsFit.increment`. The call keeps every set of blocks that the world avoids:
it writes only the count of a heap object (`exists_incrementCount_externalCall`), and it keeps
every further entry premise that the pair of the increment and its count write keeps
(`KeepsIncrementZero`). Every recursive simulation of `next` from there, for any result relation
and source result, extends to one of the
`inc` from `targetMemory`. `checkedProgramInput` fixes the checked program, `header` the ownership
declarations of the runtime header, `directTarget` the emitter target and `functionNames` the
function's emitted names.
-/
theorem exists_incrementStep
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {value : Runtime.Value}
    (small : count ≤ 0x10000)
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.inc objectId count check false next) clightTail root)
    (counts : CountsReady 0 allocation sourceState targetMemory)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueRead : (Runtime.model primitives).read sourceState objectId = some value)
    (step :
      CertiLean.Runtime.Increment value count check false sourceState laterState) :
    ∃ laterMemory,
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps allocation
          laterMemory sourceJoins laterState next clightTail root ∧
        CountsReady 0 allocation laterState laterMemory ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ premise, KeepsIncrementZero premise →
          premise allocation sourceState targetMemory →
            premise allocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.inc objectId count check false next)
                sourceResult clightTail) := by
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain
      ⟨incrementStatement, childStatements, incrementEmission,
        childEmission, parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentIncrement
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    NatLiteralTargetSupport.toCompatibility NatLiteralTargetSupport.lp64
      directTarget
  rcases
      loweringCertificate_of_emission compatibility header
        (read.toCapturedLocalRead (primitives := primitives)) count check
        incrementEmission with
    ⟨lowering⟩
  have incrementStatement_eq :
      incrementStatement =
        .expression
          (.call lowering.surfaceFunction lowering.surfaceArguments .void) :=
    Except.ok.inj (incrementEmission.symm.trans lowering.emission)
  subst incrementStatement
  have evaluates :=
    incrementArguments_evaluate read lowering.arguments lowering.objectType
      (by omega)
  obtain ⟨laterMemory, call, laterRelation, write, laterCounts, callFrame, keeps⟩ :=
    exists_incrementCount_externalCall includes located.entry.invariant.state step
      read.valueRelated small counts
  refine
    ⟨laterMemory,
      located.afterIncrement step write laterRelation parentEmission childEmission
        lowering.lowerFunction lowering.lowerArguments,
      laterCounts,
      sourceTyped.ofReads (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step),
      callFrame, keeps, ?_⟩
  intro resultRelation sourceResult child
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let selected := selectedExternalCertificate LP64ClightContext.context count check
  let target :=
    resolvedOwnershipTarget (temps := targetTemps)
      certified header globalLaws (functionClassification program runtime) count check
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (functionNames.ownershipIdentifierAbsent header count check)))
  have classify :
      (clightModel program runtime).classifyFunction
          lowering.clightFunction.typeOf =
        some
          (clightParameters LP64ClightContext.context count, .void,
            Clight.defaultCallingConvention) := by
    simpa [lowering.clightFunction_eq, Clight.Expr.typeOf] using
      target.target.classify
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps targetMemory lowering.clightFunction
        target.target.functionValue := by
    simpa [lowering.clightFunction_eq] using target.target.evaluateFunction
  have findFunction :
      (clightModel program runtime).findFunction
          target.target.functionValue =
        some
          (.external selected.external
            (clightParameters LP64ClightContext.context count) .void
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq]
    exact congrArg some selected.fundef_eq
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.nonpersistentIncrement
      valueRead step lowering.emission lowering.lowerFunction
      lowering.lowerArguments child.simulation classify evaluateFunction
      evaluates findFunction call
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .increment resources
    }⟩

end LocatedEntryRelation

namespace LocatedRoot

/--
`body_of_located` for a fact-carrying recursive simulation: for an emitted
function whose body `code` emits no join points, entered at its exact located root with a typed
source state whose heap objects satisfy `CountsReady headroom` in the entry world and memory
and which satisfies `fact`, a `FactLocatedRecursive` simulation of `code` at `fact` gives every
source execution of `code` with result `sourceResult` an exact generated-body certificate for
that `sourceResult`.
-/
theorem body_of_factRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      FactLocatedRecursive program runtime primitives projectionIds
        directContext lowered continuation continuation entryLocals rootAllocation
        sourceJoins sourceResult headroom fact code)
    (counts : CountsReady headroom allocation sourceState outerMemory)
    (holds : fact sourceState)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located =>
    recursive located counts holds sourceTyped rootExtension sourceExecution

end LocatedRoot

end CertiLean.CompCert.V318.Concrete.Runtime
