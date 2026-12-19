/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.DecrementRefinement
import CertiLean.Runtime.RefCount.KeptFields
import CertiLean.Simulation.Concrete.Data.GetRc
import CertiLean.Simulation.Concrete.IsScalar

/-!
# The non-final `dec x` step on the concrete model

The pieces of the simulation of a nonpersistent `dec x 1 c false none; next` whose object
count stays above zero, for both emitted forms `lean_dec_ref(x)` (`c = false`) and
`lean_dec(x)` (`c = true`):

* `CertiLean.Exec.decrement_iff`: a source execution of a `dec` is a read of its
  variable, one runtime decrement, and an execution of the continuation;
* `CertiLean.Runtime.SynchronousRelease.decrementNonfinal_of_not_final`
  (`Runtime/RefCount/KeptFields.lean`): on the source side, the synchronous release of one heap
  object whose count is not final, such as a count field `rc` above 1
  (`RefCount.Final.encodes_eq`), is the non-final decrement `DecrementNonfinal` of that object;
* `GeneratedMain.Clight1Execution.RefCount.unaryVoidCall_steps`: the call statement `f(a)`
  runs as one complete internal call of a Clight1 function of type `void (lean_object *)`;
  `DecRef.unaryVoidCall_steps_of_member` is its concrete instance, when the program defines
  `f` and the caller's locals do not bind it;
* `GeneratedMain.Clight1Execution.RefCount.DecHeapExecution.callee` and
  `DecScalarExecution.callee` (both structures extend the entry `DecEntryExecution` up to the
  branch `!t`): one complete call of the Clight1 `lean_dec` whose
  `lean_is_scalar` test fails and whose inner `lean_dec_ref` call is given, and one whose
  test succeeds; `DecRef.exists_decHeapExecution` builds the first on the concrete model for
  a heap pointer whose count is above 1 and `DecRef.exists_decHeapZeroExecution` for one whose
  count is 0 (a persistent object: the inner `lean_dec_ref` reads 0 twice and returns), when
  the runtime answers `lean_is_scalar` with 0 on that pointer, and
  `DecRef.exists_decScalarExecution` the second on a tagged word, when the runtime is
  `IsScalarRuntimeLayer.extend base`;
* `AllocationLexicalEntry.decrementNext` and
  `LocatedEntryRelation.afterDecrement`: a located entry of the `dec`
  advances to a located entry of `next` through a count write outside the local frame
  (or none), followed by target-only activity that preserves every existing block, in a
  world that extends the earlier one;
  `LocatedEntryRelation.exists_nonfinalDecrementStep` composes it with the
  count write of a heap object whose count `rc` is above 1 and a given target call that
  preserves every block of the written memory, and keeps every valid set of blocks that the
  world avoids (`Memory.State.PreservesReservedBlocks.store`);
* `DecRef.decrementCall_lowering` identifies the lowered designator of the emitted call
  with the Clight1 `lean_dec_ref` or `lean_dec` of the release chain, and
  `SourceStateTyped.surfaceType_of_object` gives the argument its
  object-pointer type;
* `exists_nonfinalDecRefStep` and `exists_nonfinalDecStep`: the non-final step of a
  nonpersistent `dec x 1 false false none`, and of `dec x 1 true false none` on the runtime
  `IsScalarRuntimeLayer.extend base`, from `CountsAbove floor` to
  `CountsAbove (fun y => floor y - 1)` when `0 < floor x`; `countedDecRecursive` and
  `countedCheckedDecRecursive` (`Heap/Counted.lean`) extend counted recursive simulations by them;
  `CountsAbove floor` gives the count of a heap object above 1. Their steps for every result
  relation, with the frame of the call, are `exists_nonfinalDecRefStep` and
  `exists_nonfinalDecStep`.

A persistent `dec x n c true k` emits no statement: its located entry is one of `next` at the
same state and memory (`LocatedEntryRelation.afterPersistent`, for the persistent `inc` too), and
`RecursiveBasicBlockSimulation.persistentDecrement` extends every recursive simulation of `next`
to it, given the source step.
-/

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.InternalExecution

/-- The Clight1 `lean_dec_ref` has the type `void (lean_object *)`. -/
theorem decRefFunction_type (ids : CtorReleaseHeaderClight.Identifiers) :
    ClightSemantics.functionType (DataRuntimeHeaderClight.decRefFunction ids) =
      ids.projection.unaryFunctionType .void :=
  rfl

/-- The Clight1 `lean_dec` has the type `void (lean_object *)`. -/
theorem decFunction_type (ids : CtorReleaseHeaderClight.Identifiers) :
    ClightSemantics.functionType (DataRuntimeHeaderClight.decFunction ids) =
      ids.projection.unaryFunctionType .void :=
  rfl

/--
The call statement `f(a)` of a Clight1 function `function` of type `void (lean_object *)`
runs as one complete internal call of `function`: when `f` resolves to `function` and `a`
evaluates to `objectValue`, a complete call on `objectValue` takes the statement to `skip`
with the caller's locals and temporaries and the call's final memory.
-/
theorem unaryVoidCall_steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {identifier : Clight.Ident}
    {function caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory finalMemory : model.Memory}
    {argument : Clight.Expr}
    {objectValue : model.Value}
    (functionType :
      ClightSemantics.functionType function =
        ids.projection.unaryFunctionType .void)
    (classify :
      model.classifyFunction
          (Clight.Expr.variable identifier
            (ids.projection.unaryFunctionType .void)).typeOf =
        some
          ([ids.projection.objectPointerType], .void,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionExecution.Resolution model locals memory identifier
        (ids.projection.unaryFunctionType .void) function)
    (arguments :
      ClightSemantics.EvalExprList model locals temps memory [argument]
        [ids.projection.objectPointerType] [objectValue])
    (callee :
      CtorReleaseExecution.UnaryVoidInternalCalleeExecution model functionEntry
        function objectValue locals temps memory finalMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.call none
          (.variable identifier (ids.projection.unaryFunctionType .void))
          [argument])
        continuation locals temps memory)
      (model.emptyTrace :: callee.traces)
      (.executing caller .skip continuation locals temps finalMemory) := by
  clight_steps [classify, resolution.evaluation temps, arguments,
    resolution.findFunction, functionType, callee.execute caller continuation]

/-! ## `lean_dec` -/

/--
The Clight1 call `t = lean_is_scalar(o)` of `lean_dec` runs to `skip` and stores the helper's
answer `isScalarValue` in the call temporary.
-/
theorem isScalarCall_steps {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers} {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model} {entryMemory : model.Memory}
    {objectValue isScalarValue : model.Value}
    (parameter :
      LocalRead model locals entryMemory ids.projection.objectParameter
        ids.projection.objectPointerType objectValue)
    (argumentCast :
      model.cast objectValue ids.projection.objectPointerType
          ids.projection.objectPointerType entryMemory =
        some objectValue)
    (classifyIsScalar :
      model.classifyFunction
          (CtorReleaseHeaderClight.isScalarFunctionExpression ids).typeOf =
        some
          ([ids.projection.objectPointerType],
            CtorReleaseHeaderClight.uint8Type, Clight.defaultCallingConvention))
    (isScalarResolution :
      LeanObjectTagClight.GlobalFundefResolution model locals entryMemory ids.isScalar
        (CtorReleaseHeaderClight.isScalarFundef ids))
    (scalarTest :
      model.externalCall AdaptedHeader.isScalar [objectValue] entryMemory
        model.emptyTrace isScalarValue entryMemory)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing (DataRuntimeHeaderClight.decFunction ids) (isScalarCall ids)
        continuation locals temps entryMemory)
      (model.emptyTrace :: AdaptedHeader.isScalarTraces model)
      (.executing (DataRuntimeHeaderClight.decFunction ids) .skip continuation locals
        (temps.set ids.projection.callTemporary isScalarValue) entryMemory) := by
  clight_steps [classifyIsScalar, isScalarResolution.evaluation temps,
    objectArgumentList (temps := temps) parameter argumentCast,
    isScalarResolution.findFunction, scalarTest]

/-- The branch condition `!t` of `lean_dec` evaluates to the negation of the stored answer. -/
theorem notScalarCondition_eval {model : ClightSemantics.Model}
    {ids : CtorReleaseHeaderClight.Identifiers} {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model} {memory : model.Memory}
    {isScalarValue notScalarValue : model.Value}
    (logicalNot :
      model.unary .notBool isScalarValue CtorReleaseHeaderClight.uint8Type memory =
        some notScalarValue) :
    ClightSemantics.EvalExpr model locals
      (temps.set ids.projection.callTemporary isScalarValue) memory
      (.unary .notBool (CtorReleaseHeaderClight.scalarCondition ids)
        CtorReleaseHeaderClight.signedIntType)
      notScalarValue :=
  .unary (.temp (by simp [ClightSemantics.TempEnvironment.set])) logicalNot

/--
The entry of a Clight1 call of `lean_dec` on `o` up to its branch, shared by the heap and the
scalar paths: enter the function with the locals `locals` and temporaries `temps`, read `o`
(`objectValue`) from its parameter, call the external `lean_is_scalar` on it with the answer
`isScalarValue`, and negate that answer to `notScalarValue`, for every model, function entry and
identifiers.
-/
structure DecEntryExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue isScalarValue notScalarValue : model.Value)
    (initialMemory entryMemory : model.Memory) :
    Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (DataRuntimeHeaderClight.decFunction ids) [objectValue]
      initialMemory locals temps entryMemory
  parameter :
    LocalRead model locals entryMemory ids.projection.objectParameter
      ids.projection.objectPointerType objectValue
  callTemporary_ne_objectParameter :
    ids.projection.callTemporary ≠ ids.projection.objectParameter
  argumentCast :
    model.cast objectValue ids.projection.objectPointerType
        ids.projection.objectPointerType entryMemory =
      some objectValue
  classifyIsScalar :
    model.classifyFunction
        (CtorReleaseHeaderClight.isScalarFunctionExpression ids).typeOf =
      some
        ([ids.projection.objectPointerType],
          CtorReleaseHeaderClight.uint8Type, Clight.defaultCallingConvention)
  isScalarResolution :
    LeanObjectTagClight.GlobalFundefResolution model locals entryMemory ids.isScalar
      (CtorReleaseHeaderClight.isScalarFundef ids)
  scalarTest :
    model.externalCall AdaptedHeader.isScalar [objectValue] entryMemory
      model.emptyTrace isScalarValue entryMemory
  logicalNot :
    model.unary .notBool isScalarValue CtorReleaseHeaderClight.uint8Type
        entryMemory =
      some notScalarValue

/--
The Clight1 heap path through `lean_dec`: its entry (`DecEntryExecution`: enter the function and
call the external `lean_is_scalar` on `o`), the branch `!t` taken, and one complete internal call
of `lean_dec_ref` on `o`.
-/
structure DecHeapExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue isScalarValue notScalarValue : model.Value)
    (initialMemory entryMemory decrementedMemory finalMemory : model.Memory) :
    Type
    extends DecEntryExecution model functionEntry ids objectValue isScalarValue
      notScalarValue initialMemory entryMemory where
  condition :
    model.boolValue notScalarValue CtorReleaseHeaderClight.signedIntType
        entryMemory =
      some true
  classifyDecRef :
    model.classifyFunction
        (CtorReleaseHeaderClight.decRefFunctionExpression ids).typeOf =
      some
        ([ids.projection.objectPointerType], .void,
          Clight.defaultCallingConvention)
  decRefResolution :
    InternalFunctionExecution.Resolution model locals entryMemory ids.decRef
      (ids.projection.unaryFunctionType .void)
      (DataRuntimeHeaderClight.decRefFunction ids)
  decRefCallee :
    CtorReleaseExecution.UnaryVoidInternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.decRefFunction ids) objectValue locals
      (temps.set ids.projection.callTemporary isScalarValue) entryMemory
      decrementedMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) decrementedMemory finalMemory

/-- The traces of one Clight1 heap-path call of `lean_dec`. -/
def decHeapTraces
    (model : ClightSemantics.Model)
    (isScalarTraces decRefTraces : List model.Trace) : List model.Trace :=
  model.emptyTrace ::
    (model.emptyTrace ::
        ((model.emptyTrace :: isScalarTraces) ++
          model.emptyTrace :: (model.emptyTrace :: model.emptyTrace :: decRefTraces)) ++
      [model.emptyTrace, model.emptyTrace])

/--
A Clight1 heap-path call of `lean_dec` runs from the call state to the caller's `skip` with the
traces `decHeapTraces`, the caller's locals and temporaries and the call's final memory
`finalMemory`.
-/
theorem DecHeapExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue isScalarValue notScalarValue : model.Value}
    {initialMemory entryMemory decrementedMemory finalMemory : model.Memory}
    (execution :
      DecHeapExecution model functionEntry ids objectValue isScalarValue
        notScalarValue initialMemory entryMemory decrementedMemory finalMemory)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.decFunction ids)) [objectValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (decHeapTraces model (AdaptedHeader.isScalarTraces model)
        execution.decRefCallee.traces)
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  have isScalarSteps :=
    isScalarCall_steps (functionEntry := functionEntry) (temps := execution.temps)
      execution.parameter execution.argumentCast execution.classifyIsScalar
      execution.isScalarResolution execution.scalarTest
  have conditionEvaluation :=
    notScalarCondition_eval (locals := execution.locals) (temps := execution.temps)
      (ids := ids) execution.logicalNot
  have decRefSteps :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.executing (DataRuntimeHeaderClight.decFunction ids) (decRefCall ids)
            continuation execution.locals
            (execution.temps.set ids.projection.callTemporary isScalarValue)
            entryMemory)
          (model.emptyTrace :: execution.decRefCallee.traces)
          (.executing (DataRuntimeHeaderClight.decFunction ids) .skip continuation
            execution.locals
            (execution.temps.set ids.projection.callTemporary isScalarValue)
            decrementedMemory) := fun continuation =>
    unaryVoidCall_steps (decRefFunction_type ids) execution.classifyDecRef
      execution.decRefResolution
      (objectArgumentList execution.parameter execution.argumentCast)
      execution.decRefCallee
  clight_steps [execution.entry,
    decFunction_body ids execution.callTemporary_ne_objectParameter,
    isScalarSteps, conditionEvaluation, execution.condition, decRefSteps,
    execution.freeLocals]

/-- One complete Clight1 heap-path call `lean_dec(o)`. -/
def DecHeapExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue isScalarValue notScalarValue : model.Value}
    {initialMemory entryMemory decrementedMemory finalMemory : model.Memory}
    (execution :
      DecHeapExecution model functionEntry ids objectValue isScalarValue
        notScalarValue initialMemory entryMemory decrementedMemory finalMemory)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    CtorReleaseExecution.UnaryVoidInternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.decFunction ids) objectValue callerLocals callerTemps
      initialMemory finalMemory where
  traces :=
    decHeapTraces model (AdaptedHeader.isScalarTraces model)
      execution.decRefCallee.traces
  execute := fun caller continuation =>
    execution.steps caller callerLocals callerTemps continuation

/--
The Clight1 scalar path through `lean_dec`: its entry (`DecEntryExecution`: enter the function
and call the external `lean_is_scalar` on `o`), the branch `!t` skipped, and the locals freed.
-/
structure DecScalarExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (objectValue isScalarValue notScalarValue : model.Value)
    (initialMemory entryMemory finalMemory : model.Memory) :
    Type
    extends DecEntryExecution model functionEntry ids objectValue isScalarValue
      notScalarValue initialMemory entryMemory where
  condition :
    model.boolValue notScalarValue CtorReleaseHeaderClight.signedIntType
        entryMemory =
      some false
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) entryMemory finalMemory

/-- The traces of one Clight1 scalar-path call of `lean_dec`. -/
def decScalarTraces
    (model : ClightSemantics.Model)
    (isScalarTraces : List model.Trace) : List model.Trace :=
  model.emptyTrace ::
    (model.emptyTrace ::
        ((model.emptyTrace :: isScalarTraces) ++ [model.emptyTrace, model.emptyTrace]) ++
      [model.emptyTrace, model.emptyTrace])

/--
A Clight1 scalar-path call of `lean_dec` runs from the call state to the caller's `skip`,
with the caller's locals and temporaries and the call's final memory.
-/
theorem DecScalarExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue isScalarValue notScalarValue : model.Value}
    {initialMemory entryMemory finalMemory : model.Memory}
    (execution :
      DecScalarExecution model functionEntry ids objectValue isScalarValue
        notScalarValue initialMemory entryMemory finalMemory)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.decFunction ids)) [objectValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (decScalarTraces model (AdaptedHeader.isScalarTraces model))
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  have isScalarSteps :=
    isScalarCall_steps (functionEntry := functionEntry) (temps := execution.temps)
      execution.parameter execution.argumentCast execution.classifyIsScalar
      execution.isScalarResolution execution.scalarTest
  have conditionEvaluation :=
    notScalarCondition_eval (locals := execution.locals) (temps := execution.temps)
      (ids := ids) execution.logicalNot
  clight_steps [execution.entry,
    decFunction_body ids execution.callTemporary_ne_objectParameter,
    isScalarSteps, conditionEvaluation, execution.condition,
    execution.freeLocals]

/-- One complete Clight1 scalar-path call `lean_dec(o)`. -/
def DecScalarExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {objectValue isScalarValue notScalarValue : model.Value}
    {initialMemory entryMemory finalMemory : model.Memory}
    (execution :
      DecScalarExecution model functionEntry ids objectValue isScalarValue
        notScalarValue initialMemory entryMemory finalMemory)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    CtorReleaseExecution.UnaryVoidInternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.decFunction ids) objectValue callerLocals callerTemps
      initialMemory finalMemory where
  traces := decScalarTraces model (AdaptedHeader.isScalarTraces model)
  execute := fun caller continuation =>
    execution.steps caller callerLocals callerTemps continuation

end CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace AllocationLexicalEntry

/--
Advance the lexical certificate of `dec x n c p k; next` to `next`, given the captured
reads after the decrement. The lowering state, target locals and temporaries, and
lexical tables are unchanged; the world and memory are those of the captured reads.
-/
def decrementNext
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
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.dec objectId count check persistent objects next) root)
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
    (CodeReadinessTransition.decrementNext
      (directContext := directContext)).source entry.ready
  cNamesReady :=
    (CodeReadinessTransition.decrementNext
      (directContext := directContext)).cNames entry.cNamesReady
  joinResolutionReady :=
    (CodeReadinessTransition.decrementNext
      (directContext := directContext)).joinResolution
      entry.joinResolutionReady
  jumpTypesReady :=
    (CodeReadinessTransition.decrementNext
      (directContext := directContext)).jumpTypes
      entry.jumpTypesReady
  selfCallsReady :=
    (CodeReadinessTransition.decrementNext
      (directContext := directContext)).selfCalls
      entry.selfCallsReady
  partialApplicationsReady :=
    (CodeReadinessTransition.decrementNext
      (directContext := directContext)).partialApplications
      entry.partialApplicationsReady
  objectRepresentationsReady :=
    (CodeReadinessTransition.decrementNext
      (directContext := directContext)).objectRepresentations
      entry.objectRepresentationsReady
  scalarBoxingReady :=
    ScalarBoxingReadiness.CodeReady.decrement_next entry.scalarBoxingReady
  history := entry.history
  spine := entry.spine.decrementNext
  localOrigins := entry.localOrigins
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  scalarJoinReadiness := entry.scalarJoinReadiness
  returnJoinReadiness := entry.returnJoinReadiness
  joinLocals := entry.joinLocals
  capturedReads := capturedReads

end AllocationLexicalEntry

namespace LocatedEntryRelation

section AfterDecrement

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

include program runtime projectionIds directContext function functionStringTable
    functionContinuation loweringState targetLocals targetTemps

/--
Advance a located entry of `dec x n c false k; next` through the generated void call
to the located entry of `next`. The source step keeps every local read
(`reads`). The target memory changes to `storedMemory`, which agrees with `targetMemory`
at every block of the local frame (`agree`; a count write outside the frame,
`CountWrite.agreesAt`, or a free of a heap block) and where the caller's locals keep their
allocation invariant (`storedLocals`), and then by activity that preserves every existing
block (`preservation`), to `laterMemory`. `laterAllocation` extends `allocation`, and `state` is the
generated-function state relation at `laterAllocation`, `laterState` and `laterMemory`. The
lowering state and temporaries are unchanged.
-/
theorem afterDecrement
    {allocation laterAllocation : BlockAllocation}
    {targetMemory storedMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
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
        sourceState (.dec objectId count check false objects next) clightTail root)
    (reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId)
    (agree :
      ∀ block, LocalBlock targetLocals block → targetMemory.AgreesAt storedMemory block)
    (storedLocals :
      Memory.LocalAllocationInvariant program.composites targetLocals storedMemory)
    (extension : allocation.Extends laterAllocation)
    (preservation : storedMemory.PreservesExistingBlocks laterMemory)
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals laterAllocation laterState laterMemory)
    (parentEmission :
      Direct.emitBasicBlock directContext
          (.dec objectId count check false objects next) =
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
      loweringState targetLocals targetTemps laterAllocation laterMemory sourceJoins
      laterState next clightTail root := by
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
          ⟨lexicalEntry.decrementNext
            ((lexicalEntry.capturedReads.frameAgrees reads agree).transport
              storedLocals extension preservation)⟩
          located.entry.invariant.returnsReady.decrement_next
          (located.entry.invariant.partialApplicationLocalsReady.mapCurrent
            (fun ⟨ready⟩ => ⟨ready.decrement_next⟩))
      checkedLowering := childRegion.checkedBasic
      declaredLocals :=
        DeclaredLocals.decrementNext located.entry.declaredLocals
    }
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

/--
Advance a located entry of a persistent reference-count instruction `code` (`persistent`), the
increment `inc x n c true; next` or the decrement `dec x n c true k; next`, to the located entry
of `next` at the same lowering state, temporaries, world, target memory and source state: the
emitter prints no statement for a persistent increment or decrement (`afterSilent`).
-/
theorem afterPersistent
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : CertiLean.Runtime.State}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (persistent :
      (∃ objectId count check, code = .inc objectId count check true next) ∨
        ∃ objectId count check objects, code = .dec objectId count check true objects next)
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState code clightTail root) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation targetMemory sourceJoins
      sourceState next clightTail root := by
  rcases persistent with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact located.afterSilent (by simp only [Direct.emitBasicBlock, ite_true])
      (by simp only [Direct.emitJoinPoints]) (fun entry => entry.incrementNext entry.capturedReads)
      ReturnReadiness.increment_next (·.mapCurrent fun ⟨ready⟩ => ⟨ready.increment_next⟩)
      DeclaredLocals.incrementNext
  · exact located.afterSilent (by simp only [Direct.emitBasicBlock, ite_true])
      (by simp only [Direct.emitJoinPoints]) (fun entry => entry.decrementNext entry.capturedReads)
      ReturnReadiness.decrement_next (·.mapCurrent fun ⟨ready⟩ => ⟨ready.decrement_next⟩)
      DeclaredLocals.decrementNext

end AfterDecrement

/--
A persistent decrement `dec x n c true k` extends a recursive simulation of its continuation
`next`, for any runtime model, result relation, source result and statement tail, to one of
`dec x n c true k; next` from the same target state, given a read of `x` and the runtime's
persistent decrement step to the source state of the simulation of `next`. The emitter prints no
statement for a persistent decrement (`Resources.persistentDecrement`).
-/
def _root_.CertiLean.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation.persistentDecrement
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
    {objects : Option Nat}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    {value : rt.Value}
    (valueRead : rt.read sourceState objectId = some value)
    (step : rt.decrement value count check true objects sourceState laterState)
    (child :
      RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        clightContext loweringState functionEntry function continuation targetLocals targetTemps
        targetMemory sourceJoins laterState next sourceResult clightTail) :
    RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext clightContext
      loweringState functionEntry function continuation targetLocals targetTemps targetMemory
      sourceJoins sourceState (.dec objectId count check true objects next) sourceResult
      clightTail :=
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.persistentDecrement valueRead step
      child.simulation
  { simulation := resources.toSimulation
    derivation := .successor child.derivation .decrement resources }

/--
The target side of a non-final `dec x n c false k; next` emitted as one void call, on a
heap object of nonzero count word `rc` that a drop leaves at `rc'` (`RcModel.decRef rc = some rc'`;
the word is nonzero, so the object is counted and its count field writable): from a
located entry of the `dec` at `targetMemory`, where `CountsReady headroom` holds, and the source
non-final decrement `step` of the object at `address`, suppose that whenever the object's block
is valid and the store of `rc'` into its count field gives `stored`, the target call reaches a
final memory satisfying `Call`
that preserves every block of `stored` (`call`). Then there are a final memory satisfying
`Call` and a world extending `allocation` such that the located entry of `next` holds at the
later world, state and memory, and so does `CountsReady headroom`; the final memory keeps
every set of blocks valid in `targetMemory` that the world avoids, since the count write is
at the block of a heap object (`PreservesReservedBlocks.store`). Every further entry premise
that the count write (`KeepsDecrement`) and target-only activity preserving every existing block
(`KeepsPreserveTarget`) keep holds at the later world, state and memory if it holds at the
start. The count write is
`GeneratedFunctionStateRelation.decrement` and the entry is `afterDecrement`;
`DecRef.exists_decRefDecrementExecution` gives `call` for `lean_dec_ref` and
`DecRef.exists_decHeapExecution` for `lean_dec`.
-/
theorem exists_nonfinalDecrementStep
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
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {childSurface : List Surface.Statement}
    {address : SourceAddress}
    {headroom : Nat}
    {rc rc' : Int32}
    {Call : Memory.State → Prop}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState (.dec objectId count check false objects next) clightTail root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (step :
      CertiLean.Runtime.DecrementNonfinal (.heap address) check false objects
        sourceState laterState)
    (reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId)
    (countAt : DecRef.CountAt targetMemory (allocation.embedding address) Offset.zero rc)
    (nonzero : rc ≠ 0)
    (dropped : CertiLean.Runtime.RcModel.decRef rc = some rc')
    (call :
      targetMemory.validBlock (allocation.embedding address) →
        ∀ stored,
          targetMemory.store .int32 (allocation.embedding address) 0
              (.int rc'.toUInt32) =
            some stored →
          ∃ finalMemory, Call finalMemory ∧ stored.PreservesExistingBlocks finalMemory)
    (parentEmission :
      Direct.emitBasicBlock directContext
          (.dec objectId count check false objects next) =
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
    ∃ finalMemory laterAllocation,
      Call finalMemory ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext function functionStringTable functionContinuation
          loweringState targetLocals targetTemps laterAllocation finalMemory sourceJoins
          laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        ∀ premise, KeepsDecrement premise → KeepsPreserveTarget premise →
          premise allocation sourceState targetMemory →
          premise laterAllocation laterState finalMemory := by
  have relation := located.entry.invariant.state
  have lookupExists : ∃ object, sourceState.heap address = some object := by
    cases step with
    | heap lookup _ => exact ⟨_, lookup⟩
  obtain ⟨object, lookup⟩ := lookupExists
  have counted : object.header.references ≠ .uncounted := by
    intro uncounted
    obtain ⟨word, read, encodes⟩ := (counts address object lookup).1
    rw [uncounted] at encodes
    have zero : word = 0 := encodes
    exact nonzero ((countAt.unique read).trans zero)
  obtain ⟨stored, storedEquation⟩ :=
    targetMemory.store_exists_of_validAccess .int32 (allocation.embedding address) 0
      (.int rc'.toUInt32) ((counts address object lookup).2.2 counted)
  have effect : DecrementMemory targetMemory (allocation.embedding address) stored :=
    ⟨rc, rc', countAt, dropped, storedEquation⟩
  obtain ⟨storedRelation, write⟩ := relation.decrement step effect
  obtain ⟨finalMemory, execution, preservation⟩ :=
    call (relation.runtime.heapBlockValid lookup) stored storedEquation
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    storedRelation.preserveTarget preservation
  exact
    ⟨finalMemory, laterAllocation, execution, extension,
      located.afterDecrement reads write.agreesAt storedRelation.callerLocals extension
        preservation laterRelation parentEmission childEmission functionLowering
        argumentsLowering,
      (counts.decrement relation.runtime step effect).preserveTarget storedRelation.runtime
        extension
        preservation,
      fun reserved reservedValid avoids =>
        (Memory.State.PreservesReservedBlocks.store
          (avoids address (relation.runtime.heapAddressBelow lookup)) storedEquation).trans
          (preservation.preservesReservedBlocks fun block member => by
            have validBefore := reservedValid block member
            unfold Memory.State.validBlock at validBefore ⊢
            rw [Memory.State.nextBlock_store storedEquation]
            exact validBefore),
      fun _ keepsDecrement keepsPreserve holds =>
        keepsPreserve storedRelation.runtime extension preservation
          (keepsDecrement relation.runtime step effect holds)⟩

end LocatedEntryRelation

namespace DecRef

/--
On the concrete model, the call statement `f(a)` of a caller whose locals do not bind
`identifier`, in a program that defines `identifier` as a Clight1 function `function` of
type `void (lean_object *)`, runs a given complete call `callee` of `function`: from
`memory` to `skip` with the final memory of `callee`.
-/
theorem unaryVoidCall_steps_of_member (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : CtorReleaseHeaderClight.Identifiers}
    {identifier : Clight.Ident} {function : Clight.Function}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : (identifier, .function (.internal function)) ∈ program.input.definitions)
    (functionType :
      ClightSemantics.functionType function =
        ids.projection.unaryFunctionType .void)
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory finalMemory : Memory.State}
    {argument : Clight.Expr}
    {objectValue : Value}
    (localAbsent : locals identifier = none)
    (arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
        [argument] [ids.projection.objectPointerType] [objectValue])
    (callee :
      CtorReleaseExecution.UnaryVoidInternalCalleeExecution (clightModel program runtime)
        (Laws.Clight1FunctionEntry program runtime) function objectValue locals temps
        memory finalMemory) :
    ClightSemantics.Steps (clightModel program runtime)
      (Laws.Clight1FunctionEntry program runtime)
      (.executing caller
        (.call none
          (.variable identifier (ids.projection.unaryFunctionType .void))
          [argument])
        continuation locals temps memory)
      ((clightModel program runtime).emptyTrace :: callee.traces)
      (.executing caller .skip continuation locals temps finalMemory) :=
  GeneratedMain.Clight1Execution.RefCount.unaryVoidCall_steps functionType rfl
    (((Laws.globalEnvironment program runtime memory).toProgramGlobalEnvironment
        namesNodup).resolveInternal
      locals _ _ _ localAbsent functionType member)
    arguments callee

open CertiLean.EmitC.CtorReleaseHeaderClight in
/--
On the concrete model, the Clight1 `lean_dec` runs its heap path on `(block, 0)` when the
runtime answers `lean_is_scalar` with 0 on that pointer (as `IsScalarRuntimeLayer.heap_external`
does): if `block` is valid in `memory`, holds a count `rc > 1` and the store of `rc - 1`
gives `stored`, then a complete heap-path call exists whose inner `lean_dec_ref` call runs the
`count > 1` path, and its final memory preserves every block of `stored`.
-/
theorem exists_decHeapExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (subRcMember :
      (ids.subRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.subRcFunction ids))) ∈
        program.input.definitions)
    (decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions)
    (isScalarMember : (ids.isScalar, .function (isScalarFundef ids)) ∈ program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (subDistinct : ids.projection.objectParameter ≠ ids.subParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (subRcDistinct : ids.subRc ≠ ids.projection.objectParameter)
    (decRefDistinct : ids.decRef ≠ ids.projection.objectParameter)
    (isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter)
    {memory stored : Memory.State} {block : Block} {rc : Int32}
    (isScalarHeap :
      ∀ memory : Memory.State,
        runtime.externalCall AdaptedHeader.isScalar [.pointer block Offset.zero] memory
          runtime.emptyTrace (.int (UInt32.ofNat 0)) memory)
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero rc)
    (above : 1 < rc)
    (storedEquation :
      memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some stored) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ decrementedMemory,
            GeneratedMain.Clight1Execution.RefCount.DecHeapExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (.pointer block Offset.zero) (.int (UInt32.ofNat 0))
              (.int (UInt32.ofNat 1)) memory entryMemory decrementedMemory finalMemory) ∧
        stored.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decFunction ids)
      ids.projection.objectParameter ids.projection.objectPointerType (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent := fun identifier => entry.localAbsent_of_ne (identifier := identifier) rfl
  have entryValid : entryMemory.validBlock block := entryPreservation.validBlock valid
  have entryCount : CountAt entryMemory block Offset.zero rc :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨entryStored, entryStore, storedPreservation⟩ :=
    entryPreservation.storeExisting valid storedEquation
  obtain ⟨decrementedMemory, ⟨⟨_, _, _, decRef⟩⟩, decRefPreservation⟩ :=
    exists_decRefDecrementExecution program runtime objectLayout namesNodup getRcMember
      subRcMember secondDistinct callDistinct subDistinct getRcDistinct subRcDistinct
      entryValid entryCount above entryStore
  have decrementedInvariant :=
    (localAllocationInvariant_of_store
        (Memory.functionEntry_localAllocationInvariant program runtime entry)
        entryStore).ofPreservesExistingBlocks decRefPreservation
  obtain ⟨finalMemory, freed, preservation⟩ :=
    Memory.functionEntry_freeLocalsOfInvariant program runtime entry decrementedInvariant
      (Memory.State.nextBlock_store storedEquation) (storedPreservation.trans decRefPreservation)
  refine ⟨finalMemory, ⟨⟨entryMemory, decrementedMemory, ?_⟩⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      parameter := parameter
      callTemporary_ne_objectParameter := callDistinct
      argumentCast := rfl
      classifyIsScalar := rfl
      isScalarResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          locals ids.isScalar (isScalarFundef ids) (absent _ isScalarDistinct) isScalarMember
      scalarTest := isScalarHeap entryMemory
      logicalNot := rfl
      condition := rfl
      classifyDecRef := rfl
      decRefResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveInternal
          locals _ _ _ (absent _ decRefDistinct) rfl decRefMember
      decRefCallee := decRef.callee locals (temps.set ids.projection.callTemporary _)
      freeLocals := freed }

open CertiLean.EmitC.CtorReleaseHeaderClight in
/--
On the concrete model, the Clight1 `lean_dec` runs its heap path on `(block, 0)` when the
runtime answers `lean_is_scalar` with 0 on that pointer (as `IsScalarRuntimeLayer.heap_external`
does), and its inner `lean_dec_ref` call is the zero-count call of
`exists_decRefZeroExecution` when `block` is valid in `memory` and holds the count `0` of a
persistent object: a complete heap-path call exists whose final memory preserves every block of
`memory`. The program also defines `lean_dec_ref` as the Clight1 body and `lean_is_scalar` as
the declared external, and neither name is the parameter `o`.
-/
theorem exists_decHeapZeroExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions)
    (isScalarMember : (ids.isScalar, .function (isScalarFundef ids)) ∈ program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefDistinct : ids.decRef ≠ ids.projection.objectParameter)
    (isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter)
    {memory : Memory.State} {block : Block}
    (isScalarHeap :
      ∀ memory : Memory.State,
        runtime.externalCall AdaptedHeader.isScalar [.pointer block Offset.zero] memory
          runtime.emptyTrace (.int (UInt32.ofNat 0)) memory)
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero 0) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ decrementedMemory,
            GeneratedMain.Clight1Execution.RefCount.DecHeapExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (.pointer block Offset.zero) (.int (UInt32.ofNat 0))
              (.int (UInt32.ofNat 1)) memory entryMemory decrementedMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decFunction ids)
      ids.projection.objectParameter ids.projection.objectPointerType (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent := fun identifier => entry.localAbsent_of_ne (identifier := identifier) rfl
  have entryValid : entryMemory.validBlock block := entryPreservation.validBlock valid
  have entryCount : CountAt entryMemory block Offset.zero 0 :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨decrementedMemory, ⟨⟨_, _, _, decRef⟩⟩, decRefPreservation⟩ :=
    exists_decRefZeroExecution program runtime objectLayout namesNodup getRcMember
      secondDistinct callDistinct getRcDistinct entryValid entryCount
  obtain ⟨finalMemory, freed, preservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry decRefPreservation
  refine ⟨finalMemory, ⟨⟨entryMemory, decrementedMemory, ?_⟩⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      parameter := parameter
      callTemporary_ne_objectParameter := callDistinct
      argumentCast := rfl
      classifyIsScalar := rfl
      isScalarResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          locals ids.isScalar (isScalarFundef ids) (absent _ isScalarDistinct) isScalarMember
      scalarTest := isScalarHeap entryMemory
      logicalNot := rfl
      condition := rfl
      classifyDecRef := rfl
      decRefResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveInternal
          locals _ _ _ (absent _ decRefDistinct) rfl decRefMember
      decRefCallee := decRef.callee locals (temps.set ids.projection.callTemporary _)
      freeLocals := freed }

open CertiLean.EmitC.CtorReleaseHeaderClight in
/--
On the concrete model whose runtime includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.extend base`), the Clight1 `lean_dec` runs its scalar path on the
tagged word of `payload`: a complete scalar-path call exists from `memory`, and its final
memory preserves every block of `memory`.
-/
theorem exists_decScalarExecution (program : CheckedProgram)
    (base : Runtime.Interface) {ids : Identifiers}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember : (ids.isScalar, .function (isScalarFundef ids)) ∈ program.input.definitions)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter)
    (memory : Memory.State) (payload : Nat) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory,
            GeneratedMain.Clight1Execution.RefCount.DecScalarExecution
              (clightModel program (IsScalarRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
              ids (.long (taggedWord payload)) (.int (UInt32.ofNat 1))
              (.int (UInt32.ofNat 0)) memory entryMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program
      (IsScalarRuntimeLayer.extend base)
      (GeneratedMain.DataRuntimeHeaderClight.decFunction ids)
      ids.projection.objectParameter ids.projection.objectPointerType (.long (taggedWord payload))
      memory rfl rfl (.pointer _ _)
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.byValueAssignment program (IsScalarRuntimeLayer.extend base)).byValueReadback
        (.pointer _ _)
        (by
          intro castMemory
          change
            Scalar.cast (Memory.scalarContext program.composites)
                (.long (taggedWord payload)) ids.projection.objectPointerType
                ids.projection.objectPointerType castMemory =
              some (.long (taggedWord payload))
          exact
            Scalar.cast_canonical (Memory.scalarContext program.composites)
              True.intro))
  have absent := fun identifier => entry.localAbsent_of_ne (identifier := identifier) rfl
  obtain ⟨finalMemory, freed, preservation⟩ := Memory.functionEntry_freeLocals program _ entry
  refine ⟨finalMemory, ⟨⟨entryMemory, ?_⟩⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      parameter := parameter
      callTemporary_ne_objectParameter := callDistinct
      argumentCast := rfl
      classifyIsScalar := rfl
      isScalarResolution :=
        ((Laws.globalEnvironment program _ entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          locals ids.isScalar (isScalarFundef ids) (absent _ isScalarDistinct) isScalarMember
      scalarTest := IsScalarRuntimeLayer.tagged_external payload
      logicalNot := rfl
      condition := rfl
      freeLocals := freed }

end DecRef

namespace DecRef

/--
On the LP64 context, a fresh identifier is different from the identifier of every
frontend name.
-/
theorem freshIdentifier_ne_identifier {index : Nat} {name : String}
    {fresh identifier : Clight.Ident}
    (freshResolved : LP64ClightContext.context.freshIdentifier index = some fresh)
    (resolved : LP64ClightContext.context.identifier name = some identifier) :
    fresh ≠ identifier := by
  intro equality
  subst equality
  have freshEquation : some (LP64ClightContext.freshIdentifier index) = some fresh :=
    freshResolved
  have sourceEquation : some (LP64ClightContext.sourceIdentifier name) = some fresh :=
    resolved
  exact
    LP64ClightContext.sourceIdentifier_ne_freshIdentifier name index
      (Option.some.inj (sourceEquation.trans freshEquation.symm))

/--
Under a release boundary, the runtime-header object-pointer type of the context is the
object-pointer type `ids.projection.objectPointerType` of the release chain.
-/
theorem objectPointerType_eq {context : ToClight.Context}
    {header : Program.HeaderBoundary} {ids : CtorReleaseHeaderClight.Identifiers}
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate context header ids) :
    RuntimeHeaderClight.objectPointerType context =
      ids.projection.objectPointerType := by
  show ToClight.pointerType context.leanObjectType = _
  rw [release.leanObjectType]
  rfl

/--
The Clight1 identifier of the runtime function an unknown-layout single decrement calls:
`lean_dec` (`ids.dec`) when `check` is set, and `lean_dec_ref` (`ids.decRef`) otherwise.
-/
def decrementIdentifier (ids : CtorReleaseHeaderClight.Identifiers) (check : Bool) :
    Clight.Ident :=
  if check then ids.dec else ids.decRef

/-- Lower a single decrement using only the identifier and pointer facts of
the selected designator, independent of the implementation of its callee. -/
theorem decrementCall_loweringAt {ids : CtorReleaseHeaderClight.Identifiers}
    {check : Bool}
    (pointer : RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
      ids.projection.objectPointerType)
    (resolved : LP64ClightContext.context.identifier (OwnershipDecrement.singleOperation check) =
      some (decrementIdentifier ids check))
    {directContext : Direct.Context} {objectId : FVarId} {name : String}
    {surfaceType : Surface.CType} {statement : Surface.Statement}
    (localEmission : directContext.local objectId = .ok (.local name surfaceType))
    (emission : Direct.emitDecrement directContext objectId 1 check none = .ok statement)
    (loweringState : ToClight.State) :
    statement =
        .expression
          (.call
            (Direct.runtimeFunctionWithPrototype (OwnershipDecrement.singleOperation check)
              .void Direct.objectParameterTypes)
            [.local name surfaceType] .void) ∧
      (ToClight.lowerExpr LP64ClightContext.context
          (Direct.runtimeFunctionWithPrototype (OwnershipDecrement.singleOperation check)
            .void Direct.objectParameterTypes)).run loweringState =
        .ok
          ({ setup := [],
             value :=
              .variable (decrementIdentifier ids check)
                (ids.projection.unaryFunctionType .void) },
            loweringState) := by
  simp only [Direct.emitDecrement, localEmission, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at emission
  cases emission
  refine ⟨by cases check <;> rfl, ?_⟩
  have functionType :
      ids.projection.unaryFunctionType .void =
        .function (Delete.clightParameters LP64ClightContext.context)
          .void Clight.defaultCallingConvention := by
    simp only [ObjectHeaderIdentifiers.unaryFunctionType,
      Delete.clightParameters, pointer]
  have typeLowering :
      ToClight.ofType LP64ClightContext.context
          (.function .void Direct.objectParameterTypes) =
        .ok (ids.projection.unaryFunctionType .void) := by
    rw [functionType]
    simp [Direct.objectParameterTypes, Delete.clightParameters,
      ToClight.ofType, ToClight.ofTypes,
      CertiLean.EmitC.RuntimeHeaderClight.ofType_leanObjectPointer, Bind.bind, Pure.pure,
      Except.bind, Except.pure]
  have identifierResolved :
      LP64ClightContext.context.identifier (OwnershipDecrement.singleOperation check) =
        some (decrementIdentifier ids check) := by
    exact resolved
  simpa [Direct.runtimeFunctionWithPrototype, ToClight.decayArray, functionType,
    Clight.Expr.typeOf] using
    ToClight.lower_global_expression LP64ClightContext.context loweringState
      (OwnershipDecrement.singleOperation check)
      (.function .void Direct.objectParameterTypes)
      (decrementIdentifier ids check)
      (ids.projection.unaryFunctionType .void) identifierResolved
      typeLowering

/--
On the LP64 context, the statement emitted for `dec x 1 check false none`, when `x` is
emitted as the Surface-C local `name` of type `surfaceType`, is the void call of the
`lean_dec` (`check = true`) or `lean_dec_ref` (`check = false`) designator on that local;
under a release boundary `release` the designator lowers, without setup and without
changing the lowering state, to the Clight1 designator of `decrementIdentifier ids check`
at the type `void (lean_object *)`.
-/
theorem decrementCall_lowering {header : Program.HeaderBoundary}
    {ids : CtorReleaseHeaderClight.Identifiers}
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context header ids)
    {directContext : Direct.Context} {objectId : FVarId} {check : Bool} {name : String}
    {surfaceType : Surface.CType} {statement : Surface.Statement}
    (localEmission : directContext.local objectId = .ok (.local name surfaceType))
    (emission : Direct.emitDecrement directContext objectId 1 check none = .ok statement)
    (loweringState : ToClight.State) :
    statement =
        .expression
          (.call
            (Direct.runtimeFunctionWithPrototype (OwnershipDecrement.singleOperation check)
              .void Direct.objectParameterTypes)
            [.local name surfaceType] .void) ∧
      (ToClight.lowerExpr LP64ClightContext.context
          (Direct.runtimeFunctionWithPrototype (OwnershipDecrement.singleOperation check)
            .void Direct.objectParameterTypes)).run loweringState =
        .ok
          ({ setup := [],
             value :=
              .variable (decrementIdentifier ids check)
                (ids.projection.unaryFunctionType .void) },
            loweringState) := by
  apply decrementCall_loweringAt (objectPointerType_eq release) _ localEmission emission
  cases check
  · exact release.decRefIdentifier_eq
  · exact release.decIdentifier_eq

/-- The effect required at a pointer argument of the internal `lean_dec`.
A callback supplies a complete call in the caller's own environment and a
frame over the memory that the corresponding source step predicts. -/
def PointerRun (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : CtorReleaseHeaderClight.Identifiers) (block : Block)
    (memory predicted : Memory.State) : Prop :=
  ∀ (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)),
    ∃ final, Nonempty (CtorReleaseExecution.UnaryVoidInternalCalleeExecution
        (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
        (GeneratedMain.DataRuntimeHeaderClight.decFunction ids) (.pointer block Offset.zero)
        locals temps memory final) ∧ predicted.PreservesExistingBlocks final

/-- Minimal program facts shared by both implementations of the heap helper.
The scalar path always uses the same adapted scalar test. -/
structure CheckedSite (program : CheckedProgram) (ids : CtorReleaseHeaderClight.Identifiers) :
    Prop where
  pointer : RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
    ids.projection.objectPointerType
  decIdentifier_eq : LP64ClightContext.context.identifier "lean_dec" = some ids.dec
  decMember : (ids.dec, .function (.internal
    (GeneratedMain.DataRuntimeHeaderClight.decFunction ids))) ∈ program.input.definitions
  isScalarMember : (ids.isScalar, .function (CtorReleaseHeaderClight.isScalarFundef ids)) ∈
    program.input.definitions
  callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter
  isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter

end DecRef

/--
A local whose source value is a tagged scalar or a heap object (any value that is not an
unboxed scalar) in a typed source state is emitted with the Surface-C object-pointer type.
-/
theorem SourceStateTyped.surfaceType_of_object
    {directContext : Direct.Context}
    {sourceState : CertiLean.Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {localId : FVarId}
    {value : CertiLean.Runtime.Value}
    (read : sourceState.read localId = some value)
    (object : ∀ scalar, value ≠ .scalar scalar)
    {name : String}
    {surfaceType : Surface.CType}
    (emission :
      directContext.local localId = .ok (.local name surfaceType)) :
    surfaceType = .leanObjectPointer := by
  obtain ⟨sourceType, typeLookup, valueTyped⟩ := typed read
  obtain ⟨localType, localTypeLookup, localTypeEmission⟩ :=
    Direct.Context.local_source_type emission
  have type_eq : localType = sourceType :=
    Option.some.inj (localTypeLookup.symm.trans typeLookup)
  subst type_eq
  cases valueTyped with
  | tagged _ _ objectEmission =>
      exact Except.ok.inj (localTypeEmission.symm.trans objectEmission)
  | heap _ _ objectEmission =>
      exact Except.ok.inj (localTypeEmission.symm.trans objectEmission)
  | scalar scalar => exact absurd rfl (object scalar)

namespace LocatedEntryRelation

/--
One non-final step of a nonpersistent single decrement `dec x 1 false false none`, emitted
as `lean_dec_ref(x)`, for every result relation. From a located entry of the `dec` at
`targetMemory` where `CountsReady headroom` and `CountsAbove floor` hold with
`0 < floor x`, a typed source state and a source decrement of the value of `x`, there are a
final memory and a world extending `allocation` at which the located entry of `next`,
`CountsReady headroom`, `CountsAbove (fun y => floor y - 1)` and the source typing hold of
the decremented state. The call keeps every set of blocks that is valid in `targetMemory`
and that the world avoids: it writes the count of a heap object and otherwise preserves
every existing block. Every further entry premise kept by the count write (`KeepsDecrement`)
and by target-only activity preserving every existing block (`KeepsPreserveTarget`) holds at
the later world, state and memory if it holds at the start. Every recursive simulation of `next`
from there, for any result relation and source result, extends to one of the `dec` from
`targetMemory`. The primitive
decrement refines the concrete one (`decrementRefinement`), the runtime header of the checked
program carries the Clight1 release chain `release`, `checkedProgramInput` fixes the checked
program, `objectLayout` the `lean_object` composite, `namesNodup` the distinct global names and
`functionNames` the function's emitted names.
-/
theorem exists_nonfinalDecRefStep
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
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {value : Runtime.Value}
    (positive : 0 < floor objectId)
    (located :
      LocatedEntryRelation program runtime ids.projection
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 false false none next) clightTail
        root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueRead : (Runtime.model primitives).read sourceState objectId = some value)
    (decrementStep :
      (Runtime.model primitives).decrement value 1 false false none sourceState
        laterState) :
    ∃ finalMemory laterAllocation,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime ids.projection
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          finalMemory sourceJoins laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove (fun fvarId => floor fvarId - 1) laterState ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ premise, KeepsDecrement premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps finalMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.dec objectId 1 false false none next)
                sourceResult clightTail) := by
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  obtain ⟨address, rfl, synchronous⟩ :
      ∃ address, value = .heap address ∧
        CertiLean.Runtime.SynchronousRelease [.heap address] sourceState []
          laterState := by
    cases decrementRefinement.decrement decrementStep with
    | genericHeap _ synchronous => exact ⟨_, rfl, synchronous⟩
  obtain ⟨object, references, lookup, single, floorBelow⟩ :=
    countsAbove objectId address positive valueRead
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain ⟨rc, countRead, encodes⟩ := (counts address object lookup).1
  have countAt : DecRef.CountAt targetMemory (allocation.embedding address) Offset.zero rc :=
    countRead
  have rcValue : rc.toInt = references := by
    have singleEncodes := encodes
    rw [single] at singleEncodes
    exact singleEncodes.2
  have rcAbove : 1 < rc := by
    rw [Int32.lt_iff_toInt_lt]
    have one : (1 : Int32).toInt = 1 := by decide
    omega
  have step :
      CertiLean.Runtime.DecrementNonfinal (.heap address) false false none sourceState
        laterState :=
    synchronous.decrementNonfinal_of_not_final lookup
      (fun final => by
        rcases final.encodes_eq encodes with rfl | rfl <;> exact absurd rcAbove (by decide))
      false none
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead (by intro _ equality; cases equality)
      read.argumentEmission
  obtain ⟨statement_eq, functionLowering⟩ :=
    DecRef.decrementCall_lowering release read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have argumentsLowering :=
    ToClight.lower_single_local_expression_list LP64ClightContext.context loweringState
      read.sourceBinding read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  have decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decRefMember
  have getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.getRcMember
  have subRcMember :
      (ids.subRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.subRcFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.subRcMember
  have secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.secondCallTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have subDistinct : ids.projection.objectParameter ≠ ids.subParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.objectParameterIdentifier_eq release.subParameterIdentifier_eq
  have getRcDistinct : ids.getRc ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.getRcIdentifier_eq release.objectParameterIdentifier_eq
  have subRcDistinct : ids.subRc ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.subRcIdentifier_eq release.objectParameterIdentifier_eq
  obtain
      ⟨finalMemory, laterAllocation, ⟨⟨entryMemory, countMemory, decrementedMemory, execution⟩⟩,
        extension, childLocated, laterCounts, frame, keeps⟩ :=
    exists_nonfinalDecrementStep located counts step reads countAt
      (by rintro rfl; exact absurd rcAbove (by decide))
      (CertiLean.Runtime.RcModel.decRef_of_one_lt rcAbove)
      (fun valid stored storedEquation =>
        DecRef.exists_decRefDecrementExecution program runtime objectLayout namesNodup
          getRcMember subRcMember secondDistinct callDistinct subDistinct getRcDistinct
          subRcDistinct valid countAt rcAbove storedEquation)
      parentEmission childEmission functionLowering argumentsLowering
  refine
    ⟨finalMemory, laterAllocation, extension, childLocated, laterCounts,
      countsAbove.decrementNonfinal step, sourceTyped.ofReads reads, frame, keeps, ?_⟩
  intro resultRelation sourceResult child
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have pointer : read.targetValue = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp read.valueRelated).2
  have arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
        targetMemory [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [ids.projection.objectPointerType]
        [.pointer (allocation.embedding address) Offset.zero] := by
    rw [← DecRef.objectPointerType_eq release, ← pointer]
    exact
      ClightSemantics.EvalExprList.cons read.evaluation
        (read.toTargetRead.objectPointerCast
          objectType)
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program runtime) (locals := targetLocals)
          (temps := targetTemps) (memory := targetMemory))
  have localAbsent : targetLocals ids.decRef = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_dec_ref" ids.decRef
        (OwnershipDecrementFunctionNames.generatedNameSeparation false none)
        release.decRefIdentifier_eq))
  have callSteps :=
    DecRef.unaryVoidCall_steps_of_member program runtime namesNodup decRefMember
      (GeneratedMain.Clight1Execution.RefCount.decRefFunction_type ids)
      (caller := lowered.function)
      (continuation :=
        .sequence
          (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
          executionContinuation)
      localAbsent arguments (execution.callee targetLocals targetTemps)
  have statementSteps :=
    ClightSemantics.Steps.cons ClightSemantics.Step.sequence
      (ClightSemantics.Steps.cons ClightSemantics.Step.skipSequence callSteps)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.decrement valueRead decrementStep child.simulation.sourceExecution) parentEmission
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ functionLowering argumentsLowering)
      statementSteps (by intro equality; cases equality)⟩


/-- Nonfinal checked decrement with a parameterized reference-count call.
Both the fully internal and the external-helper versions use this step. -/
theorem exists_nonfinalDecStepWith
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {sourceJoins : JoinEnv}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (site : DecRef.CheckedSite program ids)
    (shared : ∀ {memory stored : Memory.State} {block : Block} {rc : Int32},
      memory.validBlock block → DecRef.CountAt memory block Offset.zero rc → 1 < rc →
      memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some stored →
      DecRef.PointerRun program (IsScalarRuntimeLayer.extend base) ids block memory stored)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {value : Runtime.Value}
    (positive : 0 < floor objectId)
    (located :
      LocatedEntryRelation program (IsScalarRuntimeLayer.extend base) projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 true false none next) clightTail
        root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueRead : (Runtime.model primitives).read sourceState objectId = some value)
    (decrementStep :
      (Runtime.model primitives).decrement value 1 true false none sourceState
        laterState) :
    ∃ finalMemory laterAllocation,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program (IsScalarRuntimeLayer.extend base) projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          finalMemory sourceJoins laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove (fun fvarId => floor fvarId - 1) laterState ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ premise, KeepsDecrement premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
              executionContinuation targetLocals targetTemps finalMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.dec objectId 1 true false none next)
                sourceResult clightTail) := by
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  have shape :
      (∃ payload, value = .tagged payload ∧ laterState = sourceState) ∨
        ∃ address, value = .heap address ∧
          CertiLean.Runtime.SynchronousRelease [.heap address] sourceState []
            laterState := by
    cases decrementRefinement.decrement decrementStep with
    | taggedChecked payload => exact .inl ⟨payload, rfl, rfl⟩
    | genericHeap _ synchronous => exact .inr ⟨_, rfl, synchronous⟩
  have object : ∀ scalar, value ≠ .scalar scalar := by
    rcases shape with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> (intro _ equality; cases equality)
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  obtain ⟨read⟩ : Nonempty _ := ⟨lexicalEntry.capturedReads.capture inScope valueRead⟩
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead object read.argumentEmission
  obtain ⟨statement_eq, functionLowering⟩ :=
    DecRef.decrementCall_loweringAt (check := true) site.pointer site.decIdentifier_eq
      read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have argumentsLowering :=
    ToClight.lower_single_local_expression_list LP64ClightContext.context loweringState
      read.sourceBinding read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  obtain ⟨pointer, decName, decMember, isScalarMember, callDistinct, isScalarDistinct⟩ := site
  obtain
      ⟨finalMemory, laterAllocation, ⟨callee⟩, extension, childLocated, laterCounts,
        laterAbove, frame, keeps⟩ :
      ∃ finalMemory laterAllocation,
        Nonempty
            (CtorReleaseExecution.UnaryVoidInternalCalleeExecution
              (clightModel program (IsScalarRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
              (GeneratedMain.DataRuntimeHeaderClight.decFunction ids) read.targetValue
              targetLocals targetTemps targetMemory finalMemory) ∧
          allocation.Extends laterAllocation ∧
          LocatedEntryRelation program (IsScalarRuntimeLayer.extend base)
            projectionIds
            directContext lowered.function lowered.stringTable functionContinuation
            loweringState targetLocals targetTemps laterAllocation finalMemory sourceJoins
            laterState next clightTail root ∧
          CountsReady headroom laterAllocation laterState finalMemory ∧
          CountsAbove (fun fvarId => floor fvarId - 1) laterState ∧
          (∀ reserved : Block → Prop,
            (∀ block, reserved block → targetMemory.validBlock block) →
            allocation.embedding.Avoids reserved →
            targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
          ∀ premise, KeepsDecrement premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory := by
    rcases shape with ⟨payload, rfl, rfl⟩ | ⟨address, rfl, synchronous⟩
    · have tagged : read.targetValue = .long (taggedWord payload) := by
        have representation := read.valueRelated.representation
        revert representation
        generalize read.targetValue = target
        intro representation
        cases representation
        rfl
      have relation := located.entry.invariant.state
      obtain ⟨finalMemory, ⟨⟨_, execution⟩⟩, preservation⟩ :=
        DecRef.exists_decScalarExecution program base namesNodup isScalarMember
          callDistinct isScalarDistinct targetMemory payload
      obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
        relation.preserveTarget preservation
      rw [tagged]
      exact
        ⟨finalMemory, laterAllocation, ⟨execution.callee targetLocals targetTemps⟩, extension,
          located.afterDecrement reads (fun _ _ => .refl _ _) relation.callerLocals extension
            preservation laterRelation parentEmission childEmission functionLowering
            argumentsLowering,
          counts.preserveTarget relation.runtime extension preservation,
          countsAbove.decrementNonfinal (.taggedChecked payload none _),
          fun reserved reservedValid _ => preservation.preservesReservedBlocks reservedValid,
          fun _ _ keepsPreserve holds =>
            keepsPreserve relation.runtime extension preservation holds⟩
    · obtain ⟨object, references, lookup, single, floorBelow⟩ :=
        countsAbove objectId address positive valueRead
      obtain ⟨rc, countRead, encodes⟩ := (counts address object lookup).1
      have countAt : DecRef.CountAt targetMemory (allocation.embedding address) Offset.zero rc :=
        countRead
      have rcValue : rc.toInt = references := by
        have singleEncodes := encodes
        rw [single] at singleEncodes
        exact singleEncodes.2
      have rcAbove : 1 < rc := by
        rw [Int32.lt_iff_toInt_lt]
        have one : (1 : Int32).toInt = 1 := by decide
        omega
      have step :
          CertiLean.Runtime.DecrementNonfinal (.heap address) true false none sourceState
            laterState :=
        synchronous.decrementNonfinal_of_not_final lookup
          (fun final => by
            rcases final.encodes_eq encodes with rfl | rfl <;> exact absurd rcAbove (by decide))
          true none
      obtain
          ⟨finalMemory, laterAllocation, execution, extension, childLocated,
            laterCounts, frame, keeps⟩ :=
        exists_nonfinalDecrementStep located counts step reads countAt
          (by rintro rfl; exact absurd rcAbove (by decide))
          (CertiLean.Runtime.RcModel.decRef_of_one_lt rcAbove)
          (fun valid stored storedEquation =>
            shared valid countAt rcAbove storedEquation targetLocals targetTemps)
          parentEmission childEmission functionLowering argumentsLowering
      rw [(EmbeddedValueRelation.heap_iff.mp read.valueRelated).2]
      exact
        ⟨finalMemory, laterAllocation, execution, extension,
          childLocated, laterCounts, countsAbove.decrementNonfinal step, frame, keeps⟩
  refine
    ⟨finalMemory, laterAllocation, extension, childLocated, laterCounts, laterAbove,
      sourceTyped.ofReads reads, frame, keeps, ?_⟩
  intro resultRelation sourceResult child
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have arguments :
      ClightSemantics.EvalExprList (clightModel program (IsScalarRuntimeLayer.extend base))
        targetLocals targetTemps targetMemory
        [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [ids.projection.objectPointerType] [read.targetValue] := by
    rw [← pointer]
    exact
      ClightSemantics.EvalExprList.cons read.evaluation
        (read.toTargetRead.objectPointerCast
          objectType)
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program (IsScalarRuntimeLayer.extend base)) (locals := targetLocals)
          (temps := targetTemps) (memory := targetMemory))
  have localAbsent : targetLocals ids.dec = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_dec" ids.dec
        (OwnershipDecrementFunctionNames.generatedNameSeparation true none)
        decName))
  have callSteps :=
    DecRef.unaryVoidCall_steps_of_member program (IsScalarRuntimeLayer.extend base) namesNodup
      decMember
      (GeneratedMain.Clight1Execution.RefCount.decFunction_type ids)
      (caller := lowered.function)
      (continuation :=
        .sequence
          (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
          executionContinuation)
      localAbsent arguments callee
  have statementSteps :=
    ClightSemantics.Steps.cons ClightSemantics.Step.sequence
      (ClightSemantics.Steps.cons ClightSemantics.Step.skipSequence callSteps)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.decrement valueRead decrementStep child.simulation.sourceExecution) parentEmission
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ functionLowering argumentsLowering)
      statementSteps (by intro equality; cases equality)⟩

/--
One non-final step of a nonpersistent single decrement `dec x 1 true false none`, emitted as
`lean_dec(x)`, for every result relation, on the concrete model whose runtime includes the
adapted `lean_is_scalar` (`IsScalarRuntimeLayer.extend base`). From a located entry of the
`dec` at `targetMemory` where `CountsReady headroom` and `CountsAbove floor` hold with
`0 < floor x`, a typed source state and a source decrement of the value of `x`, there are a
final memory and a world extending `allocation` at which the located entry of `next`,
`CountsReady headroom`, `CountsAbove (fun y => floor y - 1)` and the source typing hold of
the decremented state. The call keeps every set of blocks that is valid in `targetMemory`
and that the world avoids: on a tagged value it preserves every existing block, and on a heap
object it writes the object's count and otherwise preserves every existing block; so every
further entry premise kept by `KeepsDecrement` and `KeepsPreserveTarget` holds at the later
world, state and memory if it holds at the start. Every
recursive simulation of `next` from there, for any result relation and source result,
extends to one of the `dec` from `targetMemory`. The premises are those of
`exists_nonfinalDecRefStep`.
-/
theorem exists_nonfinalDecStep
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {sourceJoins : JoinEnv}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {value : Runtime.Value}
    (positive : 0 < floor objectId)
    (located :
      LocatedEntryRelation program (IsScalarRuntimeLayer.extend base) ids.projection
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 true false none next) clightTail
        root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueRead : (Runtime.model primitives).read sourceState objectId = some value)
    (decrementStep :
      (Runtime.model primitives).decrement value 1 true false none sourceState
        laterState) :
    ∃ finalMemory laterAllocation,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program (IsScalarRuntimeLayer.extend base) ids.projection
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          finalMemory sourceJoins laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove (fun fvarId => floor fvarId - 1) laterState ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ premise, KeepsDecrement premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
              executionContinuation targetLocals targetTemps finalMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.dec objectId 1 true false none next)
                sourceResult clightTail) := by
  have decMember :
      (ids.dec,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decMember
  have decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decRefMember
  have getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.getRcMember
  have subRcMember :
      (ids.subRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.subRcFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.subRcMember
  have isScalarMember :
      (ids.isScalar, .function (CtorReleaseHeaderClight.isScalarFundef ids)) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.isScalarMember
  have secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.secondCallTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have subDistinct : ids.projection.objectParameter ≠ ids.subParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.objectParameterIdentifier_eq release.subParameterIdentifier_eq
  have getRcDistinct : ids.getRc ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.getRcIdentifier_eq release.objectParameterIdentifier_eq
  have subRcDistinct : ids.subRc ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.subRcIdentifier_eq release.objectParameterIdentifier_eq
  have decRefDistinct : ids.decRef ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.decRefIdentifier_eq release.objectParameterIdentifier_eq
  have isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.isScalarIdentifier_eq release.objectParameterIdentifier_eq
  apply exists_nonfinalDecStepWith (lowered := lowered)
    (executionContinuation := executionContinuation) decrementRefinement
    ⟨DecRef.objectPointerType_eq release, release.decIdentifier_eq, decMember,
      isScalarMember, callDistinct, isScalarDistinct⟩ _ namesNodup functionNames
    positive located counts countsAbove sourceTyped valueRead decrementStep
  intro memory stored block rc valid countAt rcAbove storedEquation locals temps
  obtain ⟨final, ⟨⟨_, _, execution⟩⟩, frame⟩ :=
            DecRef.exists_decHeapExecution program _ objectLayout namesNodup getRcMember
              subRcMember decRefMember isScalarMember secondDistinct callDistinct
              subDistinct getRcDistinct subRcDistinct decRefDistinct isScalarDistinct
              (fun _ => IsScalarRuntimeLayer.heap_external _) valid countAt rcAbove
              storedEquation
  exact ⟨final, ⟨execution.callee locals temps⟩, frame⟩

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
