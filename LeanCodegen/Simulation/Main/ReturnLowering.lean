/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Main.Run

/-!
# Lowering of the generated-main return paths

The exact checked-Clight lowering of the final result conditional of generated `main`.
`InitializationPrefixLoweringData.returnResult` selects its block/block lowering, and
`ReturnResultConditionLoweringData` fixes the result-test call.
`ReturnResultBlockLoweringData` gives the statement-by-statement chains of both result
blocks: the lowering state is threaded through the branches, and each block restores the
locals in scope at its entry.

Supporting lemmas fix the lowering of the integer literals `0` and `1` and define the
runtime functions involved (`ioResultGetValueFunction`, `unboxUInt32Function`). They
also lower the nested exit-code expression, where the result getter and the `uint32`
unboxer each allocate one fresh temporary in the order used by `ToClight.lowerExpr`.
`ReturnResultNoExitLoweringData` and `ReturnResultExitCodeLoweringData` then
describe the two success branches, without and with a process exit code. Each names its
assignment or declaration of the return value, the decrement and the return statement.
-/

namespace LeanCodegen.EmitC.GeneratedMainSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Block/block lowering selected for the final generated result branch.
-/
def InitializationPrefixLoweringData.returnResult
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    BlockBlockIfLowering context data.afterFinalizeTaskManager
      certificate.finalState GeneratedMain.resultIsOk
      [
        .declare .automatic EntryPointClight.signedInt "ret" <|
          some (.expression <|
            GeneratedMain.successfulReturn executable.entryPoint),
        .expression <|
          Direct.runtimeCall "lean_dec_ref" .void
            [EntryPointClight.resultValue],
        .return <| some <|
          EntryPointClight.localExpr "ret"
            EntryPointClight.signedInt
      ]
      [
        .expression <|
          Direct.runtimeCall "lean_io_result_show_error" .void
            [EntryPointClight.resultValue],
        .expression <|
          Direct.runtimeCall "lean_dec_ref" .void
            [EntryPointClight.resultValue],
        .return <| some <| EntryPointClight.integer 1
      ]
      data.returnResultStatement :=
  BlockBlockIfLowering.ofLowering <| by
    simpa [GeneratedMain.returnResult] using
      data.returnResultLowering

/-- The condition of the final result conditional has the exact `lean_io_result_is_ok(res)` lowering
`ResultIsOkLoweringData`. -/
theorem InitializationPrefixLoweringData.returnResultIsOkLowering
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    ResultIsOkLoweringData context data.afterFinalizeTaskManager
      data.returnResult.conditionState
      data.returnResult.conditionResult :=
  ResultIsOkLoweringData.ofLowering
    data.entryBindings_afterFinalizeTaskManager
    data.returnResult.conditionLowering

/--
Proof-relevant exact lowering of the final generated result-test call.
-/
structure ReturnResultConditionLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) where
  resultIdentifier : Clight.Ident
  functionIdentifier : Clight.Ident
  resultTemporary : Clight.Ident
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  functionIdentifier_eq :
    context.identifier "lean_io_result_is_ok" =
      some functionIdentifier
  freshLowering :
    (ToClight.freshTemporary context ScalarClight.boolType).run
        data.afterFinalizeTaskManager =
      .ok
        (resultTemporary, data.returnResult.conditionState)
  lowered_eq :
    data.returnResult.conditionResult = {
      setup := [
        Clight.Statement.call (some resultTemporary)
          (resultIsOkFunction context functionIdentifier)
          [GeneratedMain.resultExpression context resultIdentifier]
      ]
      value := .tempVariable resultTemporary ScalarClight.boolType
    }

/-- Exact result-test lowering data `ReturnResultConditionLoweringData` exists for `data`. -/
theorem
    InitializationPrefixLoweringData.returnResultCondition_nonempty
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    Nonempty (ReturnResultConditionLoweringData data) := by
  obtain ⟨resultIdentifier, functionIdentifier, resultTemporary,
      resultIdentifier_eq, functionIdentifier_eq,
      freshLowering, lowered_eq⟩ :=
    data.returnResultIsOkLowering
  exact ⟨⟨resultIdentifier, functionIdentifier, resultTemporary,
    resultIdentifier_eq, functionIdentifier_eq,
    freshLowering, lowered_eq⟩⟩

/-- The exact lowering data of the final result-test call, chosen from `returnResultCondition_nonempty`. -/
noncomputable def
    InitializationPrefixLoweringData.returnResultCondition
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    ReturnResultConditionLoweringData data :=
  Classical.choice data.returnResultCondition_nonempty

/--
Statement-by-statement lowering chains for both generated final-result
blocks. The lowering state is threaded through both branches, while each
block restores the locals that were in scope at its own entry.
-/
def ReturnResultBlockLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) : Prop :=
  ∃ afterReturnDeclaration afterSuccessDecrement
      afterSuccessReturn afterShowError afterErrorDecrement
      afterErrorReturn : ToClight.State,
    ∃ returnDeclarationStatement successDecrementStatement
        successReturnStatement showErrorStatement
        errorDecrementStatement errorReturnStatement :
        Clight.Statement,
      (ToClight.lowerStatement context
        (.declare .automatic EntryPointClight.signedInt "ret" <|
          some (.expression <|
            GeneratedMain.successfulReturn executable.entryPoint))).run
          data.returnResult.conditionState =
        .ok (returnDeclarationStatement, afterReturnDeclaration) ∧
      (ToClight.lowerStatement context
        (.expression <|
          Direct.runtimeCall "lean_dec_ref" .void
            [EntryPointClight.resultValue])).run
          afterReturnDeclaration =
        .ok (successDecrementStatement, afterSuccessDecrement) ∧
      (ToClight.lowerStatement context
        (.return <| some <|
          EntryPointClight.localExpr "ret"
            EntryPointClight.signedInt)).run
          afterSuccessDecrement =
        .ok (successReturnStatement, afterSuccessReturn) ∧
      data.returnResult.thenStatement =
        Clight.Statement.sourceSeq [
          returnDeclarationStatement,
          successDecrementStatement,
          successReturnStatement
        ] ∧
      data.returnResult.thenState =
        { afterSuccessReturn with
          locals := data.returnResult.conditionState.locals } ∧
      (ToClight.lowerStatement context
        (.expression <|
          Direct.runtimeCall "lean_io_result_show_error" .void
            [EntryPointClight.resultValue])).run
          data.returnResult.thenState =
        .ok (showErrorStatement, afterShowError) ∧
      (ToClight.lowerStatement context
        (.expression <|
          Direct.runtimeCall "lean_dec_ref" .void
            [EntryPointClight.resultValue])).run afterShowError =
        .ok (errorDecrementStatement, afterErrorDecrement) ∧
      (ToClight.lowerStatement context
        (.return <| some <| EntryPointClight.integer 1)).run
          afterErrorDecrement =
        .ok (errorReturnStatement, afterErrorReturn) ∧
      data.returnResult.elseStatement =
        Clight.Statement.sourceSeq [
          showErrorStatement,
          errorDecrementStatement,
          errorReturnStatement
        ] ∧
      certificate.finalState =
        { afterErrorReturn with
          locals := data.returnResult.thenState.locals }

/-- Both blocks of the final result conditional lower statement by statement as recorded by
`ReturnResultBlockLoweringData`. -/
theorem InitializationPrefixLoweringData.returnResultBlocks
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    ReturnResultBlockLoweringData data := by
  let successBlock :=
    BlockLowering.ofLowering data.returnResult.thenLowering
  have successChain :=
    GeneratedMain.StatementChain.ofLowering
      successBlock.bodyLowering
  obtain ⟨afterReturnDeclaration, afterSuccessDecrement,
      returnDeclarationStatement, successDecrementStatement,
      successReturnStatement, returnDeclarationLowering,
      successDecrementLowering, successReturnLowering,
      successStatements_eq⟩ :=
    GeneratedMain.StatementChain.three successChain
  let errorBlock :=
    BlockLowering.ofLowering data.returnResult.elseLowering
  have errorChain :=
    GeneratedMain.StatementChain.ofLowering
      errorBlock.bodyLowering
  obtain ⟨afterShowError, afterErrorDecrement,
      showErrorStatement, errorDecrementStatement,
      errorReturnStatement, showErrorLowering,
      errorDecrementLowering, errorReturnLowering,
      errorStatements_eq⟩ :=
    GeneratedMain.StatementChain.three errorChain
  refine ⟨afterReturnDeclaration, afterSuccessDecrement,
    successBlock.bodyState, afterShowError, afterErrorDecrement,
    errorBlock.bodyState, returnDeclarationStatement,
    successDecrementStatement, successReturnStatement,
    showErrorStatement, errorDecrementStatement,
    errorReturnStatement, returnDeclarationLowering,
    successDecrementLowering, successReturnLowering, ?_,
    successBlock.finalState_eq, showErrorLowering,
    errorDecrementLowering, errorReturnLowering, ?_,
    errorBlock.finalState_eq⟩
  · rw [successBlock.statement_eq, successStatements_eq]
  · rw [errorBlock.statement_eq, errorStatements_eq]

/-- The entry bindings of `argc`, `argv` and `res` still hold in the lowering state after the final result condition. -/
theorem
    InitializationPrefixLoweringData.entryBindings_returnResultConditionState
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    GeneratedMain.EntryBindings context context.target.charSignedness
      data.returnResult.conditionState := by
  obtain ⟨exact⟩ :=
    data.returnResultCondition_nonempty
  have locals_eq :
      data.returnResult.conditionState.locals =
        data.afterFinalizeTaskManager.locals :=
    ToClight.freshTemporary_preserves_locals context
      ScalarClight.boolType data.afterFinalizeTaskManager
      data.returnResult.conditionState exact.resultTemporary
      exact.freshLowering
  simpa only [GeneratedMain.EntryBindings, locals_eq] using
    data.entryBindings_afterFinalizeTaskManager

/-- The entry bindings of `argc`, `argv` and `res` still hold in the lowering state after the then block of the final
result conditional. -/
theorem
    InitializationPrefixLoweringData.entryBindings_returnResultThenState
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    GeneratedMain.EntryBindings context context.target.charSignedness
      data.returnResult.thenState := by
  let block :=
    BlockLowering.ofLowering data.returnResult.thenLowering
  have locals_eq :
      data.returnResult.thenState.locals =
        data.returnResult.conditionState.locals := by
    have state_eq :=
      congrArg (fun state : ToClight.State => state.locals)
        block.finalState_eq
    simpa using state_eq
  simpa only [GeneratedMain.EntryBindings, locals_eq] using
    data.entryBindings_returnResultConditionState

/-- The Clight integer constant `0` of type `signed int`. -/
def integerZeroExpression : Clight.Expr :=
  EntryAdapter.zeroArgument

/--
Successful lowering of the generated signed integer literal `0` fixes the
checked-Clight expression and leaves the lowering state unchanged.
-/
theorem lowerIntegerZeroExpression_ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        (EntryPointClight.integer 0)).run initialState =
      .ok (lowered, finalState)) :
    lowered = {
      setup := []
      value := integerZeroExpression
    } ∧ finalState = initialState := by
  simp only [EntryPointClight.integer, ToClight.lowerExpr,
    ToClight.integerExpr,
    StateT.run_bind, StateT.run_lift, StateT.run_pure] at lowering
  cases result_eq :
      ToClight.integerExprResult context 0 .none
        EntryPointClight.signedInt with
  | error error =>
      rw [result_eq] at lowering
      cases lowering
  | ok expression =>
      rw [result_eq] at lowering
      cases lowering
      have expression_eq :
          expression = integerZeroExpression := by
        unfold ToClight.integerExprResult at result_eq
        split at result_eq <;>
          simp_all [EntryPointClight.signedInt,
            ToClight.ofType, ToClight.intType,
            ToClight.ofSignedness, integerZeroExpression,
            EntryAdapter.zeroArgument,
            EntryAdapter.signedIntType, Bind.bind, Except.bind,
            MonadExcept.throw, MonadExceptOf.throw, throwThe,
            Pure.pure, Except.pure] <;>
          split at result_eq <;>
          simp_all <;>
          split at result_eq <;>
          simp_all
        all_goals
          subst_vars
          simp
      subst expression
      exact ⟨rfl, rfl⟩

/--
Successful lowering of the generated integer literal `1` fixes both its
checked-Clight expression and its state-preserving behavior.
-/
theorem lowerIntegerOneExpression_ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        (EntryPointClight.integer 1)).run initialState =
      .ok (lowered, finalState)) :
    lowered = {
      setup := []
      value := ScalarClight.one
    } ∧ finalState = initialState := by
  have listLowering :
      (ToClight.lowerExprList context
        [EntryPointClight.integer 1]).run initialState =
      .ok
        ((lowered.setup, [lowered.value]), finalState) := by
    rw [ToClight.lowerExprList, StateT.run_bind, lowering]
    simp only [Bind.bind, Except.bind]
    change
      (do
        let tail ← ToClight.lowerExprList context []
        pure
          (lowered.setup ++ tail.1,
            lowered.value :: tail.2)).run finalState =
        .ok ((lowered.setup, [lowered.value]), finalState)
    rw [ToClight.lowerExprList]
    simp [StateT.bind, StateT.pure, StateT.run,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  obtain ⟨setup_eq, values_eq, finalState_eq⟩ :=
    GeneratedMain.lowerIntegerOneArgument_ofLowering listLowering
  injection values_eq with value_eq
  exact ⟨by cases lowered; simp_all, finalState_eq⟩

/-- The exact lowering of `return 1`: the statement is `skip` followed by `return 1`, and the lowering state is
unchanged. -/
def IntegerOneReturnLowering
    (_context : ToClight.Context)
    (initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  finalState = initialState ∧
    statement =
      .sequence .skip
        (.return (some ScalarClight.one))

/-- A successful lowering of the Surface statement `return 1` has the exact shape `IntegerOneReturnLowering`. -/
theorem IntegerOneReturnLowering.ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context
        (.return <| some <| EntryPointClight.integer 1)).run
          initialState =
        .ok (statement, finalState)) :
    IntegerOneReturnLowering context initialState
      statement finalState := by
  rw [ToClight.lowerStatement, StateT.run_bind] at lowering
  cases expressionLowering :
      (ToClight.lowerExpr context
        (EntryPointClight.integer 1)).run initialState with
  | error error =>
      rw [expressionLowering] at lowering
      cases lowering
  | ok result =>
      obtain ⟨lowered, expressionState⟩ := result
      rw [expressionLowering] at lowering
      simp only [Bind.bind, Except.bind, Pure.pure] at lowering
      obtain ⟨lowered_eq, expressionState_eq⟩ :=
        lowerIntegerOneExpression_ofLowering expressionLowering
      subst lowered
      subst expressionState
      cases lowering
      exact ⟨rfl, rfl⟩

export LeanCodegen.EmitC.ScalarClight (uint32Type)

/-- The Clight function type taking one `lean_object *` and returning `resultType`. -/
def objectUnaryFunctionType
    (context : ToClight.Context)
    (resultType : Clight.CType) : Clight.CType :=
  .function [GeneratedMain.objectPointerType context]
    resultType Clight.defaultCallingConvention

/-- The Clight function designator of `lean_io_result_get_value`: the global `identifier` of type
`lean_object * (lean_object *)`. -/
def ioResultGetValueFunction
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier
    (objectUnaryFunctionType context
      (GeneratedMain.objectPointerType context))

/-- The Clight function designator of `lean_unbox_uint32`: the global `identifier` of type
`uint32_t (lean_object *)`. -/
def unboxUInt32Function
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (objectUnaryFunctionType context uint32Type)

/-- The Surface-C exit-code expression `lean_unbox_uint32(lean_io_result_get_value(res))`. -/
def exitCodeSurfaceExpression : Surface.Expr :=
  Direct.runtimeCall "lean_unbox_uint32" .uint32
    [EntryPointClight.ioResultValue]

/--
Checked lowering of the generated nested exit-code expression. The
inner result getter and outer unboxer each produce one fresh temporary, in
the same left-to-right order used by `ToClight.lowerExpr`.
-/
def ExitCodeExpressionLoweringData
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (lowered : ToClight.LoweredExpr) : Prop :=
  ∃ resultIdentifier getValueFunctionIdentifier
      unboxFunctionIdentifier getValueTemporary unboxTemporary :
      Clight.Ident,
    ∃ afterGetValue : ToClight.State,
      context.identifier "res" = some resultIdentifier ∧
      context.identifier "lean_io_result_get_value" =
        some getValueFunctionIdentifier ∧
      context.identifier "lean_unbox_uint32" =
        some unboxFunctionIdentifier ∧
      (ToClight.freshTemporary context
        (GeneratedMain.objectPointerType context)).run initialState =
        .ok (getValueTemporary, afterGetValue) ∧
      (ToClight.freshTemporary context uint32Type).run afterGetValue =
        .ok (unboxTemporary, finalState) ∧
      lowered = {
        setup := [
          .call (some getValueTemporary)
            (ioResultGetValueFunction context
              getValueFunctionIdentifier)
            [GeneratedMain.resultExpression context resultIdentifier],
          .call (some unboxTemporary)
            (unboxUInt32Function context unboxFunctionIdentifier)
            [.tempVariable getValueTemporary
              (GeneratedMain.objectPointerType context)]
        ]
        value := .tempVariable unboxTemporary uint32Type
      }

/-- Given the entry bindings in `initialState`, a successful lowering of `exitCodeSurfaceExpression` has the exact shape
`ExitCodeExpressionLoweringData`. -/
theorem ExitCodeExpressionLoweringData.ofLowering
    {context : ToClight.Context}
    {signedness : Surface.Signedness}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (bindings :
      GeneratedMain.EntryBindings context signedness initialState)
    (lowering :
      (ToClight.lowerExpr context exitCodeSurfaceExpression).run
          initialState =
        .ok (lowered, finalState)) :
    ExitCodeExpressionLoweringData context initialState
      finalState lowered := by
  obtain ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    bindings
  have objectPointerTypeLowering :
      ToClight.ofType context EntryPointClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      GeneratedMain.objectPointerType, ToClight.pointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have uint32TypeLowering :
      ToClight.ofType context .uint32 = .ok uint32Type := by
    simp [ToClight.ofType, ToClight.intType,
      ToClight.ofSignedness, uint32Type,
      Pure.pure, Except.pure]
  have unboxFunctionTypeLowering :
      ToClight.ofType context
          (.function .uint32 [EntryPointClight.objectPointer]) =
        .ok (objectUnaryFunctionType context uint32Type) := by
    simp [ToClight.ofType, ToClight.ofTypes, objectPointerTypeLowering,
      uint32TypeLowering, objectUnaryFunctionType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have getValueFunctionTypeLowering :
      ToClight.ofType context
          (.function EntryPointClight.objectPointer
            [EntryPointClight.objectPointer]) =
        .ok
          (objectUnaryFunctionType context
            (GeneratedMain.objectPointerType context)) := by
    simp [ToClight.ofType, ToClight.ofTypes, objectPointerTypeLowering,
      objectUnaryFunctionType, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
  lowering_cases lowering [exitCodeSurfaceExpression, Direct.runtimeCall,
      Direct.runtimeFunction, EntryPointClight.ioResultValue,
      EntryPointClight.resultValue, EntryPointClight.localExpr,
      ToClight.lowerExpr, ToClight.lowerExprList, ToClight.getLocal,
      ToClight.resolveIdentifier, resultLookup, GeneratedMain.objectPointer_ne_void,
      objectPointerTypeLowering, uint32TypeLowering]
    with unboxFunctionIdentifier unboxFunctionType getValueFunctionIdentifier
      getValueFunctionType ⟨getValueTemporary, afterGetValue⟩
      ⟨unboxTemporary, afterUnbox⟩
  obtain rfl :=
    Except.ok.inj (hunboxFunctionType.symm.trans unboxFunctionTypeLowering)
  obtain rfl := Except.ok.inj
    (hgetValueFunctionType.symm.trans getValueFunctionTypeLowering)
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨resultIdentifier, getValueFunctionIdentifier,
    unboxFunctionIdentifier, getValueTemporary, unboxTemporary,
    afterGetValue, resultIdentifier_eq, hgetValueFunctionIdentifier,
    hunboxFunctionIdentifier, hgetValueTemporary, hunboxTemporary, rfl⟩

/--
Checked-Clight success branch when the generated Lean entry point does
not return a process exit code.
-/
structure ReturnResultNoExitLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) where
  noExitCode : executable.entryPoint.hasExitCode = false
  resultIdentifier : Clight.Ident
  returnIdentifier : Clight.Ident
  decrementFunctionIdentifier : Clight.Ident
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  returnIdentifier_eq :
    context.identifier "ret" = some returnIdentifier
  decrementFunctionIdentifier_eq :
    context.identifier "lean_dec_ref" =
      some decrementFunctionIdentifier
  thenStatement_eq :
    data.returnResult.thenStatement =
      Clight.Statement.sourceSeq [
        .sequence .skip
          (.assign
            (.variable returnIdentifier
              EntryAdapter.signedIntType)
            integerZeroExpression),
        .sequence .skip
          (.call none
            (voidObjectArgumentFunction context
              decrementFunctionIdentifier)
            [GeneratedMain.resultExpression context
              resultIdentifier]),
        .sequence .skip
          (.return
            (some
              (.variable returnIdentifier
                EntryAdapter.signedIntType)))
      ]

/-- If the entry point has no exit code, exact no-exit success-branch lowering data `ReturnResultNoExitLoweringData`
exists for `data`. -/
theorem
    InitializationPrefixLoweringData.returnResultNoExit_nonempty
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate)
    (noExitCode : executable.entryPoint.hasExitCode = false) :
    Nonempty (ReturnResultNoExitLoweringData data) := by
  obtain ⟨afterReturnDeclaration, afterSuccessDecrement,
      afterSuccessReturn, afterShowError, afterErrorDecrement,
      afterErrorReturn, returnDeclarationStatement,
      successDecrementStatement, successReturnStatement,
      showErrorStatement, errorDecrementStatement,
      errorReturnStatement, returnDeclarationLowering,
      successDecrementLowering, successReturnLowering,
      thenStatement_eq, thenState_eq, showErrorLowering,
      errorDecrementLowering, errorReturnLowering,
      elseStatement_eq, finalState_eq⟩ :=
    data.returnResultBlocks
  have returnDeclarationLowering' :
      (ToClight.lowerStatement context
        (.declare .automatic EntryPointClight.signedInt "ret"
          (some (.expression
            (EntryPointClight.integer 0))))).run
          data.returnResult.conditionState =
        .ok
          (returnDeclarationStatement,
            afterReturnDeclaration) := by
    simpa [GeneratedMain.successfulReturn, noExitCode] using
      returnDeclarationLowering
  obtain ⟨completeType, clightType, kind, returnIdentifier,
      identifierState, addedState, loweredValue,
      declarationTypeLowering, identifierLowering,
      addLocal, valueLowering, returnDeclarationStatement_eq⟩ :=
    ToClight.lower_declaration_expression_decompose
      returnDeclarationLowering'
  have declarationType_eq :
      ToClight.declarationType context
          EntryPointClight.signedInt
          (some (.expression
            (EntryPointClight.integer 0))) =
        .ok
          (EntryPointClight.signedInt,
            EntryAdapter.signedIntType,
            .variable) := by
    simp [ToClight.declarationType,
      EntryPointClight.signedInt, ToClight.ofType,
      ToClight.intType, ToClight.ofSignedness,
      EntryAdapter.signedIntType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  rw [declarationType_eq] at declarationTypeLowering
  have declarationTriple_eq :=
    Except.ok.inj declarationTypeLowering
  cases declarationTriple_eq
  obtain ⟨returnIdentifier_eq, identifierState_eq⟩ :=
    ToClight.resolveIdentifier_success identifierLowering
  have valueEq :=
    lowerIntegerZeroExpression_ofLowering valueLowering
  obtain ⟨loweredValue_eq, afterReturnDeclaration_eq⟩ :=
    valueEq
  subst loweredValue
  have returnDeclarationStatement_eq' :
      returnDeclarationStatement =
        .sequence .skip
          (.assign
            (.variable returnIdentifier
              EntryAdapter.signedIntType)
            integerZeroExpression) := by
    simpa [ToClight.assignLValue, ToClight.localExpr,
      Clight.Statement.makeSeq,
      Clight.Statement.makeSeqFrom] using
      returnDeclarationStatement_eq
  obtain ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    data.entryBindings_returnResultConditionState
  have argcAdded :=
    ToClight.addDeclaredLocal_preserves_local addLocal
      (identifierState_eq ▸ argcLookup)
  have argvAdded :=
    ToClight.addDeclaredLocal_preserves_local addLocal
      (identifierState_eq ▸ argvLookup)
  have resultAdded :=
    ToClight.addDeclaredLocal_preserves_local addLocal
      (identifierState_eq ▸ resultLookup)
  have entryBindingsAfterDeclaration :
      GeneratedMain.EntryBindings context
        context.target.charSignedness afterReturnDeclaration := by
    refine ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      ?_, ?_, ?_⟩
    · simpa [afterReturnDeclaration_eq] using argcAdded
    · simpa [afterReturnDeclaration_eq] using argvAdded
    · simpa [afterReturnDeclaration_eq] using resultAdded
  have decrement :
      ObjectVoidCallLowering context "lean_dec_ref"
        afterReturnDeclaration successDecrementStatement
        afterSuccessDecrement :=
    ObjectVoidCallLowering.ofLowering
      entryBindingsAfterDeclaration successDecrementLowering
  obtain ⟨decrementResultIdentifier,
      decrementFunctionIdentifier,
      decrementResultIdentifier_eq,
      decrementFunctionIdentifier_eq,
      afterSuccessDecrement_eq,
      successDecrementStatement_eq⟩ :=
    decrement
  rw [resultIdentifier_eq] at decrementResultIdentifier_eq
  injection decrementResultIdentifier_eq with
    decrementResultIdentifier_eq'
  subst decrementResultIdentifier
  have returnLookupAdded :=
    ToClight.addDeclaredLocal_resolves addLocal
  have returnLookupAfterDeclaration :
      ToClight.findLocal? "ret"
          afterReturnDeclaration.locals =
        some {
          sourceName := "ret"
          identifier := returnIdentifier
          type := EntryAdapter.signedIntType
          kind := .variable
        } := by
    simpa [afterReturnDeclaration_eq] using returnLookupAdded
  have returnLookupAfterDecrement :
      ToClight.findLocal? "ret"
          afterSuccessDecrement.locals =
        some {
          sourceName := "ret"
          identifier := returnIdentifier
          type := EntryAdapter.signedIntType
          kind := .variable
        } := by
    simpa [afterSuccessDecrement_eq] using
      returnLookupAfterDeclaration
  let returnBinding : ToClight.LocalBinding := {
    sourceName := "ret"
    identifier := returnIdentifier
    type := EntryAdapter.signedIntType
    kind := .variable
  }
  have returnLowering :=
    SemanticBridge.lower_local_return context
      afterSuccessDecrement returnBinding "ret"
      EntryPointClight.signedInt
      (by simpa [returnBinding] using
        returnLookupAfterDecrement)
  have successReturnStatement_eq' :
      successReturnStatement =
        .sequence .skip
          (.return
            (some
              (.variable returnIdentifier
                EntryAdapter.signedIntType))) := by
    have successReturnLowering' :
        (ToClight.lowerStatement context
          (.return <| some <|
            .local "ret" EntryPointClight.signedInt)).run
              afterSuccessDecrement =
          .ok (successReturnStatement, afterSuccessReturn) := by
      simpa [EntryPointClight.localExpr] using
        successReturnLowering
    rw [returnLowering] at successReturnLowering'
    simpa [returnBinding, ToClight.localExpr,
      ToClight.decayArray, Clight.Expr.typeOf,
      EntryAdapter.signedIntType] using
      (congrArg Prod.fst
        (Except.ok.inj successReturnLowering')).symm
  exact ⟨⟨noExitCode, resultIdentifier,
    returnIdentifier, decrementFunctionIdentifier,
    resultIdentifier_eq, returnIdentifier_eq,
    decrementFunctionIdentifier_eq, by
      rw [thenStatement_eq, returnDeclarationStatement_eq',
        successDecrementStatement_eq,
        successReturnStatement_eq']⟩⟩

/-- The exact no-exit success-branch lowering data for an entry point without an exit code, chosen from
`returnResultNoExit_nonempty`. -/
noncomputable def
    InitializationPrefixLoweringData.returnResultNoExit
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate)
    (noExitCode : executable.entryPoint.hasExitCode = false) :
    ReturnResultNoExitLoweringData data :=
  Classical.choice
    (data.returnResultNoExit_nonempty noExitCode)

/-- The lowered statement `ret = 0` of the no-exit success branch. -/
def ReturnResultNoExitLoweringData.assignmentStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultNoExitLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.assign
      (.variable exact.returnIdentifier
        EntryAdapter.signedIntType)
      integerZeroExpression)

/-- The lowered statement `lean_dec_ref(res)` of the no-exit success branch. -/
def ReturnResultNoExitLoweringData.decrementStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultNoExitLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.call none
      (voidObjectArgumentFunction context
        exact.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        exact.resultIdentifier])

/-- The lowered statement `return ret` of the no-exit success branch. -/
def ReturnResultNoExitLoweringData.returnStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultNoExitLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.return
      (some
        (.variable exact.returnIdentifier
          EntryAdapter.signedIntType)))

/-- The lowered then branch of the result conditional is the right-nested sequence of `assignmentStatement`,
`decrementStatement` and `returnStatement`. -/
theorem ReturnResultNoExitLoweringData.thenStatement_eq_named
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultNoExitLoweringData data) :
    data.returnResult.thenStatement =
      .sequence exact.assignmentStatement
        (.sequence exact.decrementStatement
          exact.returnStatement) := by
  simpa [ReturnResultNoExitLoweringData.assignmentStatement,
    ReturnResultNoExitLoweringData.decrementStatement,
    ReturnResultNoExitLoweringData.returnStatement,
    Clight.Statement.sourceSeq,
    Clight.Statement.sourceSequence] using exact.thenStatement_eq

/--
Checked-Clight success branch when the generated Lean entry point
provides a process exit code.
-/
structure ReturnResultExitCodeLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) where
  hasExitCode : executable.entryPoint.hasExitCode = true
  resultIdentifier : Clight.Ident
  returnIdentifier : Clight.Ident
  getValueFunctionIdentifier : Clight.Ident
  unboxFunctionIdentifier : Clight.Ident
  getValueTemporary : Clight.Ident
  unboxTemporary : Clight.Ident
  decrementFunctionIdentifier : Clight.Ident
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  returnIdentifier_eq :
    context.identifier "ret" = some returnIdentifier
  getValueFunctionIdentifier_eq :
    context.identifier "lean_io_result_get_value" =
      some getValueFunctionIdentifier
  unboxFunctionIdentifier_eq :
    context.identifier "lean_unbox_uint32" =
      some unboxFunctionIdentifier
  decrementFunctionIdentifier_eq :
    context.identifier "lean_dec_ref" =
      some decrementFunctionIdentifier
  thenStatement_eq :
    data.returnResult.thenStatement =
      Clight.Statement.sourceSeq [
        Clight.Statement.makeSeq [
          .call (some getValueTemporary)
            (ioResultGetValueFunction context
              getValueFunctionIdentifier)
            [GeneratedMain.resultExpression context resultIdentifier],
          .call (some unboxTemporary)
            (unboxUInt32Function context unboxFunctionIdentifier)
            [.tempVariable getValueTemporary
              (GeneratedMain.objectPointerType context)],
          .assign
            (.variable returnIdentifier
              EntryAdapter.signedIntType)
            (.tempVariable unboxTemporary uint32Type)
        ],
        .sequence .skip
          (.call none
            (voidObjectArgumentFunction context
              decrementFunctionIdentifier)
            [GeneratedMain.resultExpression context resultIdentifier]),
        .sequence .skip
          (.return
            (some
              (.variable returnIdentifier
                EntryAdapter.signedIntType)))
      ]

/-- If the entry point has an exit code, exact exit-code success-branch lowering data `ReturnResultExitCodeLoweringData`
exists for `data`. -/
theorem
    InitializationPrefixLoweringData.returnResultExitCode_nonempty
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate)
    (hasExitCode : executable.entryPoint.hasExitCode = true) :
    Nonempty (ReturnResultExitCodeLoweringData data) := by
  obtain ⟨afterReturnDeclaration, afterSuccessDecrement,
      afterSuccessReturn, afterShowError, afterErrorDecrement,
      afterErrorReturn, returnDeclarationStatement,
      successDecrementStatement, successReturnStatement,
      showErrorStatement, errorDecrementStatement,
      errorReturnStatement, returnDeclarationLowering,
      successDecrementLowering, successReturnLowering,
      thenStatement_eq, thenState_eq, showErrorLowering,
      errorDecrementLowering, errorReturnLowering,
      elseStatement_eq, finalState_eq⟩ :=
    data.returnResultBlocks
  have returnDeclarationLowering' :
      (ToClight.lowerStatement context
        (.declare .automatic EntryPointClight.signedInt "ret"
          (some (.expression exitCodeSurfaceExpression)))).run
          data.returnResult.conditionState =
        .ok
          (returnDeclarationStatement,
            afterReturnDeclaration) := by
    simpa [GeneratedMain.successfulReturn, hasExitCode,
      exitCodeSurfaceExpression, EntryPointClight.ioResultValue] using
      returnDeclarationLowering
  obtain ⟨completeType, clightType, kind, returnIdentifier,
      identifierState, addedState, loweredValue,
      declarationTypeLowering, identifierLowering,
      addLocal, valueLowering, returnDeclarationStatement_eq⟩ :=
    ToClight.lower_declaration_expression_decompose
      returnDeclarationLowering'
  have declarationType_eq :
      ToClight.declarationType context
          EntryPointClight.signedInt
          (some (.expression exitCodeSurfaceExpression)) =
        .ok
          (EntryPointClight.signedInt,
            EntryAdapter.signedIntType,
            .variable) := by
    simp [ToClight.declarationType,
      EntryPointClight.signedInt, ToClight.ofType,
      ToClight.intType, ToClight.ofSignedness,
      EntryAdapter.signedIntType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  rw [declarationType_eq] at declarationTypeLowering
  have declarationTriple_eq :=
    Except.ok.inj declarationTypeLowering
  cases declarationTriple_eq
  obtain ⟨returnIdentifier_eq, identifierState_eq⟩ :=
    ToClight.resolveIdentifier_success identifierLowering
  obtain ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    data.entryBindings_returnResultConditionState
  have argcAdded :=
    ToClight.addDeclaredLocal_preserves_local addLocal
      (identifierState_eq ▸ argcLookup)
  have argvAdded :=
    ToClight.addDeclaredLocal_preserves_local addLocal
      (identifierState_eq ▸ argvLookup)
  have resultAdded :=
    ToClight.addDeclaredLocal_preserves_local addLocal
      (identifierState_eq ▸ resultLookup)
  have entryBindingsAdded :
      GeneratedMain.EntryBindings context
        context.target.charSignedness addedState := by
    exact ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcAdded, argvAdded, resultAdded⟩
  have valueEq :
      ExitCodeExpressionLoweringData context addedState
        afterReturnDeclaration loweredValue :=
    ExitCodeExpressionLoweringData.ofLowering
      entryBindingsAdded valueLowering
  obtain ⟨exitResultIdentifier, getValueFunctionIdentifier,
      unboxFunctionIdentifier, getValueTemporary, unboxTemporary,
      afterGetValue, exitResultIdentifier_eq,
      getValueFunctionIdentifier_eq, unboxFunctionIdentifier_eq,
      getValueFresh, unboxFresh, loweredValue_eq⟩ :=
    valueEq
  rw [resultIdentifier_eq] at exitResultIdentifier_eq
  injection exitResultIdentifier_eq with exitResultIdentifier_eq'
  subst exitResultIdentifier
  subst loweredValue
  have returnDeclarationStatement_eq' :
      returnDeclarationStatement =
        Clight.Statement.makeSeq [
          .call (some getValueTemporary)
            (ioResultGetValueFunction context
              getValueFunctionIdentifier)
            [GeneratedMain.resultExpression context resultIdentifier],
          .call (some unboxTemporary)
            (unboxUInt32Function context unboxFunctionIdentifier)
            [.tempVariable getValueTemporary
              (GeneratedMain.objectPointerType context)],
          .assign
            (.variable returnIdentifier
              EntryAdapter.signedIntType)
            (.tempVariable unboxTemporary uint32Type)
        ] := by
    simpa [ToClight.assignLValue, ToClight.localExpr] using
      returnDeclarationStatement_eq
  have valueLocals_eq :
      afterReturnDeclaration.locals = addedState.locals :=
    (ToClight.lowerExpr_preservesLocals context
      exitCodeSurfaceExpression)
      addedState
      {
        setup := [
          .call (some getValueTemporary)
            (ioResultGetValueFunction context
              getValueFunctionIdentifier)
            [GeneratedMain.resultExpression context resultIdentifier],
          .call (some unboxTemporary)
            (unboxUInt32Function context unboxFunctionIdentifier)
            [.tempVariable getValueTemporary
              (GeneratedMain.objectPointerType context)]
        ]
        value := .tempVariable unboxTemporary uint32Type
      }
      afterReturnDeclaration valueLowering
  have entryBindingsAfterDeclaration :
      GeneratedMain.EntryBindings context
        context.target.charSignedness afterReturnDeclaration := by
    refine ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      ?_, ?_, ?_⟩
    · rw [valueLocals_eq]
      exact argcAdded
    · rw [valueLocals_eq]
      exact argvAdded
    · rw [valueLocals_eq]
      exact resultAdded
  have decrement :
      ObjectVoidCallLowering context "lean_dec_ref"
        afterReturnDeclaration successDecrementStatement
        afterSuccessDecrement :=
    ObjectVoidCallLowering.ofLowering
      entryBindingsAfterDeclaration successDecrementLowering
  obtain ⟨decrementResultIdentifier,
      decrementFunctionIdentifier,
      decrementResultIdentifier_eq,
      decrementFunctionIdentifier_eq,
      afterSuccessDecrement_eq,
      successDecrementStatement_eq⟩ :=
    decrement
  rw [resultIdentifier_eq] at decrementResultIdentifier_eq
  injection decrementResultIdentifier_eq with
    decrementResultIdentifier_eq'
  subst decrementResultIdentifier
  have returnLookupAdded :=
    ToClight.addDeclaredLocal_resolves addLocal
  have returnLookupAfterDeclaration :
      ToClight.findLocal? "ret"
          afterReturnDeclaration.locals =
        some {
          sourceName := "ret"
          identifier := returnIdentifier
          type := EntryAdapter.signedIntType
          kind := .variable
        } := by
    rw [valueLocals_eq]
    simpa using returnLookupAdded
  have returnLookupAfterDecrement :
      ToClight.findLocal? "ret"
          afterSuccessDecrement.locals =
        some {
          sourceName := "ret"
          identifier := returnIdentifier
          type := EntryAdapter.signedIntType
          kind := .variable
        } := by
    simpa [afterSuccessDecrement_eq] using
      returnLookupAfterDeclaration
  let returnBinding : ToClight.LocalBinding := {
    sourceName := "ret"
    identifier := returnIdentifier
    type := EntryAdapter.signedIntType
    kind := .variable
  }
  have returnLowering :=
    SemanticBridge.lower_local_return context
      afterSuccessDecrement returnBinding "ret"
      EntryPointClight.signedInt
      (by simpa [returnBinding] using
        returnLookupAfterDecrement)
  have successReturnStatement_eq' :
      successReturnStatement =
        .sequence .skip
          (.return
            (some
              (.variable returnIdentifier
                EntryAdapter.signedIntType))) := by
    have successReturnLowering' :
        (ToClight.lowerStatement context
          (.return <| some <|
            .local "ret" EntryPointClight.signedInt)).run
              afterSuccessDecrement =
          .ok (successReturnStatement, afterSuccessReturn) := by
      simpa [EntryPointClight.localExpr] using
        successReturnLowering
    rw [returnLowering] at successReturnLowering'
    simpa [returnBinding, ToClight.localExpr,
      ToClight.decayArray, Clight.Expr.typeOf,
      EntryAdapter.signedIntType] using
      (congrArg Prod.fst
        (Except.ok.inj successReturnLowering')).symm
  exact ⟨⟨hasExitCode, resultIdentifier, returnIdentifier,
    getValueFunctionIdentifier, unboxFunctionIdentifier,
    getValueTemporary, unboxTemporary,
    decrementFunctionIdentifier, resultIdentifier_eq,
    returnIdentifier_eq, getValueFunctionIdentifier_eq,
    unboxFunctionIdentifier_eq,
    decrementFunctionIdentifier_eq, by
      rw [thenStatement_eq, returnDeclarationStatement_eq',
        successDecrementStatement_eq,
        successReturnStatement_eq']⟩⟩

/-- The exact exit-code success-branch lowering data for an entry point with an exit code, chosen from
`returnResultExitCode_nonempty`. -/
noncomputable def
    InitializationPrefixLoweringData.returnResultExitCode
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate)
    (hasExitCode : executable.entryPoint.hasExitCode = true) :
    ReturnResultExitCodeLoweringData data :=
  Classical.choice
    (data.returnResultExitCode_nonempty hasExitCode)

/-- The lowered declaration `ret = lean_unbox_uint32(lean_io_result_get_value(res))`: the two calls into their fresh
temporaries and the store into `ret`, joined by `makeSeq`. -/
def ReturnResultExitCodeLoweringData.declarationStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultExitCodeLoweringData data) :
    Clight.Statement :=
  Clight.Statement.makeSeq [
    .call (some exact.getValueTemporary)
      (ioResultGetValueFunction context
        exact.getValueFunctionIdentifier)
      [GeneratedMain.resultExpression context exact.resultIdentifier],
    .call (some exact.unboxTemporary)
      (unboxUInt32Function context exact.unboxFunctionIdentifier)
      [.tempVariable exact.getValueTemporary
        (GeneratedMain.objectPointerType context)],
    .assign
      (.variable exact.returnIdentifier
        EntryAdapter.signedIntType)
      (.tempVariable exact.unboxTemporary uint32Type)
  ]

/-- The lowered statement `lean_dec_ref(res)` of the exit-code success branch. -/
def ReturnResultExitCodeLoweringData.decrementStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultExitCodeLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.call none
      (voidObjectArgumentFunction context
        exact.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context exact.resultIdentifier])

/-- The lowered statement `return ret` of the exit-code success branch. -/
def ReturnResultExitCodeLoweringData.returnStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultExitCodeLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.return
      (some
        (.variable exact.returnIdentifier
          EntryAdapter.signedIntType)))

/-- The lowered then branch of the result conditional is the right-nested sequence of `declarationStatement`,
`decrementStatement` and `returnStatement`. -/
theorem ReturnResultExitCodeLoweringData.thenStatement_eq_named
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : ReturnResultExitCodeLoweringData data) :
    data.returnResult.thenStatement =
      .sequence exact.declarationStatement
        (.sequence exact.decrementStatement
          exact.returnStatement) := by
  simpa [ReturnResultExitCodeLoweringData.declarationStatement,
    ReturnResultExitCodeLoweringData.decrementStatement,
    ReturnResultExitCodeLoweringData.returnStatement,
    Clight.Statement.makeSeq, Clight.Statement.makeSeqFrom,
    Clight.Statement.sourceSeq,
    Clight.Statement.sourceSequence] using exact.thenStatement_eq

end LeanCodegen.EmitC.GeneratedMainSimulation
