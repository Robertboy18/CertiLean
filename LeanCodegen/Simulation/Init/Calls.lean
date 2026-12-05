/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Box
import LeanCodegen.Simulation.Init.Lowering

/-!
# Lowering of module-initializer calls

Inversions of the checked Clight lowering of the calls in a generated module
initializer. `SuccessfulCallLoweringData` exposes every state transition of one
successful non-void call lowering, and singleton expression lists are inverted alongside
it. For imported initializers the module fixes the function type and expression, the
fresh-call-then-store shape of the assignment (`ImportedAssignmentLoweringData`), the
error guard through `lean_io_result_is_error` with its return/skip conditional
(`ReturnSkipIfLowering`, `ImportedGuardLoweringData`), and the closing `lean_dec_ref`
(`ImportedDecrementLoweringData`).

The successful result at the end of every initializer, built by `lean_io_result_mk_ok`
around `lean_box(0)`, is treated last: the call types of `lean_box` and
`lean_io_result_mk_ok` agree with the pinned header, `OkZeroExpressionLoweringData`
inverts the two-call lowering, and `OkZeroFinalReturnLoweringData` recovers the terminal
return statement.
-/

namespace LeanCodegen.EmitC.InitializationSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

open GeneratedMainSimulation

/--
Proof-relevant inversion of one successful non-void call expression lowering.
This exposes every state transition used by the ANF conversion.
-/
structure SuccessfulCallLoweringData
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (function : Surface.Expr)
    (arguments : List Surface.Expr)
    (result : Surface.CType)
    (lowered : ToClight.LoweredExpr) where
  loweredFunction : ToClight.LoweredExpr
  functionState : ToClight.State
  argumentSetup : List Clight.Statement
  argumentValues : List Clight.Expr
  argumentState : ToClight.State
  resultType : Clight.CType
  resultTemporary : Clight.Ident
  functionLowering :
    (ToClight.lowerExpr context function).run initialState =
      .ok (loweredFunction, functionState)
  argumentLowering :
    (ToClight.lowerExprList context arguments).run functionState =
      .ok ((argumentSetup, argumentValues), argumentState)
  resultTypeLowering :
    ToClight.ofType context result = .ok resultType
  freshLowering :
    (ToClight.freshTemporary context resultType).run argumentState =
      .ok (resultTemporary, finalState)
  lowered_eq :
    lowered = {
      setup :=
        loweredFunction.setup ++ argumentSetup ++
          [.call (some resultTemporary)
            loweredFunction.value argumentValues]
      value := .tempVariable resultTemporary resultType
    }

/-- Invert the lowering of any successful non-void call. -/
theorem SuccessfulCallLoweringData.nonempty
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {function : Surface.Expr}
    {arguments : List Surface.Expr}
    {result : Surface.CType}
    {lowered : ToClight.LoweredExpr}
    (nonvoid : result ≠ .void)
    (lowering :
      (ToClight.lowerExpr context
        (.call function arguments result)).run initialState =
      .ok (lowered, finalState)) :
    Nonempty
      (SuccessfulCallLoweringData context initialState finalState
        function arguments result lowered) := by
  lowering_cases lowering [ToClight.lowerExpr, nonvoid]
    with ⟨loweredFunction, functionState⟩ ⟨arguments, argumentState⟩
      resultType ⟨resultTemporary, freshState⟩
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨{
    loweredFunction
    functionState
    argumentSetup := arguments.1
    argumentValues := arguments.2
    argumentState
    resultType
    resultTemporary
    functionLowering := hloweredFunction
    argumentLowering := harguments
    resultTypeLowering := hresultType
    freshLowering := hresultTemporary
    lowered_eq := rfl
  }⟩

/--
Invert the lowering of a singleton expression list. The list
lowering contributes exactly the head setup and value, and the empty tail
does not change the state.
-/
theorem singletonExpressionListLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {expression : Surface.Expr}
    {statements : List Clight.Statement}
    {values : List Clight.Expr}
    (lowering :
      (ToClight.lowerExprList context [expression]).run initialState =
        .ok ((statements, values), finalState)) :
    ∃ lowered,
      (ToClight.lowerExpr context expression).run initialState =
        .ok (lowered, finalState) ∧
      statements = lowered.setup ∧
      values = [lowered.value] := by
  lowering_cases lowering [ToClight.lowerExprList] with ⟨lowered, headState⟩
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := lowering
  exact ⟨lowered, hlowered, List.append_nil _, rfl⟩

/--
Checked type translation for an imported module-initialization
function.
-/
theorem ofType_importedInitializationFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function InitializationClight.objectPointer [.uint8]) =
      .ok (GeneratedMain.initializationFunctionType context) := by
  simp [InitializationClight.objectPointer,
    Surface.CType.leanObjectPointer,
    ToClight.ofType, ToClight.ofTypes,
    ToClight.pointerType,
    ScalarClight.uint8Type,
    GeneratedMain.initializationFunctionType,
    GeneratedMain.objectPointerType,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/--
Any successful lowering of an imported initializer function expression
recovers its immutable identifier, exact function expression, and unchanged
state.
-/
theorem importedInitializationFunctionLowering_ofLowering
    {context : ToClight.Context}
    {name : String}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        (Direct.runtimeFunction name
          InitializationClight.objectPointer
          [InitializationClight.builtinValue])).run initialState =
        .ok (lowered, finalState)) :
    ∃ identifier,
      context.identifier name = some identifier ∧
      lowered = {
        setup := []
        value :=
          GeneratedMain.initializationFunction context identifier
      } ∧
      finalState = initialState := by
  lowering_cases lowering [Direct.runtimeFunction, ToClight.lowerExpr,
      ToClight.resolveIdentifier]
    with identifier functionType
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans (ofType_importedInitializationFunction context))
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨identifier, hidentifier, rfl, rfl⟩

/--
The lowering of an imported-initializer assignment has exactly the
fresh-call-then-store Clight shape determined by its live generated locals.
-/
theorem ImportedAssignmentLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState)
    (bindings : InitializerLocalBindings data initialState) :
    Nonempty (ImportedAssignmentLoweringData data lowering) := by
  let resultBinding : ToClight.LocalBinding := {
    sourceName := "res"
    identifier := data.body.resultIdentifier
    type := GeneratedMain.objectPointerType context
    kind := .variable
  }
  let builtinBinding : ToClight.LocalBinding := {
    sourceName := "builtin"
    identifier := data.builtinIdentifier
    type := ScalarClight.uint8Type
    kind := .variable
  }
  have lowerLeft :
      (ToClight.lowerLValue context
        InitializationClight.resultValue).run initialState =
      .ok
        (([], .variable
          (GeneratedMain.resultExpression context
            data.body.resultIdentifier)),
          initialState) := by
    simpa [InitializationClight.resultValue,
      InitializationClight.localExpr, resultBinding,
      GeneratedMain.resultExpression,
      ToClight.localExpr, ToClight.decayArray] using
      (SemanticBridge.lower_local_lvalue context initialState
        resultBinding "res" InitializationClight.objectPointer
        (by simpa [resultBinding] using bindings.result)
        rfl)
  have lowerArguments :
      (ToClight.lowerExprList context
        [InitializationClight.builtinValue]).run initialState =
      .ok (([], [builtinExpression data]), initialState) := by
    simpa [InitializationClight.builtinValue,
      InitializationClight.localExpr, builtinBinding,
      builtinExpression, ToClight.localExpr,
      ToClight.decayArray, Clight.Expr.typeOf,
      ScalarClight.uint8Type] using
      (ToClight.lower_single_local_expression_list
        context initialState builtinBinding "builtin" .uint8
        (by simpa [builtinBinding] using bindings.builtin))
  have resultTypeLowering :
      ToClight.ofType context InitializationClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [InitializationClight.objectPointer,
      Surface.CType.leanObjectPointer,
      ToClight.ofType, ToClight.pointerType,
      GeneratedMain.objectPointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have actualLowering :
      (ToClight.lowerStatement context
        (.assign InitializationClight.resultValue
          (Direct.runtimeCall name
            InitializationClight.objectPointer
            [InitializationClight.builtinValue]))).run initialState =
        .ok
          (lowering.assignmentStatement,
            lowering.afterAssignment) := by
    simpa [InitializationClight.Statement.toSurface] using
      lowering.assignmentLowering
  have successfulRight := actualLowering
  rw [ToClight.lowerStatement, StateT.run_bind,
    lowerLeft] at successfulRight
  change
    (do
      let right' ← ToClight.lowerExpr context
        (Direct.runtimeCall name
          InitializationClight.objectPointer
          [InitializationClight.builtinValue])
      pure <| Clight.Statement.makeSeq
        ([] ++ right'.setup ++
          [ToClight.assignLValue
            (.variable
              (GeneratedMain.resultExpression context
                data.body.resultIdentifier))
            right'.value])).run initialState =
      .ok
        (lowering.assignmentStatement,
          lowering.afterAssignment) at successfulRight
  cases rightLowering :
      (ToClight.lowerExpr context
        (Direct.runtimeCall name
          InitializationClight.objectPointer
          [InitializationClight.builtinValue])).run initialState with
  | error error =>
      rw [StateT.run_bind, rightLowering] at successfulRight
      cases successfulRight
  | ok rightResult =>
      obtain ⟨loweredRight, rightState⟩ := rightResult
      rw [StateT.run_bind, rightLowering] at successfulRight
      simp only [Bind.bind, Except.bind,
        Pure.pure] at successfulRight
      have rightOutput_eq := Except.ok.inj successfulRight
      have rightState_eq :
          rightState = lowering.afterAssignment :=
        congrArg Prod.snd rightOutput_eq
      obtain ⟨callData⟩ :=
        SuccessfulCallLoweringData.nonempty
          (context := context)
          (initialState := initialState)
          (finalState := rightState)
          (function :=
            Direct.runtimeFunction name
              InitializationClight.objectPointer
              [InitializationClight.builtinValue])
          (arguments := [InitializationClight.builtinValue])
          (result := InitializationClight.objectPointer)
          (lowered := loweredRight)
          (by intro equality; cases equality)
          (by simpa [Direct.runtimeCall] using rightLowering)
      obtain ⟨functionIdentifier, functionIdentifier_eq,
          loweredFunction_eq, functionState_eq⟩ :=
        importedInitializationFunctionLowering_ofLowering
          callData.functionLowering
      have argumentLowering := callData.argumentLowering
      rw [functionState_eq, lowerArguments] at argumentLowering
      have argumentOutput_eq := Except.ok.inj argumentLowering
      have argumentSetup_eq :
          callData.argumentSetup = [] := by
        exact
          (congrArg (fun output => output.1.1)
            argumentOutput_eq).symm
      have argumentValues_eq :
          callData.argumentValues = [builtinExpression data] := by
        exact
          (congrArg (fun output => output.1.2)
            argumentOutput_eq).symm
      have argumentState_eq :
          callData.argumentState = initialState := by
        exact
          (congrArg (fun output => output.2)
            argumentOutput_eq).symm
      have resultType_eq :
          callData.resultType =
            GeneratedMain.objectPointerType context := by
        have actualResultTypeLowering :=
          callData.resultTypeLowering
        rw [resultTypeLowering] at actualResultTypeLowering
        exact (Except.ok.inj actualResultTypeLowering).symm
      have freshLowering :
          (ToClight.freshTemporary context
            (GeneratedMain.objectPointerType context)).run initialState =
          .ok
            (callData.resultTemporary,
              lowering.afterAssignment) := by
        simpa [argumentState_eq, resultType_eq,
          rightState_eq] using
          callData.freshLowering
      have lowerFunction :
          (ToClight.lowerExpr context
            (Direct.runtimeFunction name
              InitializationClight.objectPointer
              [InitializationClight.builtinValue])).run initialState =
          .ok
            ({
              setup := []
              value :=
                GeneratedMain.initializationFunction context
                  functionIdentifier
            }, initialState) := by
        simpa [functionState_eq, loweredFunction_eq] using
          callData.functionLowering
      have expectedLowering :=
        ToClight.lower_assignment_call_no_setup
          context initialState initialState initialState initialState
          lowering.afterAssignment
          InitializationClight.resultValue
          (Direct.runtimeFunction name
            InitializationClight.objectPointer
            [InitializationClight.builtinValue])
          [InitializationClight.builtinValue]
          InitializationClight.objectPointer
          (.variable
            (GeneratedMain.resultExpression context
              data.body.resultIdentifier))
          (GeneratedMain.initializationFunction context
            functionIdentifier)
          [builtinExpression data]
          (GeneratedMain.objectPointerType context)
          callData.resultTemporary
          (by intro equality; cases equality)
          lowerLeft lowerFunction lowerArguments
          resultTypeLowering freshLowering
      have expectedLoweringEq :
          (ToClight.lowerStatement context
            (.assign InitializationClight.resultValue
              (Direct.runtimeCall name
                InitializationClight.objectPointer
                [InitializationClight.builtinValue]))).run initialState =
            .ok
              (.sequence
                (.sequence .skip
                  (.call (some callData.resultTemporary)
                    (GeneratedMain.initializationFunction context
                      functionIdentifier)
                    [builtinExpression data]))
                (ToClight.assignLValue
                  (.variable
                    (GeneratedMain.resultExpression context
                      data.body.resultIdentifier))
                  (.tempVariable callData.resultTemporary
                    (GeneratedMain.objectPointerType context))),
                lowering.afterAssignment) := by
        simpa [Direct.runtimeCall] using expectedLowering
      rw [expectedLoweringEq] at actualLowering
      have output_eq := Except.ok.inj actualLowering
      have statement_eq :
          lowering.assignmentStatement =
            .sequence
              (.sequence .skip
                (.call (some callData.resultTemporary)
                  (GeneratedMain.initializationFunction context
                    functionIdentifier)
                  [builtinExpression data]))
              (.assign
                (GeneratedMain.resultExpression context
                  data.body.resultIdentifier)
                (.tempVariable callData.resultTemporary
                  (GeneratedMain.objectPointerType context))) := by
        simpa [ToClight.assignLValue] using
          (congrArg Prod.fst output_eq).symm
      exact ⟨{
        functionIdentifier
        resultTemporary := callData.resultTemporary
        functionIdentifier_eq
        freshLowering
        statement_eq
      }⟩

/-- Checked type translation for `lean_io_result_is_error`. -/
theorem ofType_ioResultIsErrorFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .bool [InitializationClight.objectPointer]) =
      .ok (resultIsOkFunctionType context) := by
  simp [InitializationClight.objectPointer,
    Surface.CType.leanObjectPointer,
    ToClight.ofType, ToClight.ofTypes,
    ToClight.pointerType,
    resultIsOkFunctionType,
    ScalarClight.boolType,
    GeneratedMain.objectPointerType,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/--
Any successful lowering of the error-test helper recovers its immutable
identifier, exact function expression, and unchanged lowering state.
-/
theorem ioResultIsErrorFunctionLowering_ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        (Direct.runtimeFunction
          "lean_io_result_is_error" .bool
          [InitializationClight.resultValue])).run initialState =
        .ok (lowered, finalState)) :
    ∃ identifier,
      context.identifier "lean_io_result_is_error" =
        some identifier ∧
      lowered = {
        setup := []
        value := resultIsOkFunction context identifier
      } ∧
      finalState = initialState := by
  lowering_cases lowering [Direct.runtimeFunction, ToClight.lowerExpr,
      ToClight.resolveIdentifier]
    with identifier functionType
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans (ofType_ioResultIsErrorFunction context))
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨identifier, hidentifier, rfl, rfl⟩

/--
Proof-relevant checked lowering for a direct return/skip conditional. The
generated initialization guard uses this exact Surface C statement shape.
-/
structure ReturnSkipIfLowering
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (condition value : Surface.Expr)
    (statement : Clight.Statement) where
  conditionResult : ToClight.LoweredExpr
  conditionState : ToClight.State
  returnStatement : Clight.Statement
  returnState : ToClight.State
  elseStatement : Clight.Statement
  conditionLowering :
    (ToClight.lowerExpr context condition).run initialState =
      .ok (conditionResult, conditionState)
  returnLowering :
    (ToClight.lowerStatement context
      (.return (some value))).run conditionState =
      .ok (returnStatement, returnState)
  elseLowering :
    (ToClight.lowerStatement context .skip).run returnState =
      .ok (elseStatement, finalState)
  statement_eq :
    statement =
      .sequence
        (Clight.Statement.makeSeq conditionResult.setup)
        (.ifThenElse conditionResult.value
          returnStatement elseStatement)

/-- Decompose one successful direct return/skip conditional lowering. -/
def ReturnSkipIfLowering.ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition value : Surface.Expr}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context
        (.ifThenElse .compact condition
          (.return (some value)) .skip)).run initialState =
        .ok (statement, finalState)) :
    ReturnSkipIfLowering context initialState finalState
      condition value statement := by
  rw [ToClight.lowerStatement, StateT.run_bind] at lowering
  cases conditionLowering :
      (ToClight.lowerExpr context condition).run initialState with
  | error error =>
      rw [conditionLowering] at lowering
      cases lowering
  | ok conditionResult =>
      obtain ⟨conditionResult, conditionState⟩ := conditionResult
      rw [conditionLowering] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      unfold StateT.bind at lowering
      simp only [StateT.run, Bind.bind, Pure.pure,
        Except.bind] at lowering
      unfold StateT.pure at lowering
      simp only [Pure.pure, Except.pure] at lowering
      cases returnLowering :
          ToClight.lowerStatement context
            (.return (some value)) conditionState with
      | error error =>
          simp only [returnLowering] at lowering
          cases lowering
      | ok returnResult =>
          obtain ⟨returnStatement, returnState⟩ := returnResult
          simp only [returnLowering] at lowering
          cases elseLowering :
              ToClight.lowerStatement context .skip returnState with
          | error error =>
              simp only [elseLowering] at lowering
              cases lowering
          | ok elseResult =>
              obtain ⟨elseStatement, elseState⟩ := elseResult
              simp only [elseLowering] at lowering
              cases lowering
              exact {
                conditionResult
                conditionState
                returnStatement
                returnState
                elseStatement
                conditionLowering
                returnLowering
                elseLowering
                statement_eq := rfl
              }

/-- The else branch of a checked return/skip conditional lowering is the Clight `skip`. -/
theorem ReturnSkipIfLowering.elseStatement_eq_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition value : Surface.Expr}
    {statement : Clight.Statement}
    (lowering :
      ReturnSkipIfLowering context initialState finalState
        condition value statement) :
    lowering.elseStatement = .skip := by
  have elseLowering := lowering.elseLowering
  rw [ToClight.lowerStatement] at elseLowering
  simp only [StateT.run_pure] at elseLowering
  exact congrArg Prod.fst (Except.ok.inj elseLowering) |>.symm

/--
The final lowering state of a checked return/skip conditional lowering is its state after the return
statement, `lowering.returnState`.
-/
theorem ReturnSkipIfLowering.finalState_eq_returnState
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition value : Surface.Expr}
    {statement : Clight.Statement}
    (lowering :
      ReturnSkipIfLowering context initialState finalState
        condition value statement) :
    finalState = lowering.returnState := by
  have elseLowering := lowering.elseLowering
  rw [ToClight.lowerStatement] at elseLowering
  simp only [StateT.run_pure] at elseLowering
  exact congrArg Prod.snd (Except.ok.inj elseLowering) |>.symm

/--
Checked-Clight shape of the generated imported-initializer error guard
on its continuing branch.
-/
structure ImportedGuardLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState) where
  functionIdentifier : Clight.Ident
  conditionTemporary : Clight.Ident
  functionIdentifier_eq :
    context.identifier "lean_io_result_is_error" =
      some functionIdentifier
  freshLowering :
    (ToClight.freshTemporary context ScalarClight.boolType).run
        lowering.afterAssignment =
      .ok (conditionTemporary, lowering.afterGuard)
  statement_eq :
    lowering.guardStatement =
      .sequence
        (.sequence .skip
          (.call (some conditionTemporary)
            (resultIsOkFunction context functionIdentifier)
            [GeneratedMain.resultExpression context
              data.body.resultIdentifier]))
        (.ifThenElse
          (.tempVariable conditionTemporary ScalarClight.boolType)
          (.sequence .skip
            (.return
              (some
                (GeneratedMain.resultExpression context
                  data.body.resultIdentifier))))
          .skip)

/--
The guard lowering determines the exact helper call, fresh
condition temporary, local return, and continuing branch.
-/
theorem ImportedGuardLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState)
    (bindings : InitializerLocalBindings data initialState) :
    Nonempty (ImportedGuardLoweringData data lowering) := by
  let afterAssignmentBindings :=
    lowering.bindingsAfterAssignment bindings
  let resultBinding : ToClight.LocalBinding := {
    sourceName := "res"
    identifier := data.body.resultIdentifier
    type := GeneratedMain.objectPointerType context
    kind := .variable
  }
  have lowerArguments :
      (ToClight.lowerExprList context
        [InitializationClight.resultValue]).run
          lowering.afterAssignment =
        .ok
          (([],
            [GeneratedMain.resultExpression context
              data.body.resultIdentifier]),
            lowering.afterAssignment) := by
    simpa [InitializationClight.resultValue,
      InitializationClight.localExpr, resultBinding,
      GeneratedMain.resultExpression, ToClight.localExpr,
      ToClight.decayArray, Clight.Expr.typeOf,
      GeneratedMain.objectPointerType,
      ToClight.pointerType] using
      (ToClight.lower_single_local_expression_list context
        lowering.afterAssignment resultBinding "res"
        InitializationClight.objectPointer
        (by
          simpa [resultBinding] using
            afterAssignmentBindings.result))
  have resultTypeLowering :
      ToClight.ofType context .bool =
        .ok ScalarClight.boolType := by
    simp [ToClight.ofType, ScalarClight.boolType,
      Pure.pure, Except.pure]
  let split :=
    ReturnSkipIfLowering.ofLowering (by
      simpa [InitializationClight.Statement.toSurface] using
        lowering.guardLowering)
  obtain ⟨callData⟩ :=
    SuccessfulCallLoweringData.nonempty
      (result := Surface.CType.bool)
      (by intro equality; cases equality)
      (by
        simpa [InitializationClight.ioResultIsError,
          Direct.runtimeCall] using
          split.conditionLowering)
  obtain ⟨functionIdentifier, functionIdentifier_eq,
      loweredFunction_eq, functionState_eq⟩ :=
    ioResultIsErrorFunctionLowering_ofLowering
      callData.functionLowering
  have argumentLowering := callData.argumentLowering
  rw [functionState_eq, lowerArguments] at argumentLowering
  have argumentOutput_eq := Except.ok.inj argumentLowering
  have argumentSetup_eq :
      callData.argumentSetup = [] :=
    (congrArg (fun output => output.1.1)
      argumentOutput_eq).symm
  have argumentValues_eq :
      callData.argumentValues =
        [GeneratedMain.resultExpression context
          data.body.resultIdentifier] :=
    (congrArg (fun output => output.1.2)
      argumentOutput_eq).symm
  have argumentState_eq :
      callData.argumentState = lowering.afterAssignment :=
    (congrArg (fun output => output.2)
      argumentOutput_eq).symm
  have resultType_eq :
      callData.resultType = ScalarClight.boolType := by
    have actual := callData.resultTypeLowering
    rw [resultTypeLowering] at actual
    exact (Except.ok.inj actual).symm
  have freshLowering :
      (ToClight.freshTemporary context
        ScalarClight.boolType).run lowering.afterAssignment =
      .ok (callData.resultTemporary, split.conditionState) := by
    simpa [argumentState_eq, resultType_eq] using
      callData.freshLowering
  have conditionResult_eq :
      split.conditionResult = {
        setup := [
          .call (some callData.resultTemporary)
            (resultIsOkFunction context
              functionIdentifier)
            [GeneratedMain.resultExpression context
              data.body.resultIdentifier]
        ]
        value :=
          .tempVariable callData.resultTemporary
            ScalarClight.boolType
      } := by
    calc
      split.conditionResult = {
          setup :=
            callData.loweredFunction.setup ++
              callData.argumentSetup ++
              [.call (some callData.resultTemporary)
                callData.loweredFunction.value
                callData.argumentValues]
          value :=
            .tempVariable callData.resultTemporary
              callData.resultType
        } := callData.lowered_eq
      _ = {
          setup := [
            .call (some callData.resultTemporary)
              (resultIsOkFunction context
                functionIdentifier)
              [GeneratedMain.resultExpression context
                data.body.resultIdentifier]
          ]
          value :=
            .tempVariable callData.resultTemporary
              ScalarClight.boolType
        } := by
          simp [loweredFunction_eq, argumentSetup_eq,
            argumentValues_eq, resultType_eq]
  have conditionSetup_eq :
      split.conditionResult.setup = [
        .call (some callData.resultTemporary)
          (resultIsOkFunction context functionIdentifier)
          [GeneratedMain.resultExpression context
            data.body.resultIdentifier]
      ] :=
    congrArg ToClight.LoweredExpr.setup conditionResult_eq
  have conditionValue_eq :
      split.conditionResult.value =
        .tempVariable callData.resultTemporary
          ScalarClight.boolType :=
    congrArg ToClight.LoweredExpr.value conditionResult_eq
  have conditionLocals_eq :
      split.conditionState.locals =
        lowering.afterAssignment.locals :=
    ToClight.freshTemporary_preserves_locals context
      ScalarClight.boolType lowering.afterAssignment
      split.conditionState callData.resultTemporary
      freshLowering
  have resultAtCondition :
      ToClight.findLocal? "res" split.conditionState.locals =
        some resultBinding := by
    rw [conditionLocals_eq]
    simpa [resultBinding] using
      afterAssignmentBindings.result
  have returnEq :=
    SemanticBridge.lower_local_return context
      split.conditionState resultBinding "res"
      InitializationClight.objectPointer resultAtCondition
  have returnOutput_eq : (split.returnStatement, split.returnState) =
      (.sequence .skip
        (.return
          (some
            (GeneratedMain.resultExpression context
              data.body.resultIdentifier))),
        split.conditionState) := by
    have actual :
        (ToClight.lowerStatement context
          (.return (some
            (.local "res"
              InitializationClight.objectPointer)))).run
            split.conditionState =
          .ok (split.returnStatement, split.returnState) := by
      simpa [InitializationClight.resultValue,
        InitializationClight.localExpr] using
        split.returnLowering
    rw [returnEq] at actual
    simpa [resultBinding, GeneratedMain.resultExpression,
      GeneratedMain.objectPointerType, ToClight.pointerType,
      ToClight.localExpr, ToClight.decayArray,
      Clight.Expr.typeOf] using
      (Except.ok.inj actual).symm
  have returnStatement_eq :
      split.returnStatement =
        .sequence .skip
          (.return
            (some
              (GeneratedMain.resultExpression context
                data.body.resultIdentifier))) :=
    congrArg Prod.fst returnOutput_eq
  have returnState_eq :
      split.returnState = split.conditionState :=
    congrArg Prod.snd returnOutput_eq
  have afterGuard_eq :
      lowering.afterGuard = split.conditionState := by
    calc
      lowering.afterGuard = split.returnState :=
        split.finalState_eq_returnState
      _ = split.conditionState := returnState_eq
  have elseStatement_eq :
      split.elseStatement = .skip :=
    split.elseStatement_eq_skip
  exact ⟨{
    functionIdentifier
    conditionTemporary := callData.resultTemporary
    functionIdentifier_eq
    freshLowering := by
      simpa [afterGuard_eq] using freshLowering
    statement_eq := by
      calc
        lowering.guardStatement =
            .sequence
              (Clight.Statement.makeSeq
                split.conditionResult.setup)
              (.ifThenElse split.conditionResult.value
                split.returnStatement split.elseStatement) :=
          split.statement_eq
        _ = .sequence
              (.sequence .skip
                (.call (some callData.resultTemporary)
                  (resultIsOkFunction context
                    functionIdentifier)
                  [GeneratedMain.resultExpression context
                    data.body.resultIdentifier]))
              (.ifThenElse
                (.tempVariable callData.resultTemporary
                  ScalarClight.boolType)
                (.sequence .skip
                  (.return
                    (some
                      (GeneratedMain.resultExpression context
                        data.body.resultIdentifier))))
                .skip) := by
          rw [conditionSetup_eq, conditionValue_eq,
            returnStatement_eq, elseStatement_eq]
          simp [Clight.Statement.makeSeq,
            Clight.Statement.makeSeqFrom]
  }⟩

/-- Checked type translation for `lean_dec_ref`. -/
theorem ofType_decrementFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .void [InitializationClight.objectPointer]) =
      .ok (voidObjectArgumentFunctionType context) := by
  simp [InitializationClight.objectPointer,
    Surface.CType.leanObjectPointer,
    ToClight.ofType, ToClight.ofTypes,
    ToClight.pointerType,
    voidObjectArgumentFunctionType,
    GeneratedMain.objectPointerType,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/--
Checked-Clight shape of the generated decrement at the end of one
imported-initializer group.
-/
structure ImportedDecrementLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState) where
  functionIdentifier : Clight.Ident
  functionIdentifier_eq :
    context.identifier "lean_dec_ref" = some functionIdentifier
  finalState_eq :
    finalState = lowering.afterGuard
  statement_eq :
    lowering.decrementStatement =
      .sequence .skip
        (.call none
          (voidObjectArgumentFunction context functionIdentifier)
          [GeneratedMain.resultExpression context
            data.body.resultIdentifier])

/--
The decrement lowering determines the exact helper, result
argument, statement, and unchanged final lowering state.
-/
theorem ImportedDecrementLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialState finalState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialState finalState)
    (bindings : InitializerLocalBindings data initialState) :
    Nonempty (ImportedDecrementLoweringData data lowering) := by
  let afterGuardBindings :=
    lowering.bindingsAfterGuard bindings
  let resultBinding : ToClight.LocalBinding := {
    sourceName := "res"
    identifier := data.body.resultIdentifier
    type := GeneratedMain.objectPointerType context
    kind := .variable
  }
  have lowerArguments :
      (ToClight.lowerExprList context
        [InitializationClight.resultValue]).run
          lowering.afterGuard =
        .ok
          (([],
            [GeneratedMain.resultExpression context
              data.body.resultIdentifier]),
            lowering.afterGuard) := by
    simpa [InitializationClight.resultValue,
      InitializationClight.localExpr, resultBinding,
      GeneratedMain.resultExpression, ToClight.localExpr,
      ToClight.decayArray, Clight.Expr.typeOf,
      GeneratedMain.objectPointerType,
      ToClight.pointerType] using
      (ToClight.lower_single_local_expression_list context
        lowering.afterGuard resultBinding "res"
        InitializationClight.objectPointer
        (by
          simpa [resultBinding] using
            afterGuardBindings.result))
  cases identifier_eq :
      context.identifier "lean_dec_ref" with
  | none =>
      have actual := lowering.decrementLowering
      simp [InitializationClight.decrementResult,
        InitializationClight.Statement.toSurface,
        Direct.runtimeCall,
        Direct.runtimeFunction,
        InitializationClight.resultValue,
        InitializationClight.localExpr,
        InitializationClight.objectPointer,
        Surface.CType.leanObjectPointer,
        ToClight.lowerStatement, ToClight.lowerEffect,
        ToClight.lowerExpr, ToClight.resolveIdentifier,
        identifier_eq, StateT.bind, StateT.lift,
        StateT.run,
        Bind.bind, Except.bind,
        MonadExcept.throw, MonadExceptOf.throw,
        throwThe] at actual
  | some functionIdentifier =>
      have lowerFunction :
          (ToClight.lowerExpr context
            (Direct.runtimeFunction "lean_dec_ref" .void
              [InitializationClight.resultValue])).run
                lowering.afterGuard =
            .ok
              ({
                setup := []
                value :=
                  voidObjectArgumentFunction context functionIdentifier
              }, lowering.afterGuard) := by
        have loweringEq :
            (ToClight.lowerExpr context
              (.global "lean_dec_ref"
                (.function .void
                  [InitializationClight.objectPointer]))).run
                  lowering.afterGuard =
              .ok
                ({
                  setup := []
                  value :=
                    voidObjectArgumentFunction context functionIdentifier
                }, lowering.afterGuard) := by
          simpa [voidObjectArgumentFunction, voidObjectArgumentFunctionType,
            ToClight.decayArray, Clight.Expr.typeOf] using
            (ToClight.lower_global_expression context
              lowering.afterGuard "lean_dec_ref"
              (.function .void
                [InitializationClight.objectPointer])
              functionIdentifier (voidObjectArgumentFunctionType context)
              identifier_eq
              (ofType_decrementFunction context))
        simpa [Direct.runtimeFunction,
          InitializationClight.resultValue,
          InitializationClight.localExpr,
          InitializationClight.objectPointer,
          Surface.CType.leanObjectPointer,
          Surface.Expr.typeOf,
          Surface.CType.decayArgument] using loweringEq
      have loweringEq :=
        SemanticBridge.lower_void_call context
          lowering.afterGuard lowering.afterGuard
          lowering.afterGuard
          (Direct.runtimeFunction "lean_dec_ref" .void
            [InitializationClight.resultValue])
          [InitializationClight.resultValue]
          (voidObjectArgumentFunction context functionIdentifier)
          [GeneratedMain.resultExpression context
            data.body.resultIdentifier]
          lowerFunction lowerArguments
      have actual := lowering.decrementLowering
      rw [InitializationClight.decrementResult,
        InitializationClight.Statement.toSurface,
        Direct.runtimeCall, loweringEq] at actual
      have output_eq := Except.ok.inj actual
      exact ⟨{
        functionIdentifier
        functionIdentifier_eq := identifier_eq
        finalState_eq :=
          (congrArg Prod.snd output_eq).symm
        statement_eq :=
          (congrArg Prod.fst output_eq).symm
      }⟩

/-- The exact checked function type of generated `lean_box` calls. -/
def boxFunctionType (context : ToClight.Context) : Clight.CType :=
  .function
    [InitializationHeaderClight.sizeType context]
    (GeneratedMain.objectPointerType context)
    Clight.defaultCallingConvention

/-- The exact checked function expression of a generated `lean_box` call. -/
def boxFunction
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (boxFunctionType context)

/--
The checked function type of generated `lean_io_result_mk_ok` calls.
-/
def mkOkFunctionType (context : ToClight.Context) : Clight.CType :=
  GeneratedMainSimulation.objectUnaryFunctionType context
    (GeneratedMain.objectPointerType context)

/--
The exact checked function expression of a generated
`lean_io_result_mk_ok` call.
-/
def mkOkFunction
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (mkOkFunctionType context)

/--
Successful singleton lowering of the generated signed integer argument `0`
fixes its exact checked value and preserves the lowering state.
-/
theorem lowerIntegerZeroArgument_ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {statements : List Clight.Statement}
    {expressions : List Clight.Expr}
    (lowering :
      (ToClight.lowerExprList context
        [InitializationClight.integer 0]).run initialState =
      .ok ((statements, expressions), finalState)) :
    statements = [] ∧
      expressions =
        [GeneratedMainSimulation.integerZeroExpression] ∧
      finalState = initialState := by
  obtain ⟨lowered, expressionLowering, statements_eq,
      expressions_eq⟩ :=
    singletonExpressionListLowering lowering
  obtain ⟨lowered_eq, finalState_eq⟩ :=
    GeneratedMainSimulation.lowerIntegerZeroExpression_ofLowering
      (by simpa [InitializationClight.integer,
        InitializationClight.signedInt] using expressionLowering)
  subst lowered
  exact ⟨statements_eq, expressions_eq, finalState_eq⟩

/-- Checked type translation for the generated `lean_box` function. -/
theorem ofType_boxFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function InitializationClight.objectPointer
          [.size]) =
      .ok (boxFunctionType context) := by
  rcases context.targetValid.2 with pointerBits | pointerBits
  · simp [InitializationClight.objectPointer,
      Surface.CType.leanObjectPointer,
      ToClight.ofType, ToClight.ofTypes,
      ToClight.sizeType, boxFunctionType,
      InitializationHeaderClight.sizeType, InitializationHeaderClight.uint32Type,
      ToClight.intType, ToClight.ofSignedness, pointerBits,
      GeneratedMain.objectPointerType,
      ToClight.pointerType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · simp [InitializationClight.objectPointer,
      Surface.CType.leanObjectPointer,
      ToClight.ofType, ToClight.ofTypes,
      ToClight.sizeType, boxFunctionType,
      InitializationHeaderClight.sizeType, pointerBits,
      GeneratedMain.objectPointerType,
      ToClight.pointerType, Bind.bind, Except.bind,
      Pure.pure, Except.pure]

/--
Checked type translation for the generated
`lean_io_result_mk_ok` function.
-/
theorem ofType_mkOkFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function InitializationClight.objectPointer
          [InitializationClight.objectPointer]) =
      .ok (mkOkFunctionType context) := by
  simp [InitializationClight.objectPointer,
    Surface.CType.leanObjectPointer,
    ToClight.ofType, ToClight.ofTypes,
    mkOkFunctionType,
    GeneratedMainSimulation.objectUnaryFunctionType,
    GeneratedMain.objectPointerType,
    ToClight.pointerType, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/--
Any successful lowering of the exact global `lean_box` function expression
recovers its resolved identifier, checked function type, and unchanged state.
-/
theorem boxFunctionLowering_ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        (.global "lean_box"
          (.function InitializationClight.objectPointer
            [.size]))).run initialState =
        .ok (lowered, finalState)) :
    ∃ identifier,
      context.identifier "lean_box" = some identifier ∧
      lowered = {
        setup := []
        value := boxFunction context identifier
      } ∧
      finalState = initialState := by
  lowering_cases lowering [ToClight.lowerExpr,
      ToClight.resolveIdentifier]
    with identifier functionType
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans (ofType_boxFunction context))
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨identifier, hidentifier, rfl, rfl⟩

/--
Any successful lowering of the exact global `lean_io_result_mk_ok` function
expression recovers its resolved identifier, checked type, and unchanged
state.
-/
theorem mkOkFunctionLowering_ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        (Direct.runtimeFunction "lean_io_result_mk_ok"
          InitializationClight.objectPointer
          [InitializationClight.zeroObject])).run initialState =
        .ok (lowered, finalState)) :
    ∃ identifier,
      context.identifier "lean_io_result_mk_ok" =
        some identifier ∧
      lowered = {
        setup := []
        value := mkOkFunction context identifier
      } ∧
      finalState = initialState := by
  lowering_cases lowering [Direct.runtimeFunction, ToClight.lowerExpr,
      ToClight.resolveIdentifier]
    with identifier functionType
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans (ofType_mkOkFunction context))
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨identifier, hidentifier, rfl, rfl⟩

/--
Checked lowering of the successful result constructed at the end of
every generated module initializer. The inner `lean_box(0)` call allocates
the first temporary, and the outer `lean_io_result_mk_ok` call consumes that
temporary and allocates the returned one.
-/
structure OkZeroExpressionLoweringData
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (lowered : ToClight.LoweredExpr) where
  boxFunctionIdentifier : Clight.Ident
  mkOkFunctionIdentifier : Clight.Ident
  boxTemporary : Clight.Ident
  mkOkTemporary : Clight.Ident
  afterBox : ToClight.State
  boxFunctionIdentifier_eq :
    context.identifier "lean_box" =
      some boxFunctionIdentifier
  mkOkFunctionIdentifier_eq :
    context.identifier "lean_io_result_mk_ok" =
      some mkOkFunctionIdentifier
  boxFresh :
    (ToClight.freshTemporary context
      (GeneratedMain.objectPointerType context)).run
        initialState =
      .ok (boxTemporary, afterBox)
  mkOkFresh :
    (ToClight.freshTemporary context
      (GeneratedMain.objectPointerType context)).run
        afterBox =
      .ok (mkOkTemporary, finalState)
  lowered_eq :
    lowered = {
      setup := [
        .call (some boxTemporary)
          (boxFunction context boxFunctionIdentifier)
          [GeneratedMainSimulation.integerZeroExpression],
        .call (some mkOkTemporary)
          (mkOkFunction context mkOkFunctionIdentifier)
          [.tempVariable boxTemporary
            (GeneratedMain.objectPointerType context)]
      ]
      value :=
        .tempVariable mkOkTemporary
          (GeneratedMain.objectPointerType context)
    }

/--
Invert any successful lowering of the exact generated successful
initializer result.
-/
theorem OkZeroExpressionLoweringData.nonempty
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        InitializationClight.okZero).run initialState =
      .ok (lowered, finalState)) :
    Nonempty
      (OkZeroExpressionLoweringData context
        initialState finalState lowered) := by
  have outerLowering :
      (ToClight.lowerExpr context
        (.call
          (Direct.runtimeFunction
            "lean_io_result_mk_ok"
            InitializationClight.objectPointer
            [InitializationClight.zeroObject])
          [InitializationClight.zeroObject]
          InitializationClight.objectPointer)).run initialState =
        .ok (lowered, finalState) := by
    simpa [InitializationClight.okZero,
      Direct.runtimeCall] using lowering
  obtain ⟨outer⟩ :=
    SuccessfulCallLoweringData.nonempty
      (result := InitializationClight.objectPointer)
      (by simp [InitializationClight.objectPointer,
        Surface.CType.leanObjectPointer])
      outerLowering
  obtain ⟨mkOkFunctionIdentifier,
      mkOkFunctionIdentifier_eq,
      outerFunction_eq,
      outerFunctionState_eq⟩ :=
    mkOkFunctionLowering_ofLowering outer.functionLowering
  obtain ⟨boxLowered, boxLowering,
      outerArgumentSetup_eq, outerArgumentValues_eq⟩ :=
    singletonExpressionListLowering outer.argumentLowering
  have innerLowering :
      (ToClight.lowerExpr context
        (.call
          (.global "lean_box"
            (.function InitializationClight.objectPointer
              [.size]))
          [InitializationClight.integer 0]
          InitializationClight.objectPointer)).run
            outer.functionState =
        .ok (boxLowered, outer.argumentState) := by
    simpa [InitializationClight.zeroObject,
      Direct.runtimeCall] using boxLowering
  obtain ⟨inner⟩ :=
    SuccessfulCallLoweringData.nonempty
      (result := InitializationClight.objectPointer)
      (by simp [InitializationClight.objectPointer,
        Surface.CType.leanObjectPointer])
      innerLowering
  obtain ⟨boxFunctionIdentifier,
      boxFunctionIdentifier_eq,
      innerFunction_eq,
      innerFunctionState_eq⟩ :=
    boxFunctionLowering_ofLowering inner.functionLowering
  obtain ⟨innerArgumentSetup_eq,
      innerArgumentValues_eq,
      innerArgumentState_eq⟩ :=
    lowerIntegerZeroArgument_ofLowering inner.argumentLowering
  have objectPointerTypeLowering :
      ToClight.ofType context InitializationClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [InitializationClight.objectPointer,
      Surface.CType.leanObjectPointer,
      ToClight.ofType, GeneratedMain.objectPointerType,
      ToClight.pointerType, Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  have innerResultType_eq :
      inner.resultType =
        GeneratedMain.objectPointerType context := by
    have typeLowering := inner.resultTypeLowering
    rw [objectPointerTypeLowering] at typeLowering
    exact (Except.ok.inj typeLowering).symm
  have outerResultType_eq :
      outer.resultType =
        GeneratedMain.objectPointerType context := by
    have typeLowering := outer.resultTypeLowering
    rw [objectPointerTypeLowering] at typeLowering
    exact (Except.ok.inj typeLowering).symm
  have outerFunctionState_eq' :
      outer.functionState = initialState :=
    outerFunctionState_eq
  have innerFunctionState_eq' :
      inner.functionState = initialState := by
    calc
      inner.functionState = outer.functionState :=
        innerFunctionState_eq
      _ = initialState := outerFunctionState_eq'
  have innerArgumentState_eq' :
      inner.argumentState = initialState := by
    calc
      inner.argumentState = inner.functionState :=
        innerArgumentState_eq
      _ = initialState := innerFunctionState_eq'
  have boxLowered_eq :
      boxLowered = {
        setup := [
          .call (some inner.resultTemporary)
            (boxFunction context boxFunctionIdentifier)
            [GeneratedMainSimulation.integerZeroExpression]
        ]
        value :=
          .tempVariable inner.resultTemporary
            (GeneratedMain.objectPointerType context)
      } := by
    simpa [innerFunction_eq, innerArgumentSetup_eq,
      innerArgumentValues_eq, innerResultType_eq] using
      inner.lowered_eq
  have boxFresh :
      (ToClight.freshTemporary context
        (GeneratedMain.objectPointerType context)).run
          initialState =
        .ok (inner.resultTemporary, outer.argumentState) := by
    simpa [innerResultType_eq, innerArgumentState_eq'] using
      inner.freshLowering
  have outerArgumentSetup_eq' :
      outer.argumentSetup = [
        .call (some inner.resultTemporary)
          (boxFunction context boxFunctionIdentifier)
          [GeneratedMainSimulation.integerZeroExpression]
      ] := by
    calc
      outer.argumentSetup = boxLowered.setup :=
        outerArgumentSetup_eq
      _ = [
          .call (some inner.resultTemporary)
            (boxFunction context boxFunctionIdentifier)
            [GeneratedMainSimulation.integerZeroExpression]
        ] :=
        congrArg (fun result : ToClight.LoweredExpr =>
          result.setup) boxLowered_eq
  have outerArgumentValues_eq' :
      outer.argumentValues = [
        .tempVariable inner.resultTemporary
          (GeneratedMain.objectPointerType context)
      ] := by
    calc
      outer.argumentValues = [boxLowered.value] :=
        outerArgumentValues_eq
      _ = [
          .tempVariable inner.resultTemporary
            (GeneratedMain.objectPointerType context)
        ] :=
        congrArg (fun result : ToClight.LoweredExpr =>
          [result.value]) boxLowered_eq
  have lowered_eq :
      lowered = {
        setup := [
          .call (some inner.resultTemporary)
            (boxFunction context boxFunctionIdentifier)
            [GeneratedMainSimulation.integerZeroExpression],
          .call (some outer.resultTemporary)
            (mkOkFunction context mkOkFunctionIdentifier)
            [.tempVariable inner.resultTemporary
              (GeneratedMain.objectPointerType context)]
        ]
        value :=
          .tempVariable outer.resultTemporary
            (GeneratedMain.objectPointerType context)
      } := by
    simpa [outerFunction_eq, outerArgumentSetup_eq',
      outerArgumentValues_eq', outerResultType_eq] using
      outer.lowered_eq
  exact ⟨{
    boxFunctionIdentifier
    mkOkFunctionIdentifier
    boxTemporary := inner.resultTemporary
    mkOkTemporary := outer.resultTemporary
    afterBox := outer.argumentState
    boxFunctionIdentifier_eq
    mkOkFunctionIdentifier_eq
    boxFresh
    mkOkFresh := by
      simpa [outerResultType_eq] using outer.freshLowering
    lowered_eq
  }⟩

/--
The initializer's terminal source return lowered to the exact two-call
Clight setup followed by a return of the outer temporary.
-/
structure OkZeroFinalReturnLoweringData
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) where
  terminal : FinalReturnLoweringData data shape
  expression :
    OkZeroExpressionLoweringData context
      (data.phaseBodyRemainder shape).afterLocals
      terminal.afterExpression terminal.expression
  statement_eq :
    (data.phaseBodyRemainder shape).returnStatement =
      .sequence
        (Clight.Statement.makeSeq [
          .call (some expression.boxTemporary)
            (boxFunction context
              expression.boxFunctionIdentifier)
            [GeneratedMainSimulation.integerZeroExpression],
          .call (some expression.mkOkTemporary)
            (mkOkFunction context
              expression.mkOkFunctionIdentifier)
            [.tempVariable expression.boxTemporary
              (GeneratedMain.objectPointerType context)]
        ])
        (.return
          (some
            (.tempVariable expression.mkOkTemporary
              (GeneratedMain.objectPointerType context))))

/--
Recover the exact terminal Clight statement from the selected
initializer lowering.
-/
theorem OkZeroFinalReturnLoweringData.nonempty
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    Nonempty (OkZeroFinalReturnLoweringData data shape) := by
  let terminal := data.finalReturn shape
  obtain ⟨expression⟩ :=
    OkZeroExpressionLoweringData.nonempty
      terminal.expressionLowering
  have setup_eq :
      terminal.expression.setup = [
        .call (some expression.boxTemporary)
          (boxFunction context expression.boxFunctionIdentifier)
          [GeneratedMainSimulation.integerZeroExpression],
        .call (some expression.mkOkTemporary)
          (mkOkFunction context expression.mkOkFunctionIdentifier)
          [.tempVariable expression.boxTemporary
            (GeneratedMain.objectPointerType context)]
      ] :=
    congrArg (fun result : ToClight.LoweredExpr =>
      result.setup) expression.lowered_eq
  have value_eq :
      terminal.expression.value =
        .tempVariable expression.mkOkTemporary
          (GeneratedMain.objectPointerType context) :=
    congrArg (fun result : ToClight.LoweredExpr =>
      result.value) expression.lowered_eq
  exact ⟨{
    terminal
    expression
    statement_eq := by
      calc
        (data.phaseBodyRemainder shape).returnStatement =
            .sequence
              (Clight.Statement.makeSeq terminal.expression.setup)
              (.return (some terminal.expression.value)) :=
          terminal.statement_eq
        _ = .sequence
              (Clight.Statement.makeSeq [
                .call (some expression.boxTemporary)
                  (boxFunction context
                    expression.boxFunctionIdentifier)
                  [GeneratedMainSimulation.integerZeroExpression],
                .call (some expression.mkOkTemporary)
                  (mkOkFunction context
                    expression.mkOkFunctionIdentifier)
                  [.tempVariable expression.boxTemporary
                    (GeneratedMain.objectPointerType context)]
              ])
              (.return
                (some
                  (.tempVariable expression.mkOkTemporary
                    (GeneratedMain.objectPointerType context)))) := by
          rw [setup_eq, value_eq]
  }⟩

/--
A chosen `OkZeroFinalReturnLoweringData data shape`: the terminal source return of the initializer,
at the lowering data `data` and the phase-body shape `shape`, lowered to the exact two-call Clight
setup followed by a return of the outer temporary (it exists by
`OkZeroFinalReturnLoweringData.nonempty`).
-/
noncomputable def LoweringData.okZeroFinalReturn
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence) :
    OkZeroFinalReturnLoweringData data shape :=
  Classical.choice
    (OkZeroFinalReturnLoweringData.nonempty data shape)

end LeanCodegen.EmitC.InitializationSimulation
