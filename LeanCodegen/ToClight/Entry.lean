/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Emitted
import LeanCodegen.ToClight.Labels

/-!
# Lowering of function entry and boxed arguments

Lowering of the entry code of generated functions. Under the boxed calling
convention a function receives one `_args` array, and each parameter is declared as an
initialized `lean_object*` local read from `_args[index]`; the first lemmas show that
such a declaration lowers without setup to one Clight stack store of a fixed shape.
`BoxedArgumentEntryLowering`, `BoxedArgumentListLowering`,
`BoxedArgumentEntryStoreLowering`, `BoxedArgumentListStoreLowering` and
`BoxedArgumentDestinationMembers` certify the whole prefix at any arity: it declares no
labels, uses one shared `_args` binding, keeps earlier variables and puts every
destination in the final automatic-variable list. `boxedArgumentListLowering_of_success`
and `boxedArgumentDeclarations_lowering` build these certificates from successful
emission and lowering.

`emitFunctionDefinition_result`, `emitFunctionDefinition_body`,
`emitFunctionDefinition_parameters` and their boxed variants read off an emitted
function, including the `_start` label, from `emitFunctionDefinition_components`
(`EmitC.FunctionDefinition`). The module ends with the void-call lowerings
`lower_void_call_with_argument_setup`, `lower_void_call` and `lower_single_void_call`.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
One boxed-entry argument is exactly an initialized
`lean_object*` declaration whose `_args[index]` initializer lowers without
extracted setup statements.
-/
theorem emitBoxedArgumentEntry_noSetup
    (clightContext : ToClight.Context)
    {directContext : Direct.Context}
    {entry : Param .impure × Nat}
    {statement : Surface.Statement}
    (hemitted :
      ConstructorCorrespondence.emitBoxedArgumentEntry
          directContext entry =
        .ok statement) :
    ∃ parameter index literalType,
      entry = (parameter, index) ∧
      Direct.natLiteral directContext index =
        .ok (.integer index .none literalType) ∧
      statement =
        .declare .automatic .leanObjectPointer
          (Direct.binderName parameter.binderName)
          (some (.expression
            (.subscript
              (.local "_args" (.pointer .leanObjectPointer))
              (.integer index .none literalType)
              .leanObjectPointer))) ∧
      ToClight.ExpressionLowersWithoutSetup clightContext
        (.subscript
          (.local "_args" (.pointer .leanObjectPointer))
          (.integer index .none literalType)
          .leanObjectPointer) := by
  rcases entry with ⟨parameter, index⟩
  cases hliteral :
      Direct.natLiteral directContext index with
  | error error =>
      simp only [ConstructorCorrespondence.emitBoxedArgumentEntry,
        hliteral, Bind.bind, Except.bind] at hemitted
      cases hemitted
  | ok literal =>
      simp only [ConstructorCorrespondence.emitBoxedArgumentEntry,
        hliteral, Bind.bind, Pure.pure, Except.bind, Except.pure]
        at hemitted
      injection hemitted with statement_eq
      subst statement
      obtain ⟨literalType, literal_eq⟩ :=
        Direct.natLiteral_shape directContext index literal hliteral
      subst literal
      refine
        ⟨parameter, index, literalType, rfl, hliteral, rfl, ?_⟩
      exact
        ToClight.ExpressionLowersWithoutSetup.subscript
          (ToClight.ExpressionLowersWithoutSetup.local
            clightContext "_args"
            (.pointer .leanObjectPointer))
          (ToClight.ExpressionLowersWithoutSetup.integer
            clightContext index .none literalType)

/--
Successful checked lowering of an actual boxed-entry argument is
therefore exactly one Clight stack assignment.
-/
theorem lower_emitBoxedArgumentEntry_scalarStore
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    (hemitted :
      ConstructorCorrespondence.emitBoxedArgumentEntry
          directContext entry =
        .ok surfaceStatement)
    (hlowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialState =
        .ok (clightStatement, finalState)) :
    ∃ parameter index literalType clightLeft clightRight,
      entry = (parameter, index) ∧
      surfaceStatement =
        .declare .automatic .leanObjectPointer
          (Direct.binderName parameter.binderName)
          (some (.expression
            (.subscript
              (.local "_args" (.pointer .leanObjectPointer))
              (.integer index .none literalType)
              .leanObjectPointer))) ∧
      clightStatement =
        .sequence .skip (.assign clightLeft clightRight) := by
  obtain
    ⟨parameter, index, literalType, entry_eq, _hliteral,
      statement_eq, hnoSetup⟩ :=
    emitBoxedArgumentEntry_noSetup clightContext hemitted
  subst surfaceStatement
  obtain ⟨clightLeft, clightRight, statement_lowering⟩ :=
    ToClight.lower_declaration_expression_no_setup_output
      hnoSetup hlowering
  exact
    ⟨parameter, index, literalType, clightLeft, clightRight,
      entry_eq, rfl, statement_lowering⟩

/--
Successful checked lowering of one boxed-entry declaration exposes
the exact generated destination local and `_args[index]` Clight expression.
-/
theorem lower_emitBoxedArgumentEntry_storeShape
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    (hemitted :
      ConstructorCorrespondence.emitBoxedArgumentEntry
          directContext entry =
        .ok surfaceStatement)
    (hlowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialState =
        .ok (clightStatement, finalState)) :
    ∃ parameter index literalType destinationIdentifier
        identifierState addedState argumentBinding indexExpression
        elementType,
      entry = (parameter, index) ∧
      surfaceStatement =
        .declare .automatic .leanObjectPointer
          (Direct.binderName parameter.binderName)
          (some (.expression
            (.subscript
              (.local "_args" (.pointer .leanObjectPointer))
              (.integer index .none literalType)
              .leanObjectPointer))) ∧
      (ToClight.resolveIdentifier clightContext
          (Direct.binderName parameter.binderName)).run initialState =
        .ok (destinationIdentifier, identifierState) ∧
      (ToClight.addDeclaredLocal {
        sourceName := Direct.binderName parameter.binderName
        identifier := destinationIdentifier
        type := elementType
        kind := .variable
      }).run identifierState =
        .ok ((), addedState) ∧
      ToClight.findLocal? "_args" addedState.locals =
        some argumentBinding ∧
      ToClight.integerExprResult clightContext index .none
          literalType =
        .ok indexExpression ∧
      ToClight.ofType clightContext .leanObjectPointer =
        .ok elementType ∧
      finalState = addedState ∧
      clightStatement =
        .sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr argumentBinding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType)) := by
  obtain
    ⟨parameter, index, literalType, entry_eq, _hliteral,
      surface_eq, _hnoSetup⟩ :=
    emitBoxedArgumentEntry_noSetup clightContext hemitted
  subst entry
  subst surfaceStatement
  obtain
    ⟨completeType, clightType, kind, destinationIdentifier,
      identifierState, addedState, loweredValue,
      hdeclarationType, hidentifier, hadd, hlowerValue,
      hstatement⟩ :=
    ToClight.lower_declaration_expression_decompose hlowering
  have hkind :
      kind = .variable :=
    ToClight.declarationType_kind_variable clightContext
      .leanObjectPointer completeType
      (some (.expression
        (.subscript
          (.local "_args" (.pointer .leanObjectPointer))
          (.integer index .none literalType)
          .leanObjectPointer)))
      clightType kind hdeclarationType
  subst kind
  change
    (do
      let translated ←
        ToClight.ofType clightContext .leanObjectPointer
      pure
        (Surface.CType.leanObjectPointer, translated,
          ToClight.LocalKind.variable)) =
      .ok (completeType, clightType, .variable)
    at hdeclarationType
  cases helement :
      ToClight.ofType clightContext .leanObjectPointer with
  | error error =>
      simp only [helement, Bind.bind, Except.bind]
        at hdeclarationType
      cases hdeclarationType
  | ok elementType =>
      simp only [helement, Bind.bind, Pure.pure, Except.bind,
        Except.pure] at hdeclarationType
      cases hdeclarationType
      cases hargument :
          ToClight.findLocal? "_args" addedState.locals with
      | none =>
          rw [ToClight.lowerExpr, StateT.run_bind] at hlowerValue
          have hlocal :
              (ToClight.lowerExpr clightContext
                (.local "_args"
                  (.pointer .leanObjectPointer))).run addedState =
                .error (.missingLocal "_args") := by
            simp [ToClight.lowerExpr, ToClight.getLocal,
              hargument, StateT.run_map]
            rfl
          simp only [hlocal, Bind.bind, Except.bind] at hlowerValue
          cases hlowerValue
      | some argumentBinding =>
          rw [ToClight.lowerExpr, StateT.run_bind] at hlowerValue
          have hlocal :=
            lower_local_expression clightContext addedState
              argumentBinding "_args"
              (.pointer .leanObjectPointer) hargument
          rw [hlocal] at hlowerValue
          simp only [Bind.bind, Pure.pure, Except.bind, Except.pure,
            StateT.bind, StateT.lift, StateT.pure, StateT.run, liftM,
            MonadLiftT.monadLift, MonadLift.monadLift] at hlowerValue
          cases hindex :
              ToClight.integerExprResult clightContext index .none
                literalType with
          | error error =>
              have hlowerIndex :
                  (ToClight.lowerExpr clightContext
                    (.integer index .none literalType)).run
                      addedState =
                    .error error := by
                simp only [ToClight.lowerExpr,
                  ToClight.integerExpr]
                rw [hindex]
                simp only [StateT.run_bind, StateT.run_lift,
                  StateT.run_pure]
                rfl
              change
                ToClight.lowerExpr clightContext
                    (.integer index .none literalType) addedState =
                  .error error
                at hlowerIndex
              simp only [hlowerIndex] at hlowerValue
              cases hlowerValue
          | ok indexExpression =>
              have hlowerIndex :
                  (ToClight.lowerExpr clightContext
                    (.integer index .none literalType)).run
                      addedState =
                    .ok
                      ({ setup := []
                         value := indexExpression },
                        addedState) := by
                simp only [ToClight.lowerExpr,
                  ToClight.integerExpr]
                rw [hindex]
                simp only [StateT.run_bind, StateT.run_lift,
                  StateT.run_pure]
                rfl
              change
                ToClight.lowerExpr clightContext
                    (.integer index .none literalType) addedState =
                  .ok
                    ({ setup := []
                       value := indexExpression },
                      addedState)
                at hlowerIndex
              simp only [hlowerIndex, helement] at hlowerValue
              rcases hlowerValue with
                ⟨rfl, rfl⟩
              refine
                ⟨parameter, index, literalType,
                  destinationIdentifier, identifierState, finalState,
                  argumentBinding, indexExpression, clightType,
                  rfl, rfl, hidentifier, ?_, hargument, hindex,
                  rfl, rfl, ?_⟩
              · simpa using hadd
              · simpa [ToClight.localExpr, ToClight.assignLValue,
                  Clight.Statement.makeSeq,
                  Clight.Statement.makeSeqFrom] using hstatement

/--
If `_args` already resolves before a boxed declaration lowers, the
generated subscript expression uses that same binding. Destination-name
allocation and destination-local insertion cannot replace the parameter.
-/
theorem lower_emitBoxedArgumentEntry_storeShape_fromArgument
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    {argumentBinding : ToClight.LocalBinding}
    (hargument :
      ToClight.findLocal? "_args" initialState.locals =
        some argumentBinding)
    (hemitted :
      ConstructorCorrespondence.emitBoxedArgumentEntry
          directContext entry =
        .ok surfaceStatement)
    (hlowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialState =
        .ok (clightStatement, finalState)) :
    ∃ parameter index literalType destinationIdentifier
        indexExpression elementType,
      entry = (parameter, index) ∧
      surfaceStatement =
        .declare .automatic .leanObjectPointer
          (Direct.binderName parameter.binderName)
          (some (.expression
            (.subscript
              (.local "_args" (.pointer .leanObjectPointer))
              (.integer index .none literalType)
              .leanObjectPointer))) ∧
      ToClight.integerExprResult clightContext index .none
          literalType =
        .ok indexExpression ∧
      ToClight.ofType clightContext .leanObjectPointer =
        .ok elementType ∧
      ToClight.findLocal? "_args" finalState.locals =
        some argumentBinding ∧
      clightStatement =
        .sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr argumentBinding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType)) := by
  obtain
    ⟨parameter, index, literalType, destinationIdentifier,
      identifierState, addedState, loweredArgumentBinding,
      indexExpression, elementType, entry_eq, surface_eq,
      hidentifier, hadd, hloweredArgument, hindex, helement,
      final_eq, statement_eq⟩ :=
    lower_emitBoxedArgumentEntry_storeShape hemitted hlowering
  have identifierState_eq :
      identifierState = initialState :=
    (ToClight.resolveIdentifier_success hidentifier).2
  have argumentAtIdentifierState :
      ToClight.findLocal? "_args" identifierState.locals =
        some argumentBinding := by
    simpa [identifierState_eq] using hargument
  have argumentAtAddedState :
      ToClight.findLocal? "_args" addedState.locals =
        some argumentBinding :=
    ToClight.addDeclaredLocal_preserves_local hadd
      argumentAtIdentifierState
  have argumentBinding_eq :
      loweredArgumentBinding = argumentBinding := by
    exact Option.some.inj
      (hloweredArgument.symm.trans argumentAtAddedState)
  subst loweredArgumentBinding
  exact
    ⟨parameter, index, literalType, destinationIdentifier,
      indexExpression, elementType, entry_eq, surface_eq, hindex,
      helement, by simpa [final_eq] using argumentAtAddedState,
      statement_eq⟩

/--
Per-entry certificate for boxed-argument emission and
checked lowering.
-/
def BoxedArgumentEntryLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (entry : Param .impure × Nat)
    (surfaceStatement : Surface.Statement)
    (initialState finalState : ToClight.State)
    (clightStatement : Clight.Statement) : Prop :=
  ∃ parameter index literalType clightLeft clightRight,
    entry = (parameter, index) ∧
    surfaceStatement =
      .declare .automatic .leanObjectPointer
        (Direct.binderName parameter.binderName)
        (some (.expression
          (.subscript
            (.local "_args" (.pointer .leanObjectPointer))
            (.integer index .none literalType)
            .leanObjectPointer))) ∧
    ConstructorCorrespondence.emitBoxedArgumentEntry
        directContext entry =
      .ok surfaceStatement ∧
    (ToClight.lowerStatement clightContext
      surfaceStatement).run initialState =
      .ok (clightStatement, finalState) ∧
    clightStatement =
      .sequence .skip (.assign clightLeft clightRight)

/--
A boxed-argument entry certificate gives the checked lowering of its Surface-C statement:
`surfaceStatement` lowers from `initialState` to `clightStatement`, ending in `finalState`.
-/
theorem BoxedArgumentEntryLowering.statementLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    (lowering :
      BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState clightStatement) :
    (ToClight.lowerStatement clightContext
      surfaceStatement).run initialState =
      .ok (clightStatement, finalState) := by
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entryEq, _surfaceEq, _emission, statementLowering,
      _statementEq⟩ :=
    lowering
  exact statementLowering

/--
If the boxed-argument entry `entry` emits to `surfaceStatement` (`emitBoxedArgumentEntry`) and
`surfaceStatement` lowers from `initialState` to `clightStatement` ending in `finalState`, then
`BoxedArgumentEntryLowering` holds for them.
-/
theorem BoxedArgumentEntryLowering.ofSuccess
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    (hemitted :
      ConstructorCorrespondence.emitBoxedArgumentEntry
          directContext entry =
        .ok surfaceStatement)
    (hlowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialState =
        .ok (clightStatement, finalState)) :
    BoxedArgumentEntryLowering directContext clightContext
      entry surfaceStatement initialState finalState
      clightStatement := by
  obtain
    ⟨parameter, index, literalType, clightLeft, clightRight,
      entry_eq, surface_eq, clight_eq⟩ :=
    lower_emitBoxedArgumentEntry_scalarStore hemitted hlowering
  exact
    ⟨parameter, index, literalType, clightLeft, clightRight,
      entry_eq, surface_eq, hemitted, hlowering, clight_eq⟩

/--
Constructor-complete checked lowering of a list of boxed-entry
arguments. The state indices expose the exact lowering-state transition
between every generated declaration.
-/
inductive BoxedArgumentListLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context) :
    List (Param .impure × Nat) →
    List Surface.Statement →
    ToClight.State →
    List Clight.Statement →
    ToClight.State →
    Prop where
  | nil (state : ToClight.State) :
      BoxedArgumentListLowering directContext clightContext
        [] [] state [] state
  | cons
      {entry : Param .impure × Nat}
      {entries : List (Param .impure × Nat)}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      {initialState middleState finalState : ToClight.State}
      {clightStatement : Clight.Statement}
      {clightStatements : List Clight.Statement}
      (head :
        BoxedArgumentEntryLowering directContext clightContext
          entry surfaceStatement initialState middleState
          clightStatement)
      (tail :
        BoxedArgumentListLowering directContext clightContext
          entries surfaceStatements middleState clightStatements
          finalState) :
      BoxedArgumentListLowering directContext clightContext
        (entry :: entries)
        (surfaceStatement :: surfaceStatements)
        initialState
        (clightStatement :: clightStatements)
        finalState

/--
One exact boxed-argument declaration lowers to a statement containing no
Clight label declarations.
-/
theorem BoxedArgumentEntryLowering.labelAbsent
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    (lowering :
      BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState clightStatement)
    (label : Clight.Ident) :
    clightStatement.LabelAbsent label := by
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entryEq, _surfaceEq, _emission, _statementLowering,
      statementEq⟩ :=
    lowering
  rw [statementEq]
  simp [Clight.Statement.LabelAbsent]

/--
The complete checked boxed-argument prefix contains no Clight label
declarations, independently of the selected label.
-/
theorem BoxedArgumentListLowering.labelsAbsent
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (lowering :
      BoxedArgumentListLowering directContext clightContext
        entries surfaceStatements initialState clightStatements finalState)
    (label : Clight.Ident) :
    Clight.StatementList.LabelAbsent label clightStatements := by
  induction lowering with
  | nil state =>
      intro statement member
      simp at member
  | cons head tail inductionHypothesis =>
      intro statement member
      simp only [List.mem_cons] at member
      cases member with
      | inl statement_eq =>
          subst statement
          exact head.labelAbsent label
      | inr tailMember =>
          exact inductionHypothesis statement tailMember

/--
Checked lowering of one boxed-entry declaration, refined with the
particular `_args` binding used by its generated Clight store.
-/
def BoxedArgumentEntryStoreLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (argumentBinding : ToClight.LocalBinding)
    (entry : Param .impure × Nat)
    (surfaceStatement : Surface.Statement)
    (initialState finalState : ToClight.State)
    (clightStatement : Clight.Statement) : Prop :=
  ∃ destinationIdentifier indexExpression elementType,
    BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        clightStatement ∧
      ToClight.ofType clightContext .leanObjectPointer =
        .ok elementType ∧
      ToClight.findLocal? "_args" initialState.locals =
        some argumentBinding ∧
      ToClight.findLocal? "_args" finalState.locals =
        some argumentBinding ∧
      clightStatement =
        .sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr argumentBinding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType))

/--
Any exact per-entry lowering refines to the concrete shared-argument store
shape once the incoming `_args` binding is fixed.
-/
theorem BoxedArgumentEntryStoreLowering.ofLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {argumentBinding : ToClight.LocalBinding}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    (lowering :
      BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState clightStatement)
    (hargument :
      ToClight.findLocal? "_args" initialState.locals =
        some argumentBinding) :
    BoxedArgumentEntryStoreLowering directContext clightContext
      argumentBinding entry surfaceStatement initialState finalState
      clightStatement := by
  have loweringCopy := lowering
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entry_eq, _surface_eq, hemitted, hlowering,
      _clight_eq⟩ :=
    lowering
  obtain
    ⟨_parameter, _index, _literalType, destinationIdentifier,
      indexExpression, elementType, _entry_eq, _surface_eq,
      _hindex, helement, hargumentAfter, hstatement⟩ :=
    lower_emitBoxedArgumentEntry_storeShape_fromArgument
      hargument hemitted hlowering
  exact
    ⟨destinationIdentifier, indexExpression, elementType,
      loweringCopy, helement, hargument, hargumentAfter,
      hstatement⟩

/--
The destination pair appearing in the exact generated Clight store is precisely
the automatic variable added (`ToClight.addVariable`) by checked declaration lowering.
-/
theorem BoxedArgumentEntryStoreLowering.variables_eq
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {argumentBinding : ToClight.LocalBinding}
    {entry : Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {destinationIdentifier : Clight.Ident}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    (lowering :
      BoxedArgumentEntryStoreLowering directContext clightContext
        argumentBinding entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr argumentBinding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType)))) :
    finalState.variables =
      ToClight.addVariable (destinationIdentifier, elementType) initialState.variables := by
  obtain
    ⟨_storeDestination, _storeIndex, _storeType, loweringEq,
      _elementTranslation, _argumentBefore, _argumentAfter,
      _storeStatementShape⟩ :=
    lowering
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entryEq, _surfaceEq, emission, statementLowering,
      _statementEq⟩ :=
    loweringEq
  obtain
    ⟨_shapeParameter, _shapeIndex, _shapeLiteralType,
      loweredDestinationIdentifier, identifierState, addedState,
      _loweredArgumentBinding, _loweredIndexExpression,
      loweredElementType, _shapeEntryEq, _shapeSurfaceEq,
      identifierResolution, destinationInsertion, _argumentResolution,
      _indexLowering, _elementLowering, finalStateEq,
      statementShape⟩ :=
    lower_emitBoxedArgumentEntry_storeShape emission statementLowering
  have destinationPairEq :
      (destinationIdentifier, elementType) =
        (loweredDestinationIdentifier, loweredElementType) := by
    have extracted :=
      congrArg
        (fun statement =>
          match statement with
          | .sequence .skip
              (.assign (.variable identifier type) _) =>
              some (identifier, type)
          | _ => none)
        statementShape
    exact Option.some.inj extracted
  have identifierStateEq :
      identifierState = initialState :=
    (ToClight.resolveIdentifier_success identifierResolution).2
  have variablesEq :=
    ToClight.addDeclaredLocal_variable_success
      (binding := {
        sourceName :=
          Direct.binderName _shapeParameter.binderName
        identifier := loweredDestinationIdentifier
        type := loweredElementType
        kind := .variable
      })
      rfl destinationInsertion
  calc
    finalState.variables = addedState.variables := by
      rw [finalStateEq]
    _ =
        ToClight.addVariable (loweredDestinationIdentifier, loweredElementType)
          identifierState.variables :=
      variablesEq
    _ =
        ToClight.addVariable (loweredDestinationIdentifier, loweredElementType)
          initialState.variables := by
      rw [identifierStateEq]
    _ =
        ToClight.addVariable (destinationIdentifier, elementType)
          initialState.variables := by
      rw [destinationPairEq]

/--
Every declaration in a boxed-argument lowering uses one shared `_args`
binding, and that binding remains available after the entire prefix.
-/
inductive BoxedArgumentListStoreLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (argumentBinding : ToClight.LocalBinding) :
    List (Param .impure × Nat) →
    List Surface.Statement →
    ToClight.State →
    List Clight.Statement →
    ToClight.State →
    Prop where
  | nil
      (state : ToClight.State)
      (argument :
        ToClight.findLocal? "_args" state.locals =
          some argumentBinding) :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding [] [] state [] state
  | cons
      {entry : Param .impure × Nat}
      {entries : List (Param .impure × Nat)}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      {initialState middleState finalState : ToClight.State}
      {clightStatement : Clight.Statement}
      {clightStatements : List Clight.Statement}
      (head :
        BoxedArgumentEntryStoreLowering directContext clightContext
          argumentBinding entry surfaceStatement initialState
          middleState clightStatement)
      (tail :
        BoxedArgumentListStoreLowering directContext clightContext
          argumentBinding entries surfaceStatements middleState
          clightStatements finalState) :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding (entry :: entries)
        (surfaceStatement :: surfaceStatements) initialState
        (clightStatement :: clightStatements) finalState

/--
The constructor-complete boxed-argument lowering refines recursively to one
shared-argument store certificate at arbitrary arity.
-/
theorem BoxedArgumentListStoreLowering.ofLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {argumentBinding : ToClight.LocalBinding}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (lowering :
      BoxedArgumentListLowering directContext clightContext
        entries surfaceStatements initialState clightStatements
        finalState)
    (hargument :
      ToClight.findLocal? "_args" initialState.locals =
        some argumentBinding) :
    BoxedArgumentListStoreLowering directContext clightContext
      argumentBinding entries surfaceStatements initialState
      clightStatements finalState := by
  induction lowering with
  | nil state =>
      exact .nil state hargument
  | cons head tail inductionHypothesis =>
      have headStore :=
        BoxedArgumentEntryStoreLowering.ofLowering head hargument
      obtain
        ⟨destinationIdentifier, indexExpression, elementType,
          headLowering, elementTranslation, argumentBefore,
          argumentAfter, statementShape⟩ :=
        headStore
      exact .cons
        ⟨destinationIdentifier, indexExpression, elementType,
          headLowering, elementTranslation, argumentBefore,
          argumentAfter, statementShape⟩
        (inductionHypothesis argumentAfter)

/--
Every automatic variable already accumulated before a boxed-argument prefix
remains in the final lowering state.
-/
theorem BoxedArgumentListStoreLowering.preservesVariable
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {argumentBinding : ToClight.LocalBinding}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (lowering :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding entries surfaceStatements initialState
        clightStatements finalState)
    {item : Clight.Ident × Clight.CType}
    (member :
      item ∈ initialState.variables) :
    item ∈ finalState.variables := by
  induction lowering with
  | nil state argument =>
      exact member
  | @cons entry entries surfaceStatement surfaceStatements
      initialState middleState finalState clightStatement
      clightStatements head tail inductionHypothesis =>
      have headCopy := head
      obtain
        ⟨destinationIdentifier, indexExpression, elementType,
          _head, _elementTranslation, _argumentBefore,
          _argumentAfter, statementShape⟩ :=
        head
      subst clightStatement
      have variablesEq :=
        BoxedArgumentEntryStoreLowering.variables_eq headCopy
      apply inductionHypothesis
      rw [variablesEq]
      exact ToClight.mem_addVariable.mpr (Or.inr member)

/--
Structural record that every exact generated boxed store targets a pair present
in a selected Clight automatic-variable list.
-/
inductive BoxedArgumentDestinationMembers
    (argumentBinding : ToClight.LocalBinding)
    (variables : List (Clight.Ident × Clight.CType)) :
    List (Param .impure × Nat) →
    List Surface.Statement →
    List Clight.Statement →
    Prop where
  | nil :
      BoxedArgumentDestinationMembers argumentBinding variables [] [] []
  | cons
      {entry : Param .impure × Nat}
      {entries : List (Param .impure × Nat)}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      {tailClightStatements : List Clight.Statement}
      {destinationIdentifier : Clight.Ident}
      {indexExpression : Clight.Expr}
      {elementType : Clight.CType}
      (member :
        (destinationIdentifier, elementType) ∈ variables)
      (tail :
        BoxedArgumentDestinationMembers argumentBinding variables
          entries surfaceStatements tailClightStatements) :
      BoxedArgumentDestinationMembers argumentBinding variables
        (entry :: entries)
        (surfaceStatement :: surfaceStatements)
        (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr argumentBinding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)) ::
          tailClightStatements)

/--
The boxed-argument lowering places every generated destination
in the final accumulated automatic-variable list.
-/
theorem BoxedArgumentListStoreLowering.destinationMembers
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {argumentBinding : ToClight.LocalBinding}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (lowering :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding entries surfaceStatements initialState
        clightStatements finalState) :
    BoxedArgumentDestinationMembers argumentBinding finalState.variables
      entries surfaceStatements clightStatements := by
  induction lowering with
  | nil state argument =>
      exact .nil
  | @cons entry entries surfaceStatement surfaceStatements
      initialState middleState finalState clightStatement
      clightStatements head tail inductionHypothesis =>
      have headCopy := head
      obtain
        ⟨destinationIdentifier, indexExpression, elementType,
          _head, _elementTranslation, _argumentBefore,
          _argumentAfter, statementShape⟩ :=
        head
      subst clightStatement
      have variablesEq :=
        BoxedArgumentEntryStoreLowering.variables_eq headCopy
      have middleMember :
          (destinationIdentifier, elementType) ∈
            middleState.variables := by
        rw [variablesEq]
        exact ToClight.mem_addVariable.mpr (Or.inl rfl)
      exact
        .cons (tail.preservesVariable middleMember)
          inductionHypothesis

/--
Destination membership transports to any larger automatic-variable list.
-/
theorem BoxedArgumentDestinationMembers.mono
    {argumentBinding : ToClight.LocalBinding}
    {initialVariables finalVariables :
      List (Clight.Ident × Clight.CType)}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {clightStatements : List Clight.Statement}
    (members :
      BoxedArgumentDestinationMembers argumentBinding initialVariables
        entries surfaceStatements clightStatements)
    (included :
      ∀ item,
        item ∈ initialVariables →
          item ∈ finalVariables) :
    BoxedArgumentDestinationMembers argumentBinding finalVariables
      entries surfaceStatements clightStatements := by
  induction members with
  | nil =>
      exact .nil
  | cons member tail inductionHypothesis =>
      exact .cons (included _ member) inductionHypothesis

/--
Successful emission and successful checked list lowering produce
an exact scalar-store certificate for every boxed argument, at arbitrary
arity.
-/
theorem boxedArgumentListLowering_of_success
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (hemission :
      entries.mapM
          (ConstructorCorrespondence.emitBoxedArgumentEntry
            directContext) =
        .ok surfaceStatements)
    (hlowering :
      (ToClight.lowerStatements clightContext
        surfaceStatements).run initialState =
        .ok (clightStatements, finalState)) :
    BoxedArgumentListLowering directContext clightContext
      entries surfaceStatements initialState clightStatements
      finalState := by
  induction entries generalizing surfaceStatements initialState
      clightStatements finalState with
  | nil =>
      simp only [List.mapM_nil] at hemission
      injection hemission with surface_eq
      subst surfaceStatements
      simp only [ToClight.lowerStatements] at hlowering
      cases hlowering
      exact .nil initialState
  | cons entry entries inductionHypothesis =>
      cases hhead :
          ConstructorCorrespondence.emitBoxedArgumentEntry
            directContext entry with
      | error error =>
          simp only [List.mapM_cons, hhead, Bind.bind,
            Except.bind] at hemission
          cases hemission
      | ok surfaceStatement =>
          cases htail :
              entries.mapM
                (ConstructorCorrespondence.emitBoxedArgumentEntry
                  directContext) with
          | error error =>
              simp only [List.mapM_cons, hhead, htail, Bind.bind,
                Except.bind] at hemission
              cases hemission
          | ok tailStatements =>
              simp only [List.mapM_cons, hhead, htail, Bind.bind,
                Pure.pure, Except.bind, Except.pure] at hemission
              injection hemission with surface_eq
              subst surfaceStatements
              rw [ToClight.lowerStatements.eq_2,
                StateT.run_bind] at hlowering
              cases hlowerHead :
                  (ToClight.lowerStatement clightContext
                    surfaceStatement).run initialState with
              | error error =>
                  rw [hlowerHead] at hlowering
                  cases hlowering
              | ok headResult =>
                  obtain ⟨clightStatement, middleState⟩ :=
                    headResult
                  rw [hlowerHead] at hlowering
                  change
                    (do
                      let tail ←
                        ToClight.lowerStatements clightContext
                          tailStatements
                      pure (clightStatement :: tail)).run
                        middleState =
                      .ok (clightStatements, finalState)
                    at hlowering
                  rw [StateT.run_bind] at hlowering
                  cases hlowerTail :
                      (ToClight.lowerStatements clightContext
                        tailStatements).run middleState with
                  | error error =>
                      rw [hlowerTail] at hlowering
                      cases hlowering
                  | ok tailResult =>
                      obtain ⟨tailClightStatements, tailState⟩ :=
                        tailResult
                      rw [hlowerTail] at hlowering
                      injection hlowering with output_eq
                      have clight_eq :
                          clightStatements =
                            clightStatement ::
                              tailClightStatements := by
                        simpa using
                          (congrArg Prod.fst output_eq).symm
                      have state_eq :
                          finalState = tailState := by
                        simpa using
                          (congrArg Prod.snd output_eq).symm
                      subst clightStatements
                      subst finalState
                      exact
                        .cons
                          (BoxedArgumentEntryLowering.ofSuccess
                            hhead hlowerHead)
                          (inductionHypothesis htail hlowerTail)

/--
Successful lowering of the actual boxed-argument declaration
prefix yields an exact scalar-store certificate for every declaration.
-/
theorem boxedArgumentDeclarations_lowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {declaration : Decl .impure}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (hemission :
      Direct.boxedArgumentDeclarations directContext declaration =
        .ok surfaceStatements)
    (hlowering :
      (ToClight.lowerStatements clightContext
        surfaceStatements).run initialState =
        .ok (clightStatements, finalState)) :
    BoxedArgumentListLowering directContext clightContext
      declaration.params.toList.zipIdx surfaceStatements
      initialState clightStatements finalState := by
  cases hvoid :
      declaration.params.any
        (fun parameter => parameter.type.isVoid) with
  | true =>
      simp only [Direct.boxedArgumentDeclarations, EmitC.Utf8.Expr.bytesIsVoid_eq, hvoid, ite_true,
        Bind.bind, Except.bind] at hemission
      cases hemission
  | false =>
      simp only [Direct.boxedArgumentDeclarations, EmitC.Utf8.Expr.bytesIsVoid_eq, hvoid,
        Bool.false_eq_true, ↓reduceIte] at hemission
      change
        declaration.params.toList.zipIdx.mapM
            (ConstructorCorrespondence.emitBoxedArgumentEntry
              directContext) =
          .ok surfaceStatements
        at hemission
      exact
        boxedArgumentListLowering_of_success hemission hlowering

/--
A successful active function emission retains the exact surface-C
result selected from the impure declaration type.
-/
theorem emitFunctionDefinition_result
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some definition)) :
    Direct.ofImpureType declaration.type = .ok definition.result := by
  obtain ⟨_, _, _, _, hresult, _, _, _, hdefinition⟩ :=
    emitFunctionDefinition_components hinfo hactive hvalue hemission
  cases hdefinition
  exact hresult

/--
A successful active function emission exposes the exact outer
unpack computation, emitted code statement, and reserved `_start` suffix for
both boxed and nonboxed entry conventions.
-/
theorem emitFunctionDefinition_body
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some definition)) :
    let context : Direct.Context := {
      baseContext with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
    let boxedEntry :=
      declaration.params.size > context.closureMaxArgs &&
        info.boxedName
    ∃ unpack codeStatement,
      ConstructorCorrespondence.emitDefinitionUnpack
          context boxedEntry declaration =
        .ok unpack ∧
      Direct.emitCode context code = .ok codeStatement ∧
      definition.body =
        unpack ++ [.label "_start" [codeStatement]] := by
  obtain ⟨_, _, unpack, codeStatement, _, _, hunpack, hcode, hdefinition⟩ :=
    emitFunctionDefinition_components hinfo hactive hvalue hemission
  cases hdefinition
  exact ⟨unpack, codeStatement, hunpack, hcode, rfl⟩

/--
A successful active function emission retains exactly the
parameter list returned by the shared definition-parameter constructor.
-/
theorem emitFunctionDefinition_parameters
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some definition)) :
    let context : Direct.Context := {
      baseContext with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
    ConstructorCorrespondence.emitDefinitionParameters
        context info declaration =
      .ok definition.parameters := by
  obtain ⟨_, _, _, _, _, hparameters, _, _, hdefinition⟩ :=
    emitFunctionDefinition_components hinfo hactive hvalue hemission
  cases hdefinition
  exact hparameters

/--
A successful function emission under the real boxed-entry
condition has exactly the generated boxed declarations followed by the
`_start` label containing the emitted code body.
-/
theorem emitFunctionDefinition_boxed_body
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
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
        .ok (some definition)) :
    let context : Direct.Context := {
      baseContext with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
    ∃ unpack codeStatement,
      definition.parameters =
          [({
            type := .pointer .leanObjectPointer
            name := some "_args"
          } : Surface.Parameter)] ∧
        Direct.boxedArgumentDeclarations context declaration =
          .ok unpack ∧
        Direct.emitCode context code = .ok codeStatement ∧
        definition.body =
          unpack ++ [.label "_start" [codeStatement]] := by
  let context : Direct.Context := {
    baseContext with
    currentFunction := declaration.name
    currentParameters := declaration.params
  }
  let boxedEntry :=
    declaration.params.size > context.closureMaxArgs &&
      info.boxedName
  have hemptyFalse :
      declaration.params.isEmpty = false := by
    cases hempty : declaration.params.isEmpty with
    | false =>
        rfl
    | true =>
        have hparamsEmpty :
            declaration.params = #[] :=
          Array.isEmpty_iff.mp hempty
        have hnotLarger :
            ¬baseContext.closureMaxArgs <
              declaration.params.size := by
          simp [hparamsEmpty]
        exact False.elim (hnotLarger hboxed.1)
  have hboxedEntry :
      boxedEntry = true := by
    simp [boxedEntry, context, hboxed]
  obtain ⟨_, parameters, unpack, codeStatement, _, hparameters, hunpack,
    hcodeStatement, hdefinition⟩ :=
    emitFunctionDefinition_components hinfo hactive hvalue hemission
  cases hdefinition
  change
    ConstructorCorrespondence.emitDefinitionParameters
        context info declaration =
      .ok parameters at hparameters
  change
    ConstructorCorrespondence.emitDefinitionUnpack
        context boxedEntry declaration =
      .ok unpack at hunpack
  have hunpackEmitted :
      Direct.boxedArgumentDeclarations context declaration =
        .ok unpack := by
    simpa [ConstructorCorrespondence.emitDefinitionUnpack,
      hboxedEntry] using hunpack
  have parameters_eq :
      parameters =
        [({
          type := .pointer .leanObjectPointer
          name := some "_args"
        } : Surface.Parameter)] := by
    have emitted_result :
        (Except.ok
          [({
            type := .pointer .leanObjectPointer
            name := some "_args"
          } : Surface.Parameter)] :
          Direct.EmitResult (List Surface.Parameter)) =
          .ok parameters := by
      simpa [ConstructorCorrespondence.emitDefinitionParameters,
        context, hemptyFalse, hboxedEntry, hboxed,
        Pure.pure, Except.pure] using hparameters
    injection emitted_result with emitted_eq
    exact emitted_eq.symm
  exact ⟨unpack, codeStatement, parameters_eq, hunpackEmitted,
    hcodeStatement, rfl⟩

/--
The actual function emitter uses exactly one `_args` pointer
parameter whenever the boxed-entry condition holds.
-/
theorem emitFunctionDefinition_boxed_parameters
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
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
        .ok (some definition)) :
    definition.parameters =
      [({
        type := .pointer .leanObjectPointer
        name := some "_args"
      } : Surface.Parameter)] := by
  obtain ⟨_unpack, _codeStatement, hparameters, _hunpack,
    _hcode, _hbody⟩ :=
    emitFunctionDefinition_boxed_body
      hinfo hactive hvalue hboxed hemission
  exact hparameters

/--
On the boxed-entry path, lowering the parameters of the emitted function
from any state yields exactly the singleton Clight parameter of `_args`.
-/
theorem emitFunctionDefinition_boxed_lowerParameters
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {parameters : List (Clight.Ident × Clight.CType)}
    {initialState finalState : ToClight.State}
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
        .ok (some definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext
          (.pointer .leanObjectPointer) =
        .ok clightType)
    (hlowering :
      (definition.parameters.mapM
        (ToClight.addParameter clightContext)).run initialState =
        .ok (parameters, finalState)) :
    parameters = [(identifier, clightType)] := by
  rw [emitFunctionDefinition_boxed_parameters
    hinfo hactive hvalue hboxed hemission] at hlowering
  exact ToClight.lowerParameters_singleton_result
    (hlowering := hlowering) rfl hidentifier htype

/--
Checked lowering of a void-valued C call whose arguments may contribute
setup statements. The generated setup executes before the final void call.
-/
theorem lower_void_call_with_argument_setup
    (context : ToClight.Context)
    (state functionState finalState : ToClight.State)
    (surfaceFunction : Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (clightFunction : Clight.Expr)
    (argumentSetup : List Clight.Statement)
    (clightArguments : List Clight.Expr)
    (hfunction :
      (ToClight.lowerExpr context surfaceFunction).run state =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (harguments :
      (ToClight.lowerExprList context surfaceArguments).run
          functionState =
        .ok ((argumentSetup, clightArguments), finalState)) :
    (ToClight.lowerStatement context
      (.expression
        (.call surfaceFunction surfaceArguments .void))).run state =
      .ok
        (Clight.Statement.makeSeq
          (argumentSetup ++
            [.call none clightFunction clightArguments]),
          finalState) := by
  have heffect :
      (ToClight.lowerEffect context
        (.call surfaceFunction surfaceArguments .void)).run state =
        .ok
          (argumentSetup ++
            [Clight.Statement.call none
              clightFunction clightArguments],
            finalState) := by
    rw [ToClight.lowerEffect, StateT.run_bind, hfunction]
    change
      (do
        let arguments' ←
          ToClight.lowerExprList context surfaceArguments
        pure
          ([] ++ arguments'.1 ++
            [Clight.Statement.call none
              clightFunction arguments'.2])).run functionState = _
    rw [StateT.run_bind, harguments]
    rfl
  rw [ToClight.lowerStatement, StateT.run_bind, heffect]
  rfl

/--
Checked lowering of a void-valued C call whose function and arguments
need no setup statements. This is the shape used by the emitted Lean runtime
operations in the recursive basic-block cases.
-/
theorem lower_void_call
    (context : ToClight.Context)
    (state functionState finalState : ToClight.State)
    (surfaceFunction : Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (hfunction :
      (ToClight.lowerExpr context surfaceFunction).run state =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (harguments :
      (ToClight.lowerExprList context surfaceArguments).run
          functionState =
        .ok (([], clightArguments), finalState)) :
    (ToClight.lowerStatement context
      (.expression
        (.call surfaceFunction surfaceArguments .void))).run state =
      .ok
        (.sequence .skip
          (.call none clightFunction clightArguments),
          finalState) := by
  change
    (ToClight.lowerStatement context
      (.expression
        (.call surfaceFunction surfaceArguments .void))).run state =
      .ok
        (Clight.Statement.makeSeq
          [.call none clightFunction clightArguments],
          finalState)
  exact
    lower_void_call_with_argument_setup
      context state functionState finalState surfaceFunction
      surfaceArguments clightFunction [] clightArguments
      hfunction harguments

/--
Singleton-list form of `lower_void_call`, used by terminal basic blocks whose
only generated statement is a runtime call.
-/
theorem lower_single_void_call
    (context : ToClight.Context)
    (state functionState finalState : ToClight.State)
    (surfaceFunction : Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (hfunction :
      (ToClight.lowerExpr context surfaceFunction).run state =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (harguments :
      (ToClight.lowerExprList context surfaceArguments).run
          functionState =
        .ok (([], clightArguments), finalState)) :
    (ToClight.lowerStatements context
      [.expression
        (.call surfaceFunction surfaceArguments .void)]).run state =
      .ok
        ([.sequence .skip
          (.call none clightFunction clightArguments)],
          finalState) := by
  rw [ToClight.lowerStatements]
  simp [lower_void_call context state functionState finalState
    surfaceFunction surfaceArguments clightFunction clightArguments
    hfunction harguments, ToClight.lowerStatements]
  rfl

end LeanCodegen.EmitC.SemanticBridge
