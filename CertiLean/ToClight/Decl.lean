/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Stmt

/-!
# Lowering of declarations, assignments and calls

Inversion and exact-shape lemmas for the Surface-C statement lowerer. For automatic
declarations with or without an initializer they recover the local binding fixed by
identifier and type translation, the pair prepended to the Clight automatic-variable
list, and the single stack store produced by an initializer without setup. The same
facts are lifted to the declaration prefix of `emitCode`
(`lower_codeDeclarations_erased` and the member lemmas after it) and to declarations
occurring directly in any lowered statement list.

The remaining lemmas fix the lowering of assignments (`lower_assignment_success`,
`lower_local_assignment_success`), of expression lists, and of non-void calls: with or
without argument setup, assigned to an l-value, under a unary operation, or initializing
a declaration, following the call-into-temporary shape of CompCert's expression
simplification. The module ends with append, cons, singleton and member inversion for
`lowerStatements`.
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.EmitC

open CertiLean.CompCert.V318

/--
Successful lowering of an automatic declaration without an initializer runs
`addDeclaredLocal` on the exact variable binding fixed by identifier and type
translation, from the initial state to the final state.
-/
theorem lower_declaration_without_initializer_add
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {statement : Clight.Statement}
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context surfaceType = .ok clightType)
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name none)).run
          initialState =
        .ok (statement, finalState)) :
    (addDeclaredLocal {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      }).run initialState = .ok ((), finalState) := by
  obtain ⟨completeType, clightType', kind, identifier', identifierState, addedState, -,
      hdeclarationType, hresolve, hadd, hinitializer⟩ :=
    lower_declare_success hlowering
  obtain ⟨rfl, rfl, htype'⟩ := declarationType_none_success hdeclarationType
  obtain ⟨hidentifier', rfl⟩ := resolveIdentifier_success hresolve
  rw [hidentifier] at hidentifier'
  rw [htype] at htype'
  cases hidentifier'
  cases htype'
  cases hinitializer
  exact hadd

/--
Successful lowering of an automatic declaration without an initializer
records the exact binding fixed by identifier and type translation.
-/
theorem lower_declaration_without_initializer_resolves_eq
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {statement : Clight.Statement}
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context surfaceType = .ok clightType)
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name none)).run
          initialState =
        .ok (statement, finalState)) :
    findLocal? name finalState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
  exact addDeclaredLocal_resolves
    (lower_declaration_without_initializer_add hidentifier htype hlowering)

/--
Successful lowering of an uninitialized automatic declaration exposes every
concrete witness needed to certify its generated Clight local.
-/
theorem lower_declaration_without_initializer_resolves_generated
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {name : String}
    {statement : Clight.Statement}
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name none)).run
          initialState =
        .ok (statement, finalState)) :
    ∃ identifier clightType,
      context.identifier name = some identifier ∧
        ofType context surfaceType = .ok clightType ∧
        findLocal? name finalState.locals =
          some {
            sourceName := name
            identifier := identifier
            type := clightType
            kind := .variable
          } := by
  obtain ⟨completeType, clightType, kind, identifier, identifierState, addedState, -,
      hdeclarationType, hresolve, hadd, hinitializer⟩ :=
    lower_declare_success hlowering
  obtain ⟨rfl, rfl, htype⟩ := declarationType_none_success hdeclarationType
  cases hinitializer
  exact ⟨identifier, clightType, (resolveIdentifier_success hresolve).1, htype,
    addDeclaredLocal_resolves hadd⟩

/--
An uninitialized automatic declaration adds exactly its checked identifier and type to the
Clight automatic-variable list (`addVariable`).
-/
theorem lower_declaration_without_initializer_variables_eq
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {statement : Clight.Statement}
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context surfaceType = .ok clightType)
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name none)).run
          initialState =
        .ok (statement, finalState)) :
    finalState.variables =
      addVariable (identifier, clightType) initialState.variables := by
  exact addDeclaredLocal_variable_success rfl
    (lower_declaration_without_initializer_add hidentifier htype hlowering)

/--
Successful lowering of any automatic declaration records the exact binding
fixed by its checked declaration type and identifier. Initializer lowering
preserves that binding.
-/
theorem lower_declaration_resolves_eq
    {context : Context}
    {initialState finalState : State}
    {surfaceType completeType : Surface.CType}
    {initializer : Option Surface.Initializer}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {kind : LocalKind}
    {statement : Clight.Statement}
    (hdeclarationType :
      declarationType context surfaceType initializer =
        .ok (completeType, clightType, kind))
    (hidentifier :
      context.identifier name = some identifier)
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name initializer)).run
          initialState =
        .ok (statement, finalState)) :
    findLocal? name finalState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := kind
      } := by
  obtain ⟨completeType', clightType', kind', identifier', identifierState, addedState, -,
      hdeclarationType', hresolve, hadd, hinitializer⟩ :=
    lower_declare_success hlowering
  rw [hdeclarationType] at hdeclarationType'
  cases hdeclarationType'
  obtain ⟨hidentifier', rfl⟩ := resolveIdentifier_success hresolve
  rw [hidentifier] at hidentifier'
  cases hidentifier'
  have resolved := addDeclaredLocal_resolves hadd
  cases initializer with
  | none =>
      cases hinitializer
      exact resolved
  | some initializer =>
      rw [lowerInitializer_preservesLocals context _ completeType initializer addedState statement
        finalState hinitializer]
      exact resolved

/--
Decompose successful checked lowering of a scalar automatic declaration with
an expression initializer into the exact declaration, identifier, local-add,
expression-lowering, and generated-store computations.
-/
theorem lower_declaration_expression_decompose
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {name : String}
    {value : Surface.Expr}
    {statement : Clight.Statement}
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name
          (some (.expression value)))).run initialState =
        .ok (statement, finalState)) :
    ∃ completeType clightType kind identifier identifierState
        addedState loweredValue,
      declarationType context surfaceType
          (some (.expression value)) =
        .ok (completeType, clightType, kind) ∧
      (resolveIdentifier context name).run initialState =
        .ok (identifier, identifierState) ∧
      (addDeclaredLocal {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := kind
      }).run identifierState =
        .ok ((), addedState) ∧
      (lowerExpr context value).run addedState =
        .ok (loweredValue, finalState) ∧
      statement =
        Clight.Statement.makeSeq
          (loweredValue.setup ++
            [assignLValue
              (match kind with
              | .variable =>
                  .variable
                    (localExpr {
                      sourceName := name
                      identifier := identifier
                      type := clightType
                      kind := kind
                    })
              | .temporary => .temporary identifier)
              loweredValue.value]) := by
  obtain ⟨completeType, clightType, kind, identifier, identifierState, addedState, -,
      hdeclarationType, hresolve, hadd, hinitializer⟩ :=
    lower_declare_success hlowering
  lowering_cases hinitializer [lowerInitializer] with ⟨loweredValue, valueState⟩
  obtain ⟨rfl, rfl⟩ := hinitializer
  exact ⟨completeType, clightType, kind, identifier, identifierState, addedState, loweredValue,
    hdeclarationType, hresolve, hadd, hloweredValue, rfl⟩

/--
An expression-initialized automatic declaration adds exactly its checked identifier and type to
the Clight automatic-variable list (`addVariable`). Expression temporaries do not change that
list.
-/
theorem lower_declaration_expression_variables_eq
    {context : Context}
    {initialState finalState : State}
    {surfaceType completeType : Surface.CType}
    {name : String}
    {value : Surface.Expr}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {statement : Clight.Statement}
    (hdeclarationType :
      declarationType context surfaceType
          (some (.expression value)) =
        .ok (completeType, clightType, .variable))
    (hidentifier :
      context.identifier name = some identifier)
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name
          (some (.expression value)))).run initialState =
        .ok (statement, finalState)) :
    finalState.variables =
      addVariable (identifier, clightType) initialState.variables := by
  obtain ⟨decomposedType, decomposedClightType, kind,
      decomposedIdentifier, identifierState, addedState, loweredValue,
      declarationTypeLowering, identifierLowering, addLocalLowering,
      valueLowering, statement_eq⟩ :=
    lower_declaration_expression_decompose hlowering
  rw [hdeclarationType] at declarationTypeLowering
  injection declarationTypeLowering with declarationTriple_eq
  cases declarationTriple_eq
  obtain ⟨decomposedIdentifier_eq, identifierState_eq⟩ :=
    resolveIdentifier_success identifierLowering
  rw [hidentifier] at decomposedIdentifier_eq
  injection decomposedIdentifier_eq with identifier_eq
  subst decomposedIdentifier
  have addedVariables :=
    addDeclaredLocal_variable_success
      (binding := {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      })
      rfl addLocalLowering
  have finalVariables :=
    lowerExpr_preservesVariables context value
      addedState loweredValue finalState valueLowering
  rw [finalVariables, addedVariables, identifierState_eq]

/--
An initialized automatic declaration whose initializer lowers without setup
statements becomes exactly one Clight stack assignment.
-/
theorem lower_declaration_expression_no_setup_output
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {name : String}
    {value : Surface.Expr}
    {statement : Clight.Statement}
    (hnoSetup :
      ExpressionLowersWithoutSetup context value)
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name
          (some (.expression value)))).run initialState =
        .ok (statement, finalState)) :
    ∃ clightLeft clightRight,
      statement =
        .sequence .skip (.assign clightLeft clightRight) := by
  obtain
    ⟨completeType, clightType, kind, identifier, identifierState,
      addedState, loweredValue, hdeclarationType, _hidentifier,
      _hadd, hlowerValue, hstatement⟩ :=
    lower_declaration_expression_decompose hlowering
  have hkind :
      kind = .variable :=
    declarationType_kind_variable context surfaceType completeType
      (some (.expression value)) clightType kind hdeclarationType
  subst kind
  have hsetup :
      loweredValue.setup = [] :=
    hnoSetup addedState loweredValue finalState hlowerValue
  refine
    ⟨localExpr {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      },
      loweredValue.value, ?_⟩
  simpa [hsetup, assignLValue, Clight.Statement.makeSeq,
    Clight.Statement.makeSeqFrom] using hstatement

/--
Lowering a successful automatic declaration without an initializer preserves
every local lookup that existed before the declaration.
-/
theorem lower_declaration_without_initializer_preserves_local
    {context : Context}
    {initialState finalState : State}
    {surfaceType : Surface.CType}
    {declarationName name : String}
    {statement : Clight.Statement}
    {existing : LocalBinding}
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType declarationName none)).run
          initialState =
        .ok (statement, finalState))
    (resolved :
      findLocal? name initialState.locals = some existing) :
    findLocal? name finalState.locals = some existing := by
  obtain ⟨completeType, clightType, kind, identifier, identifierState, addedState, -,
      hdeclarationType, hresolve, hadd, hinitializer⟩ :=
    lower_declare_success hlowering
  obtain ⟨-, rfl⟩ := resolveIdentifier_success hresolve
  cases hinitializer
  exact addDeclaredLocal_preserves_local hadd resolved

/--
The declaration prefix emitted by `emitCode` lowers entirely to
Clight statements erased by `Cutil.sseq`.
-/
theorem lower_codeDeclarations_erased
    {context : Context}
    {declarations : List (Surface.CType × String)}
    {initialState finalState : State}
    {statements : List Clight.Statement}
    (hlowering :
      (lowerStatements context
        (Surface.Statement.codeDeclarations declarations)).run
          initialState =
        .ok (statements, finalState)) :
    Clight.Statement.sourceSeq statements = .skip := by
  induction declarations generalizing initialState finalState statements with
  | nil =>
      simp only [Surface.Statement.codeDeclarations, List.map_nil,
        lowerStatements] at hlowering
      change
        Except.ok ([], initialState) =
          Except.ok (statements, finalState) at hlowering
      injection hlowering with houtput
      have hstatements :
          statements = [] := by
        simpa using (congrArg Prod.fst houtput).symm
      rw [hstatements]
      rfl
  | cons declaration declarations inductionHypothesis =>
      obtain ⟨surfaceType, name⟩ := declaration
      simp only [Surface.Statement.codeDeclarations, List.map_cons]
        at hlowering
      cases hhead :
          (lowerStatement context
            (.declare .automatic surfaceType name none)).run
              initialState with
      | error error =>
          rw [lowerStatements, StateT.run_bind, hhead] at hlowering
          cases hlowering
      | ok result =>
          obtain ⟨head, middleState⟩ := result
          rw [lowerStatements, StateT.run_bind, hhead] at hlowering
          change
            (do
              let tail ← lowerStatements context
                (Surface.Statement.codeDeclarations declarations)
              pure (head :: tail)).run middleState =
                .ok (statements, finalState) at hlowering
          cases htail :
              (lowerStatements context
                (Surface.Statement.codeDeclarations declarations)).run
                  middleState with
          | error error =>
              rw [StateT.run_bind, htail] at hlowering
              cases hlowering
          | ok result =>
              obtain ⟨tail, tailState⟩ := result
              rw [StateT.run_bind, htail] at hlowering
              injection hlowering with houtput
              have hstatements :
                  statements = head :: tail := by
                simpa using (congrArg Prod.fst houtput).symm
              rw [hstatements]
              have hheadErased :
                  head = .skip :=
                lower_declaration_without_initializer_output hhead
              rw [hheadErased]
              simpa [Clight.Statement.sourceSeq,
                Clight.Statement.sourceSequence] using
                  inductionHypothesis htail

/--
Every member of a successfully lowered statement list is lowered by one
`lowerStatement` run from some intermediate state, and the statements after it
are lowered from that run's final state to the final state of the list.
-/
theorem lowerStatements_member_split
    {context : Context}
    {statements : List Surface.Statement}
    {statement : Surface.Statement}
    {initialState finalState : State}
    {clightStatements : List Clight.Statement}
    (hlowering :
      (lowerStatements context statements).run initialState =
        .ok (clightStatements, finalState))
    (member : statement ∈ statements) :
    ∃ beforeState afterState clightStatement rest restStatements,
      (lowerStatement context statement).run beforeState =
          .ok (clightStatement, afterState) ∧
        (lowerStatements context rest).run afterState =
          .ok (restStatements, finalState) := by
  simp only [lowerStatements_eq_mapM] at hlowering ⊢
  exact
    EmitC.Readiness.mapM_run_ok_induction (function := lowerStatement context)
      (motive := fun statements _ _ finalState => statement ∈ statements →
        ∃ (beforeState afterState : State) (clightStatement : Clight.Statement)
          (rest : List Surface.Statement) (restStatements : List Clight.Statement),
          (lowerStatement context statement).run beforeState =
              .ok (clightStatement, afterState) ∧
            (rest.mapM (lowerStatement context)).run afterState =
              .ok (restStatements, finalState))
      (fun _ member => by simp at member)
      (fun _ _ _ _ _ _ _ head tail inductionHypothesis member => by
        rcases List.mem_cons.1 member with rfl | member
        · exact ⟨_, _, _, _, _, head, tail⟩
        · exact inductionHypothesis member)
      hlowering member

/--
An uninitialized automatic declaration occurring directly in a successfully
lowered statement list occurs as its exact checked pair in the resulting
Clight automatic-variable list.
-/
theorem lowerStatements_uninitialized_declaration_member_variable
    {context : Context}
    {statements : List Surface.Statement}
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {initialState finalState : State}
    {clightStatements : List Clight.Statement}
    (hlowering :
      (lowerStatements context statements).run initialState =
        .ok (clightStatements, finalState))
    (member :
      .declare .automatic surfaceType name none ∈ statements)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context surfaceType = .ok clightType) :
    (identifier, clightType) ∈ finalState.variables := by
  obtain ⟨_, afterState, _, rest, restStatements, hhead, htail⟩ :=
    lowerStatements_member_split hlowering member
  apply lowerStatements_preservesVariable context rest afterState
    restStatements finalState (identifier, clightType) htail
  rw [lower_declaration_without_initializer_variables_eq hidentifier htype hhead]
  exact mem_addVariable.mpr (Or.inl rfl)

/--
An automatic declaration occurring directly in a successfully lowered
statement list resolves to its exact checked binding after the complete list.
-/
theorem lowerStatements_declaration_member_resolves_eq
    {context : Context}
    {statements : List Surface.Statement}
    {surfaceType completeType : Surface.CType}
    {initializer : Option Surface.Initializer}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {kind : LocalKind}
    {initialState finalState : State}
    {clightStatements : List Clight.Statement}
    (hlowering :
      (lowerStatements context statements).run initialState =
        .ok (clightStatements, finalState))
    (member :
      .declare .automatic surfaceType name initializer ∈ statements)
    (hdeclarationType :
      declarationType context surfaceType initializer =
        .ok (completeType, clightType, kind))
    (hidentifier :
      context.identifier name = some identifier) :
    findLocal? name finalState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := kind
      } := by
  obtain ⟨_, afterState, _, rest, restStatements, hhead, htail⟩ :=
    lowerStatements_member_split hlowering member
  exact lowerStatements_preservesLocal context rest afterState restStatements
    finalState name _ htail
    (lower_declaration_resolves_eq hdeclarationType hidentifier hhead)

/--
An uninitialized automatic declaration occurring in a successfully lowered
statement list resolves to the exact variable binding determined by its
source name, identifier, and checked type translation.
-/
theorem lowerStatements_uninitialized_declaration_member_resolves_eq
    {context : Context}
    {statements : List Surface.Statement}
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {initialState finalState : State}
    {clightStatements : List Clight.Statement}
    (hlowering :
      (lowerStatements context statements).run initialState =
        .ok (clightStatements, finalState))
    (member :
      .declare .automatic surfaceType name none ∈ statements)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context surfaceType = .ok clightType) :
    findLocal? name finalState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
  have hdeclarationType :
      declarationType context surfaceType none =
        .ok (surfaceType, clightType, .variable) := by
    unfold declarationType
    split <;> simp_all [ofType] <;> rfl
  exact
    lowerStatements_declaration_member_resolves_eq
      hlowering member hdeclarationType hidentifier

/--
Every member of a successfully lowered declaration prefix exposes
the identifier and translated type selected by the real lowering computation,
together with its exact final local lookup.
-/
theorem lower_codeDeclarations_member_resolves_generated
    {context : Context}
    {declarations : List (Surface.CType × String)}
    {surfaceType : Surface.CType}
    {name : String}
    {initialState finalState : State}
    {statements : List Clight.Statement}
    (hlowering :
      (lowerStatements context
        (Surface.Statement.codeDeclarations declarations)).run
          initialState =
        .ok (statements, finalState))
    (member :
      (surfaceType, name) ∈ declarations) :
    ∃ identifier clightType,
      context.identifier name = some identifier ∧
        ofType context surfaceType = .ok clightType ∧
        findLocal? name finalState.locals =
          some {
            sourceName := name
            identifier := identifier
            type := clightType
            kind := .variable
          } := by
  obtain ⟨_, afterState, _, rest, restStatements, hhead, htail⟩ :=
    lowerStatements_member_split hlowering (List.mem_map.2 ⟨(surfaceType, name), member, rfl⟩)
  obtain ⟨identifier, clightType, identifierResolution, typeTranslation,
      resolved⟩ :=
    lower_declaration_without_initializer_resolves_generated hhead
  exact ⟨identifier, clightType, identifierResolution, typeTranslation,
    lowerStatements_preservesLocal context rest afterState restStatements
      finalState name _ htail resolved⟩

/--
Every member of a successfully lowered declaration prefix occurs
as its exact checked pair in the resulting Clight automatic-variable list.
-/
theorem lower_codeDeclarations_member_variable
    {context : Context}
    {declarations : List (Surface.CType × String)}
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {initialState finalState : State}
    {statements : List Clight.Statement}
    (hlowering :
      (lowerStatements context
        (Surface.Statement.codeDeclarations declarations)).run
          initialState =
        .ok (statements, finalState))
    (member :
      (surfaceType, name) ∈ declarations)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context surfaceType = .ok clightType) :
    (identifier, clightType) ∈ finalState.variables := by
  exact lowerStatements_uninitialized_declaration_member_variable
    hlowering (List.mem_map.2 ⟨(surfaceType, name), member, rfl⟩) hidentifier htype

/--
Decompose successful checked lowering of a Surface assignment into the exact
l-value lowering, right-hand expression lowering, intermediate state, and
generated Clight statement.
-/
theorem lower_assignment_success
    {context : Context}
    {initialState finalState : State}
    {surfaceLeft surfaceRight : Surface.Expr}
    {statement : Clight.Statement}
    (hlowering :
      (lowerStatement context
        (.assign surfaceLeft surfaceRight)).run initialState =
          .ok (statement, finalState)) :
    ∃ leftSetup clightLeft leftState loweredRight,
      (lowerLValue context surfaceLeft).run initialState =
          .ok ((leftSetup, clightLeft), leftState) ∧
        (lowerExpr context surfaceRight).run leftState =
          .ok (loweredRight, finalState) ∧
        statement =
          Clight.Statement.makeSeq
            (leftSetup ++ loweredRight.setup ++
              [assignLValue clightLeft loweredRight.value]) := by
  lowering_cases hlowering [lowerStatement] with ⟨left, leftState⟩ ⟨loweredRight, rightState⟩
  obtain ⟨rfl, rfl⟩ := hlowering
  exact ⟨left.1, left.2, leftState, loweredRight, hleft, hloweredRight, rfl⟩

/--
Decompose successful lowering of an assignment to a local destination. The
local lookup is the exact one used by the lowerer, so only the right-hand
expression can change lowering state or contribute setup statements.
-/
theorem lower_local_assignment_success
    {context : Context}
    {initialState finalState : State}
    {name : String}
    {surfaceType : Surface.CType}
    {surfaceRight : Surface.Expr}
    {statement : Clight.Statement}
    (hlowering :
      (lowerStatement context
        (.assign (.local name surfaceType) surfaceRight)).run initialState =
          .ok (statement, finalState)) :
    ∃ binding loweredRight,
      findLocal? name initialState.locals = some binding ∧
        (lowerExpr context surfaceRight).run initialState =
          .ok (loweredRight, finalState) ∧
        statement =
          Clight.Statement.makeSeq
            (loweredRight.setup ++
              [assignLValue
                (match binding.kind with
                | .variable => .variable (localExpr binding)
                | .temporary => .temporary binding.identifier)
                loweredRight.value]) := by
  obtain
    ⟨leftSetup, clightLeft, leftState, loweredRight,
      leftLowering, rightLowering, statement_eq⟩ :=
    lower_assignment_success hlowering
  obtain
    ⟨binding, localResolution, leftSetup_eq, clightLeft_eq,
      leftState_eq⟩ :=
    lower_local_lvalue_success leftLowering
  subst leftSetup
  subst clightLeft
  subst leftState
  exact
    ⟨binding, loweredRight, localResolution, rightLowering,
      by exact statement_eq⟩

/--
Decompose successful lowering of a nonempty expression list into the exact
head expression and tail-list computations.
-/
theorem lowerExprList_cons_success
    {context : Context}
    {initialState finalState : State}
    {surfaceHead : Surface.Expr}
    {surfaceTail : List Surface.Expr}
    {setup : List Clight.Statement}
    {expressions : List Clight.Expr}
    (lowering :
      (lowerExprList context (surfaceHead :: surfaceTail)).run
          initialState =
        .ok ((setup, expressions), finalState)) :
    ∃ loweredHead headState tailSetup tailExpressions,
      (lowerExpr context surfaceHead).run initialState =
          .ok (loweredHead, headState) ∧
        (lowerExprList context surfaceTail).run headState =
          .ok ((tailSetup, tailExpressions), finalState) ∧
        setup = loweredHead.setup ++ tailSetup ∧
        expressions = loweredHead.value :: tailExpressions := by
  lowering_cases lowering [lowerExprList] with ⟨head, headState⟩ ⟨tail, tailState⟩
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := lowering
  exact ⟨head, headState, tail.1, tail.2, hhead, htail, rfl, rfl⟩

/--
Lowering of a Surface assignment when neither l-value nor r-value
requires extracted setup statements.
-/
theorem lower_assignment_no_setup
    (context : Context)
    (initialState leftState finalState : State)
    (surfaceLeft surfaceRight : Surface.Expr)
    (clightLeft : LValue)
    (clightRight : Clight.Expr)
    (hleft :
      (lowerLValue context surfaceLeft).run initialState =
        .ok (([], clightLeft), leftState))
    (hright :
      (lowerExpr context surfaceRight).run leftState =
        .ok
          ({ setup := [], value := clightRight },
            finalState)) :
    (lowerStatement context
      (.assign surfaceLeft surfaceRight)).run initialState =
      .ok
        (.sequence .skip
          (assignLValue clightLeft clightRight),
          finalState) := by
  rw [lowerStatement, StateT.run_bind, hleft]
  change
    (do
      let right' ← lowerExpr context surfaceRight
      pure <| Clight.Statement.makeSeq
        ([] ++ right'.setup ++
          [assignLValue clightLeft right'.value])).run leftState = _
  rw [StateT.run_bind, hright]
  rfl

/--
Decompose successful lowering of a non-void call into the exact function,
argument-list, result-type, and temporary-allocation computations.
-/
theorem lower_call_success
    {context : Context}
    {initialState finalState : State}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {surfaceResult : Surface.CType}
    {lowered : LoweredExpr}
    (nonvoid : surfaceResult ≠ .void)
    (lowering :
      (lowerExpr context
        (.call surfaceFunction surfaceArguments surfaceResult)).run
          initialState =
        .ok (lowered, finalState)) :
    ∃ loweredFunction functionState
        argumentSetup clightArguments argumentState
        clightResult result,
      (lowerExpr context surfaceFunction).run initialState =
          .ok (loweredFunction, functionState) ∧
        (lowerExprList context surfaceArguments).run functionState =
          .ok ((argumentSetup, clightArguments), argumentState) ∧
        ofType context surfaceResult = .ok clightResult ∧
        (freshTemporary context clightResult).run argumentState =
          .ok (result, finalState) ∧
        lowered = {
          setup :=
            loweredFunction.setup ++ argumentSetup ++
              [.call (some result) loweredFunction.value clightArguments]
          value := .tempVariable result clightResult
        } := by
  cases surfaceResult <;> try contradiction
  all_goals
    lowering_cases lowering [lowerExpr] with ⟨function, functionState⟩ ⟨arguments, argumentState⟩
      clightResult ⟨result, resultState⟩
    obtain ⟨rfl, rfl⟩ := lowering
    exact ⟨function, functionState, arguments.1, arguments.2, argumentState, clightResult, result,
      hfunction, harguments, hclightResult, hresult, rfl⟩

/--
Lowering of a non-void Surface call when its function and arguments do
not themselves require extracted setup statements.
-/
theorem lower_call_no_setup
    (context : Context)
    (initialState functionState argumentState finalState : State)
    (surfaceFunction : Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (surfaceResult : Surface.CType)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (clightResult : Clight.CType)
    (result : Clight.Ident)
    (hnonvoid : surfaceResult ≠ .void)
    (hfunction :
      (lowerExpr context surfaceFunction).run initialState =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (harguments :
      (lowerExprList context surfaceArguments).run functionState =
        .ok (([], clightArguments), argumentState))
    (hresult :
      ofType context surfaceResult = .ok clightResult)
    (hfresh :
      (freshTemporary context clightResult).run argumentState =
        .ok (result, finalState)) :
    (lowerExpr context
      (.call surfaceFunction surfaceArguments surfaceResult)).run
        initialState =
      .ok
        ({ setup :=
            [.call (some result) clightFunction clightArguments]
           value := .tempVariable result clightResult },
          finalState) := by
  cases surfaceResult <;> try contradiction
  all_goals
    rw [lowerExpr, StateT.run_bind, hfunction]
    change
      (do
        let loweredArguments ←
          lowerExprList context surfaceArguments
        let resultType ← ofType context _
        let fresh ← freshTemporary context resultType
        pure ({
          setup :=
            [] ++ loweredArguments.1 ++
              [Clight.Statement.call (some fresh) clightFunction
                loweredArguments.2]
          value := .tempVariable fresh resultType
        } : LoweredExpr)).run functionState = _
    rw [StateT.run_bind, harguments]
    simp only [hresult]
    change
      ((fun fresh : Clight.Ident × State =>
          (({
              setup :=
                [Clight.Statement.call (some fresh.1)
                  clightFunction clightArguments]
              value := .tempVariable fresh.1 clightResult
            } : LoweredExpr),
            fresh.2)) <$>
        (freshTemporary context clightResult).run argumentState) = _
    rw [hfresh]
    rfl
  all_goals exact hnonvoid

/--
Checked lowering of a call-valued assignment. CompCert's expression
simplification shape is a call into a fresh temporary followed by the final
l-value store.
-/
theorem lower_assignment_call_no_setup
    (context : Context)
    (initialState leftState functionState argumentState finalState : State)
    (surfaceLeft surfaceFunction : Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (surfaceResult : Surface.CType)
    (clightLeft : LValue)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (clightResult : Clight.CType)
    (result : Clight.Ident)
    (hnonvoid : surfaceResult ≠ .void)
    (hleft :
      (lowerLValue context surfaceLeft).run initialState =
        .ok (([], clightLeft), leftState))
    (hfunction :
      (lowerExpr context surfaceFunction).run leftState =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (harguments :
      (lowerExprList context surfaceArguments).run functionState =
        .ok (([], clightArguments), argumentState))
    (hresult :
      ofType context surfaceResult = .ok clightResult)
    (hfresh :
      (freshTemporary context clightResult).run argumentState =
        .ok (result, finalState)) :
    (lowerStatement context
      (.assign surfaceLeft
        (.call surfaceFunction surfaceArguments surfaceResult))).run
        initialState =
      .ok
        (.sequence
          (.sequence .skip
            (.call (some result) clightFunction clightArguments))
          (assignLValue clightLeft
            (.tempVariable result clightResult)),
          finalState) := by
  rw [lowerStatement, StateT.run_bind, hleft]
  change
    (do
      let right' ← lowerExpr context
        (.call surfaceFunction surfaceArguments surfaceResult)
      pure <| Clight.Statement.makeSeq
        ([] ++ right'.setup ++
          [assignLValue clightLeft right'.value])).run leftState = _
  rw [StateT.run_bind,
    lower_call_no_setup context leftState functionState
      argumentState finalState surfaceFunction surfaceArguments
      surfaceResult clightFunction clightArguments clightResult result
      hnonvoid hfunction harguments hresult hfresh]
  rfl

/--
Checked lowering of an automatic variable declaration initialized by a
non-void call. The declaration inserts its stack binding before lowering the
call, whose fresh result temporary is then stored into that binding.
-/
theorem lower_declaration_call_no_setup
    (context : Context)
    (initialState identifierState addedState
      functionState argumentState finalState : State)
    (surfaceType completeType : Surface.CType)
    (declarationName : String)
    (surfaceFunction : Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (surfaceResult : Surface.CType)
    (declarationType' : Clight.CType)
    (identifier : Clight.Ident)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (clightResult : Clight.CType)
    (result : Clight.Ident)
    (hnonvoid : surfaceResult ≠ .void)
    (hdeclarationType :
      declarationType context surfaceType
          (some
            (.expression
              (.call surfaceFunction surfaceArguments surfaceResult))) =
        .ok (completeType, declarationType', .variable))
    (hidentifier :
      (resolveIdentifier context declarationName).run initialState =
        .ok (identifier, identifierState))
    (hadd :
      (addDeclaredLocal {
        sourceName := declarationName
        identifier := identifier
        type := declarationType'
        kind := .variable
      }).run identifierState =
        .ok ((), addedState))
    (hfunction :
      (lowerExpr context surfaceFunction).run addedState =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (harguments :
      (lowerExprList context surfaceArguments).run functionState =
        .ok (([], clightArguments), argumentState))
    (hresult :
      ofType context surfaceResult = .ok clightResult)
    (hfresh :
      (freshTemporary context clightResult).run argumentState =
        .ok (result, finalState)) :
    (lowerStatement context
      (.declare .automatic surfaceType declarationName
        (some
          (.expression
            (.call surfaceFunction surfaceArguments surfaceResult))))).run
        initialState =
      .ok
        (.sequence
          (.sequence .skip
            (.call (some result) clightFunction clightArguments))
          (.assign
            (localExpr {
              sourceName := declarationName
              identifier := identifier
              type := declarationType'
              kind := .variable
            })
            (.tempVariable result clightResult)),
          finalState) := by
  change
    resolveIdentifier context declarationName initialState =
      .ok (identifier, identifierState) at hidentifier
  change
    addDeclaredLocal {
      sourceName := declarationName
      identifier := identifier
      type := declarationType'
      kind := .variable
    } identifierState =
      .ok ((), addedState) at hadd
  rw [lowerStatement]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hdeclarationType, Bind.bind, Pure.pure, Except.bind, Except.pure,
    StateT.bind, StateT.lift, StateT.run, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, hidentifier, hadd]
  change
    (lowerInitializer context {
      sourceName := declarationName
      identifier := identifier
      type := declarationType'
      kind := .variable
    } completeType
      (.expression
        (.call surfaceFunction surfaceArguments surfaceResult))).run
        addedState = _
  rw [lowerInitializer, StateT.run_bind,
    lower_call_no_setup context addedState functionState
      argumentState finalState surfaceFunction surfaceArguments
      surfaceResult clightFunction clightArguments clightResult result
      hnonvoid hfunction harguments hresult hfresh]
  rfl

/--
If `initial` lowers from `state` to `loweredInitial` ending in `middleState`, and `remainder` lowers
from `middleState` to `loweredRemainder` ending in `finalState`, then `initial ++ remainder` lowers
from `state` to `loweredInitial ++ loweredRemainder` ending in `finalState`.
-/
theorem lowerStatements_append
    (context : Context)
    (initial remainder : List Surface.Statement)
    (state middleState finalState : State)
    (loweredInitial loweredRemainder : List Clight.Statement)
    (hinitial :
      (lowerStatements context initial).run state =
        .ok (loweredInitial, middleState))
    (hremainder :
      (lowerStatements context remainder).run middleState =
        .ok (loweredRemainder, finalState)) :
    (lowerStatements context (initial ++ remainder)).run state =
      .ok (loweredInitial ++ loweredRemainder, finalState) := by
  simp only [lowerStatements_eq_mapM] at hinitial hremainder ⊢
  exact EmitC.Readiness.mapM_run_append_ok hinitial hremainder

/--
If `statement` lowers from `state` to `loweredStatement` ending in `middleState`, and `statements`
lower from `middleState` to `loweredStatements` ending in `finalState`, then
`statement :: statements` lowers from `state` to `loweredStatement :: loweredStatements` ending in
`finalState`.
-/
theorem lowerStatements_cons
    (context : Context)
    (statement : Surface.Statement)
    (statements : List Surface.Statement)
    (state middleState finalState : State)
    (loweredStatement : Clight.Statement)
    (loweredStatements : List Clight.Statement)
    (hstatement :
      (lowerStatement context statement).run state =
        .ok (loweredStatement, middleState))
    (hstatements :
      (lowerStatements context statements).run middleState =
        .ok (loweredStatements, finalState)) :
    (lowerStatements context (statement :: statements)).run state =
      .ok (loweredStatement :: loweredStatements, finalState) := by
  simp only [lowerStatements_eq_mapM] at hstatements ⊢
  exact EmitC.Readiness.mapM_run_cons_ok hstatement hstatements

/--
Invert successful checked lowering of a singleton source list to recover the
one lowered statement and its exact state transition.
-/
theorem lowerStatements_singleton_success
    {context : Context}
    {initialState finalState : State}
    {surfaceStatement : Surface.Statement}
    {clightStatements : List Clight.Statement}
    (hlowering :
      (lowerStatements context [surfaceStatement]).run initialState =
        .ok (clightStatements, finalState)) :
    ∃ clightStatement,
      (lowerStatement context surfaceStatement).run initialState =
          .ok (clightStatement, finalState) ∧
        clightStatements = [clightStatement] := by
  simp only [lowerStatements_eq_mapM] at hlowering
  exact EmitC.Readiness.mapM_run_singleton_ok_inv hlowering

/--
Invert a successful checked lowering at any source-list split. The witness
state is the exact lowering state between the two source fragments.
-/
theorem lowerStatements_append_success
    {context : Context}
    {initial remainder : List Surface.Statement}
    {state finalState : State}
    {lowered : List Clight.Statement}
    (hlowering :
      (lowerStatements context (initial ++ remainder)).run state =
        .ok (lowered, finalState)) :
    ∃ loweredInitial middleState loweredRemainder,
      (lowerStatements context initial).run state =
          .ok (loweredInitial, middleState) ∧
        (lowerStatements context remainder).run middleState =
          .ok (loweredRemainder, finalState) ∧
        lowered = loweredInitial ++ loweredRemainder := by
  simp only [lowerStatements_eq_mapM] at hlowering ⊢
  exact EmitC.Readiness.mapM_run_append_ok_inv hlowering

end CertiLean.EmitC.ToClight
