/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Stmt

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

namespace LeanCodegen.EmitC.ToClight

open LeanCodegen.EmitC

open LeanCodegen.CompCert.V318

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
  have hdeclarationType :
      declarationType context surfaceType none =
        .ok (surfaceType, clightType, .variable) := by
    unfold declarationType
    split <;> simp_all [ofType] <;> rfl
  simp [lowerStatement, hdeclarationType, resolveIdentifier,
    hidentifier, StateT.run_bind] at hlowering
  change
    ((fun pair => (.skip, pair.2)) <$>
      (addDeclaredLocal _).run initialState) =
        .ok (statement, finalState) at hlowering
  cases hadd : (addDeclaredLocal {
      sourceName := name
      identifier := identifier
      type := clightType
      kind := .variable }).run initialState with
  | error error =>
      rw [hadd] at hlowering
      cases hlowering
  | ok pair =>
      obtain ⟨unitResult, addedState⟩ := pair
      cases unitResult
      rw [hadd] at hlowering
      injection hlowering with output_eq
      have finalState_eq :
          finalState = addedState := by
        simpa using (congrArg Prod.snd output_eq).symm
      rw [finalState_eq]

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
  simp [lowerStatement] at hlowering
  cases hdeclarationType :
      declarationType context surfaceType none with
  | error error =>
      simp only [hdeclarationType, Bind.bind, Except.bind] at hlowering
      cases hlowering
  | ok declaration =>
      obtain ⟨completeType, clightType, kind⟩ := declaration
      simp only [hdeclarationType, Bind.bind, Except.bind] at hlowering
      cases hidentifier :
          (resolveIdentifier context name).run initialState with
      | error error =>
          simp [hidentifier] at hlowering
      | ok result =>
          obtain ⟨identifier, identifierState⟩ := result
          simp only [hidentifier] at hlowering
          obtain ⟨completeType_eq, kind_eq, typeTranslation⟩ :=
            declarationType_none_success hdeclarationType
          subst completeType
          subst kind
          let binding : LocalBinding := {
            sourceName := name
            identifier := identifier
            type := clightType
            kind := .variable
          }
          cases hadd :
              (addDeclaredLocal binding).run identifierState with
          | error error =>
              simp [binding, hadd, Functor.map, Except.map] at hlowering
          | ok result =>
              obtain ⟨⟨⟩, addedState⟩ := result
              simp [binding, hadd, Functor.map, Except.map] at hlowering
              have identifierResolution :=
                (resolveIdentifier_success hidentifier).1
              have resolved := addDeclaredLocal_resolves hadd
              exact
                ⟨identifier, clightType, identifierResolution,
                  typeTranslation, by
                    simpa [binding, hlowering.2] using resolved⟩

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
  let binding : LocalBinding := {
    sourceName := name
    identifier := identifier
    type := clightType
    kind := kind
  }
  simp [lowerStatement, hdeclarationType, resolveIdentifier,
    hidentifier, StateT.run_bind] at hlowering
  simp only [Bind.bind, Except.bind] at hlowering
  cases hadd : (addDeclaredLocal binding).run initialState with
  | error error =>
      rw [hadd] at hlowering
      cases hlowering
  | ok pair =>
      obtain ⟨unitResult, addedState⟩ := pair
      cases unitResult
      rw [hadd] at hlowering
      have resolved := addDeclaredLocal_resolves hadd
      cases initializer with
      | none =>
          change
            Except.ok (.skip, addedState) =
              Except.ok (statement, finalState) at hlowering
          cases hlowering
          simpa [binding] using resolved
      | some initializer =>
          have locals_eq :=
            lowerInitializer_preservesLocals context binding
              completeType initializer addedState statement finalState
              (by simpa [binding] using hlowering)
          rw [locals_eq]
          simpa [binding] using resolved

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
  simp only [lowerStatement] at hlowering
  have hstorage :
      (Surface.StorageClass.automatic !=
          Surface.StorageClass.automatic) =
        false := by decide
  rw [hstorage] at hlowering
  simp only [Bool.false_eq_true, ↓reduceIte] at hlowering
  cases htype :
      declarationType context surfaceType
        (some (.expression value)) with
  | error error =>
      simp only [htype, Bind.bind] at hlowering
      cases hlowering
  | ok declaration =>
      obtain ⟨completeType, clightType, kind⟩ := declaration
      simp only [htype, Bind.bind, Pure.pure, Except.bind,
        Except.pure, StateT.bind, StateT.lift, StateT.run, liftM,
        MonadLiftT.monadLift, MonadLift.monadLift] at hlowering
      cases hidentifier :
          (resolveIdentifier context name).run initialState with
      | error error =>
          change
            resolveIdentifier context name initialState =
              .error error at hidentifier
          simp only [hidentifier] at hlowering
          cases hlowering
      | ok identifierResult =>
          obtain ⟨identifier, identifierState⟩ := identifierResult
          change
            resolveIdentifier context name initialState =
              .ok (identifier, identifierState) at hidentifier
          simp only [hidentifier] at hlowering
          let binding : LocalBinding := {
            sourceName := name
            identifier := identifier
            type := clightType
            kind := kind
          }
          cases hadd :
              (addDeclaredLocal binding).run identifierState with
          | error error =>
              change
                addDeclaredLocal binding identifierState =
                  .error error at hadd
              simp only [binding, hadd] at hlowering
              cases hlowering
          | ok addResult =>
              obtain ⟨unitResult, addedState⟩ := addResult
              cases unitResult
              change
                addDeclaredLocal binding identifierState =
                  .ok ((), addedState) at hadd
              simp only [binding, hadd] at hlowering
              cases hvalue :
                  (lowerExpr context value).run addedState with
              | error error =>
                  change
                    lowerExpr context value addedState =
                      .error error at hvalue
                  simp only [lowerInitializer, Bind.bind, StateT.bind,
                    Except.bind, hvalue] at hlowering
                  cases hlowering
              | ok valueResult =>
                  obtain ⟨loweredValue, valueState⟩ := valueResult
                  change
                    lowerExpr context value addedState =
                      .ok (loweredValue, valueState) at hvalue
                  simp only [lowerInitializer, Bind.bind, StateT.bind,
                    StateT.pure, Pure.pure, Except.bind,
                    Except.pure, hvalue] at hlowering
                  injection hlowering with output_eq
                  have finalState_eq :
                      finalState = valueState := by
                    simpa using (congrArg Prod.snd output_eq).symm
                  subst finalState
                  refine
                    ⟨completeType, clightType, kind, identifier,
                      identifierState, addedState, loweredValue,
                      rfl, rfl, ?_, ?_, ?_⟩
                  · change
                      addDeclaredLocal {
                        sourceName := name
                        identifier := identifier
                        type := clightType
                        kind := kind
                      } identifierState =
                        .ok ((), addedState)
                    simpa [binding] using hadd
                  · change
                      lowerExpr context value addedState =
                        .ok (loweredValue, valueState)
                    exact hvalue
                  · exact (congrArg Prod.fst output_eq).symm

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
  simp [lowerStatement] at hlowering
  cases htype :
      declarationType context surfaceType none with
  | error error =>
      simp only [htype, Bind.bind, Except.bind] at hlowering
      cases hlowering
  | ok declaration =>
      obtain ⟨completeType, clightType, kind⟩ := declaration
      simp only [htype, Bind.bind, Except.bind] at hlowering
      cases hidentifier :
          (resolveIdentifier context declarationName).run initialState with
      | error error =>
          simp [hidentifier] at hlowering
      | ok result =>
          obtain ⟨identifier, identifierState⟩ := result
          simp only [hidentifier] at hlowering
          have identifierState_eq :
              identifierState = initialState :=
            (resolveIdentifier_success hidentifier).2
          let binding : LocalBinding := {
            sourceName := declarationName
            identifier := identifier
            type := clightType
            kind := kind
          }
          cases hadd :
              (addDeclaredLocal binding).run identifierState with
          | error error =>
              simp [binding, hadd, Functor.map, Except.map] at hlowering
          | ok result =>
              obtain ⟨⟨⟩, addedState⟩ := result
              simp [binding, hadd, Functor.map, Except.map] at hlowering
              have preserved :
                  findLocal? name addedState.locals = some existing :=
                addDeclaredLocal_preserves_local hadd
                  (identifierState_eq ▸ resolved)
              simpa [hlowering.2] using preserved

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
  induction statements generalizing
      initialState finalState clightStatements with
  | nil =>
      simp at member
  | cons headStatement statements inductionHypothesis =>
      cases hhead :
          (lowerStatement context headStatement).run initialState with
      | error error =>
          rw [lowerStatements, StateT.run_bind, hhead] at hlowering
          cases hlowering
      | ok result =>
          obtain ⟨head, middleState⟩ := result
          rw [lowerStatements, StateT.run_bind, hhead] at hlowering
          change
            (do
              let tail ← lowerStatements context statements
              pure (head :: tail)).run middleState =
                .ok (clightStatements, finalState) at hlowering
          cases htail :
              (lowerStatements context statements).run middleState with
          | error error =>
              rw [StateT.run_bind, htail] at hlowering
              cases hlowering
          | ok result =>
              obtain ⟨tail, tailState⟩ := result
              rw [StateT.run_bind, htail] at hlowering
              cases hlowering
              simp only [List.mem_cons] at member
              rcases member with member | member
              · subst headStatement
                exact ⟨initialState, middleState, head, statements, tail,
                  hhead, htail⟩
              · exact inductionHypothesis htail member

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
  simp only [lowerStatement] at hlowering
  cases hleft :
      (lowerLValue context surfaceLeft).run initialState with
  | error error =>
      rw [StateT.run_bind, hleft] at hlowering
      cases hlowering
  | ok leftResult =>
      obtain ⟨⟨leftSetup, clightLeft⟩, leftState⟩ := leftResult
      rw [StateT.run_bind, hleft] at hlowering
      change
        (do
          let right' ← lowerExpr context surfaceRight
          pure <| Clight.Statement.makeSeq
            (leftSetup ++ right'.setup ++
              [assignLValue clightLeft right'.value])).run leftState =
            .ok (statement, finalState)
        at hlowering
      cases hright :
          (lowerExpr context surfaceRight).run leftState with
      | error error =>
          rw [StateT.run_bind, hright] at hlowering
          cases hlowering
      | ok rightResult =>
          obtain ⟨loweredRight, rightState⟩ := rightResult
          rw [StateT.run_bind, hright] at hlowering
          injection hlowering with output_eq
          have finalState_eq :
              finalState = rightState := by
            simpa using (congrArg Prod.snd output_eq).symm
          subst finalState
          refine
            ⟨leftSetup, clightLeft, leftState, loweredRight,
              rfl, hright, ?_⟩
          simpa using (congrArg Prod.fst output_eq).symm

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
  cases headLowering :
      (lowerExpr context surfaceHead).run initialState with
  | error error =>
      rw [lowerExprList, StateT.run_bind, headLowering] at lowering
      cases lowering
  | ok headResult =>
      obtain ⟨loweredHead, headState⟩ := headResult
      rw [lowerExprList, StateT.run_bind, headLowering] at lowering
      change
        (do
          let tail ← lowerExprList context surfaceTail
          pure
            (loweredHead.setup ++ tail.1,
              loweredHead.value :: tail.2)).run headState =
          .ok ((setup, expressions), finalState)
        at lowering
      cases tailLowering :
          (lowerExprList context surfaceTail).run headState with
      | error error =>
          rw [StateT.run_bind, tailLowering] at lowering
          cases lowering
      | ok tailResult =>
          obtain ⟨⟨tailSetup, tailExpressions⟩, tailState⟩ := tailResult
          rw [StateT.run_bind, tailLowering] at lowering
          injection lowering with outputShape
          have setupShape :
              setup = loweredHead.setup ++ tailSetup := by
            simpa using
              congrArg (fun result => result.1.1) outputShape.symm
          have expressionsShape :
              expressions = loweredHead.value :: tailExpressions := by
            simpa using
              congrArg (fun result => result.1.2) outputShape.symm
          have finalStateShape :
              finalState = tailState := by
            simpa using congrArg Prod.snd outputShape.symm
          subst finalState
          exact
            ⟨loweredHead, headState, tailSetup, tailExpressions,
              rfl, tailLowering, setupShape, expressionsShape⟩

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
    rw [lowerExpr] at lowering
    cases functionLowering :
        (lowerExpr context surfaceFunction).run initialState with
    | error error =>
        rw [StateT.run_bind, functionLowering] at lowering
        cases lowering
    | ok functionResult =>
        obtain ⟨loweredFunction, functionState⟩ := functionResult
        rw [StateT.run_bind, functionLowering] at lowering
        change
          (do
            let loweredArguments ←
              lowerExprList context surfaceArguments
            let resultType ← ofType context _
            let fresh ← freshTemporary context resultType
            pure ({
              setup :=
                loweredFunction.setup ++ loweredArguments.1 ++
                  [Clight.Statement.call (some fresh)
                    loweredFunction.value loweredArguments.2]
              value := .tempVariable fresh resultType
            } : LoweredExpr)).run functionState =
              .ok (lowered, finalState)
          at lowering
        cases argumentLowering :
            (lowerExprList context surfaceArguments).run functionState with
        | error error =>
            rw [StateT.run_bind, argumentLowering] at lowering
            cases lowering
        | ok argumentResult =>
            obtain
              ⟨⟨argumentSetup, clightArguments⟩, argumentState⟩ :=
              argumentResult
            rw [StateT.run_bind, argumentLowering] at lowering
            cases resultTypeLowering : ofType context _ with
            | error error =>
                simp only [resultTypeLowering] at lowering
                change
                  (Except.error error :
                    Except Error (LoweredExpr × State)) =
                    .ok (lowered, finalState)
                  at lowering
                cases lowering
            | ok clightResult =>
                simp only [resultTypeLowering] at lowering
                change
                  ((fun fresh : Clight.Ident × State =>
                      (({
                          setup :=
                            loweredFunction.setup ++ argumentSetup ++
                              [Clight.Statement.call (some fresh.1)
                                loweredFunction.value clightArguments]
                          value :=
                            .tempVariable fresh.1 clightResult
                        } : LoweredExpr),
                        fresh.2)) <$>
                    (freshTemporary context clightResult).run
                      argumentState) =
                    .ok (lowered, finalState)
                  at lowering
                cases freshLowering :
                    (freshTemporary context clightResult).run
                      argumentState with
                | error error =>
                    rw [freshLowering] at lowering
                    cases lowering
                | ok freshResult =>
                    obtain ⟨result, temporaryState⟩ := freshResult
                    rw [freshLowering] at lowering
                    injection lowering with outputShape
                    have loweredShape :
                        lowered = {
                          setup :=
                            loweredFunction.setup ++ argumentSetup ++
                              [Clight.Statement.call (some result)
                                loweredFunction.value clightArguments]
                          value := .tempVariable result clightResult
                        } := by
                      simpa using
                        congrArg Prod.fst outputShape.symm
                    have finalStateShape :
                        finalState = temporaryState := by
                      simpa using congrArg Prod.snd outputShape.symm
                    subst finalState
                    exact
                      ⟨loweredFunction, functionState, argumentSetup,
                        clightArguments, argumentState, clightResult,
                        result, rfl, argumentLowering,
                        rfl, freshLowering, loweredShape⟩
  all_goals exact nonvoid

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
  induction initial generalizing state loweredInitial middleState with
  | nil =>
      simp [lowerStatements] at hinitial
      cases hinitial
      simpa using hremainder
  | cons statement statements inductionHypothesis =>
      cases hstatement :
          (lowerStatement context statement).run state with
      | error error =>
          have hfailure :
              (lowerStatements context
                (statement :: statements)).run state =
                .error error := by
            rw [lowerStatements, StateT.run_bind, hstatement]
            rfl
          rw [hfailure] at hinitial
          exact nomatch hinitial
      | ok result =>
          obtain ⟨loweredStatement, statementState⟩ := result
          cases htail :
              (lowerStatements context statements).run statementState with
          | error error =>
              have hfailure :
                  (lowerStatements context
                    (statement :: statements)).run state =
                    .error error := by
                rw [lowerStatements, StateT.run_bind, hstatement]
                change
                  (do
                    let tail ← lowerStatements context statements
                    pure (loweredStatement :: tail)).run
                      statementState = _
                rw [StateT.run_bind, htail]
                rfl
              rw [hfailure] at hinitial
              exact nomatch hinitial
          | ok result =>
              obtain ⟨loweredStatements, tailState⟩ := result
              have hsuccess :
                  (lowerStatements context
                    (statement :: statements)).run state =
                    .ok
                      (loweredStatement :: loweredStatements,
                        tailState) := by
                rw [lowerStatements, StateT.run_bind, hstatement]
                change
                  (do
                    let tail ← lowerStatements context statements
                    pure (loweredStatement :: tail)).run
                      statementState = _
                rw [StateT.run_bind, htail]
                rfl
              have hequality := hsuccess.symm.trans hinitial
              injection hequality with hpair
              injection hpair with hlowered hstate
              subst loweredInitial
              subst middleState
              have happend :=
                inductionHypothesis statementState tailState
                  loweredStatements htail hremainder
              rw [List.cons_append]
              rw [lowerStatements.eq_2, StateT.run_bind, hstatement]
              change
                (do
                  let tail ←
                    lowerStatements context (statements ++ remainder)
                  pure (loweredStatement :: tail)).run
                    statementState = _
              rw [StateT.run_bind, happend]
              rfl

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
  rw [lowerStatements.eq_2, StateT.run_bind, hstatement]
  change
    (do
      let tail ← lowerStatements context statements
      pure (loweredStatement :: tail)).run middleState = _
  rw [StateT.run_bind, hstatements]
  rfl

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
  cases hstatement :
      (lowerStatement context surfaceStatement).run initialState with
  | error error =>
      rw [lowerStatements, StateT.run_bind, hstatement] at hlowering
      cases hlowering
  | ok result =>
      obtain ⟨clightStatement, statementState⟩ := result
      rw [lowerStatements, StateT.run_bind, hstatement] at hlowering
      change
        (do
          let tail ← lowerStatements context []
          pure (clightStatement :: tail)).run statementState =
            .ok (clightStatements, finalState) at hlowering
      rw [StateT.run_bind, lowerStatements] at hlowering
      injection hlowering with output_eq
      have statements_eq :
          clightStatements = [clightStatement] := by
        simpa using (congrArg Prod.fst output_eq).symm
      have finalState_eq :
          finalState = statementState := by
        simpa using (congrArg Prod.snd output_eq).symm
      subst finalState
      exact ⟨clightStatement, rfl, statements_eq⟩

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
  induction initial generalizing state finalState lowered with
  | nil =>
      exact
        ⟨[], state, lowered, by
            rw [lowerStatements]
            rfl,
          by simpa using hlowering, by simp⟩
  | cons statement statements inductionHypothesis =>
      simp only [List.cons_append] at hlowering
      cases hstatement :
          (lowerStatement context statement).run state with
      | error error =>
          rw [lowerStatements, StateT.run_bind, hstatement] at hlowering
          cases hlowering
      | ok statementResult =>
          obtain ⟨loweredStatement, statementState⟩ :=
            statementResult
          rw [lowerStatements, StateT.run_bind, hstatement] at hlowering
          change
            (do
              let tail ←
                lowerStatements context (statements ++ remainder)
              pure (loweredStatement :: tail)).run statementState =
                .ok (lowered, finalState) at hlowering
          cases htail :
              (lowerStatements context
                (statements ++ remainder)).run statementState with
          | error error =>
              rw [StateT.run_bind, htail] at hlowering
              cases hlowering
          | ok tailResult =>
              obtain ⟨loweredTail, tailState⟩ := tailResult
              rw [StateT.run_bind, htail] at hlowering
              injection hlowering with output_eq
              have lowered_eq :
                  lowered = loweredStatement :: loweredTail := by
                simpa using (congrArg Prod.fst output_eq).symm
              have finalState_eq :
                  finalState = tailState := by
                simpa using (congrArg Prod.snd output_eq).symm
              subst lowered
              subst finalState
              obtain
                ⟨loweredInitial, middleState, loweredRemainder,
                  hinitial, hremainder, tail_eq⟩ :=
                inductionHypothesis htail
              refine
                ⟨loweredStatement :: loweredInitial, middleState,
                  loweredRemainder, ?_, hremainder, ?_⟩
              · exact
                  lowerStatements_cons context statement statements
                    state statementState middleState loweredStatement
                    loweredInitial hstatement hinitial
              · simp [tail_eq]

end LeanCodegen.EmitC.ToClight
