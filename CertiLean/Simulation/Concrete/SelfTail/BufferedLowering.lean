/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.SelfTail.BufferedAssigned
import CertiLean.ToClight.Decl

/-!
# Buffered self tail calls: the temporaries in the checked lowering

The checked lowering of the block `{ declarations; copies }` of a buffered self tail call gives,
for every changed parameter, the two facts about its temporary `_tmp_<index>` that the
assignments need, for every program:

* `filterMapM_ok_mem`: the outputs of a successful `filterMapM` in `Except` are exactly the
  retained outputs of its inputs;
* `ConstructorCorrespondence.emitTailDeclaration_some`: an emitted declaration is the
  declaration of `_tmp_<index>` at the parameter's type, initialized to the argument;
* `ToClight.declarationType_expression_type`: an expression-initialized declaration has the
  Clight type of its declared type;
* `ToClight.lower_declaration_expression_locals`: lowering such a declaration needs its name
  unbound and pushes one binding;
* `ToClight.lowerStatements_expressionDeclarations_fresh`: in a lowered list that starts with
  such declarations, every declared name is unbound in the initial local stack;
* `ToClight.lowerStatements_expressionDeclaration_member_variable`: such a declaration occurs in
  the automatic variables after the list;
* `ToClight.lower_block_inversion`: a lowered block lowers its body from the same state;
* `ToClight.lowerStatements_bufferedBlock_temporaries`: the temporary of every changed entry is
  unbound before the block and listed among the automatic variables after the statements.
-/

namespace CertiLean.EmitC

open CertiLean.CompCert.V318

/--
The outputs of a successful `filterMapM` in `Except` are exactly the outputs `some output` of
its inputs.
-/
theorem filterMapM_ok_mem {ε α β : Type} {emit : α → Except ε (Option β)} :
    ∀ {inputs : List α} {outputs : List β},
      inputs.filterMapM emit = .ok outputs →
        ∀ output, output ∈ outputs ↔ ∃ input ∈ inputs, emit input = .ok (some output)
  | [], outputs, emitted, output => by
      simp only [List.filterMapM_nil] at emitted
      injection emitted with outputs_eq
      subst outputs_eq
      simp
  | input :: inputs, outputs, emitted, output => by
      cases hhead : emit input with
      | error error =>
          simp only [List.filterMapM_cons, hhead] at emitted
          cases emitted
      | ok optionalOutput =>
          cases optionalOutput with
          | none =>
              have htail : inputs.filterMapM emit = .ok outputs := by
                simpa only [List.filterMapM_cons, hhead, Bind.bind, Except.bind, Pure.pure,
                  Except.pure] using emitted
              rw [filterMapM_ok_mem htail output]
              constructor
              · rintro ⟨other, member, emittedOther⟩
                exact ⟨other, List.mem_cons_of_mem _ member, emittedOther⟩
              · rintro ⟨other, member, emittedOther⟩
                rcases List.mem_cons.mp member with rfl | member
                · rw [hhead] at emittedOther
                  cases emittedOther
                · exact ⟨other, member, emittedOther⟩
          | some head =>
              cases htail : inputs.filterMapM emit with
              | error error =>
                  simp only [List.filterMapM_cons, hhead, htail] at emitted
                  cases emitted
              | ok tail =>
                  simp only [List.filterMapM_cons, hhead, htail] at emitted
                  injection emitted with outputs_eq
                  subst outputs_eq
                  rw [List.mem_cons, filterMapM_ok_mem htail output]
                  constructor
                  · rintro (rfl | ⟨other, member, emittedOther⟩)
                    · exact ⟨input, List.mem_cons_self, hhead⟩
                    · exact ⟨other, List.mem_cons_of_mem _ member, emittedOther⟩
                  · rintro ⟨other, member, emittedOther⟩
                    rcases List.mem_cons.mp member with rfl | member
                    · rw [hhead] at emittedOther
                      injection emittedOther with same
                      injection same with same
                      exact Or.inl same.symm
                    · exact Or.inr ⟨other, member, emittedOther⟩

namespace ConstructorCorrespondence

/--
An emitted declaration of a buffered self tail call is the declaration of `_tmp_<index>` at the
translated parameter type, initialized to the emitted argument, for a changed parameter.
-/
theorem emitTailDeclaration_some {entry : IndexedTailCallTriple} {statement : Surface.Statement}
    (emitted : emitTailDeclaration entry = .ok (some statement)) :
    Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false ∧
      ∃ surfaceType, Direct.ofImpureType entry.1.1.1.type = .ok surfaceType ∧
        statement =
          .declare .automatic surfaceType ("_tmp_" ++ toString entry.2)
            (some (.expression entry.1.2)) := by
  obtain ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩ := entry
  cases hsame : Direct.parameterEqualsArgument parameter argument with
  | true =>
      rw [emitTailDeclaration_same hsame] at emitted
      cases emitted
  | false =>
      cases htype : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [emitTailDeclaration, hsame, Bool.false_eq_true, ↓reduceIte, htype,
            Bind.bind, Except.bind] at emitted
          cases emitted
      | ok surfaceType =>
          rw [emitTailDeclaration_changed hsame htype] at emitted
          injection emitted with same
          injection same with same
          exact ⟨rfl, surfaceType, rfl, same.symm⟩

end ConstructorCorrespondence

end CertiLean.EmitC

namespace CertiLean.EmitC.ToClight

open CertiLean.EmitC
open CertiLean.CompCert.V318

/-- A successful declaration type of an expression-initialized declaration has the Clight type
`ofType` of the declared type. -/
theorem declarationType_expression_type {context : Context} {surfaceType : Surface.CType}
    {value : Surface.Expr} {completeType : Surface.CType} {clightType : Clight.CType}
    {kind : LocalKind}
    (htype :
      declarationType context surfaceType (some (.expression value)) =
        .ok (completeType, clightType, kind)) :
    ofType context surfaceType = .ok clightType := by
  cases surfaceType with
  | array element length =>
      cases length <;>
        cases hof : ofType context (.array element _) <;>
        simp_all [declarationType, Bind.bind, Except.bind, Pure.pure, Except.pure, throw,
          throwThe, MonadExcept.throw, MonadExceptOf.throw]
  | _ =>
      cases hof : ofType context _ <;>
        simp_all [declarationType, Bind.bind, Except.bind, Pure.pure, Except.pure]

/--
Lowering an expression-initialized automatic declaration of `name` needs `name` unbound in the
initial local stack and pushes one binding of `name` onto it.
-/
theorem lower_declaration_expression_locals {context : Context}
    {initialState finalState : State} {surfaceType : Surface.CType} {name : String}
    {value : Surface.Expr} {statement : Clight.Statement}
    (hlowering :
      (lowerStatement context
          (.declare .automatic surfaceType name (some (.expression value)))).run
          initialState =
        .ok (statement, finalState)) :
    findLocal? name initialState.locals = none ∧
      ∃ binding : LocalBinding,
        binding.sourceName = name ∧ finalState.locals = binding :: initialState.locals := by
  obtain ⟨_, clightType, kind, identifier, identifierState, addedState, _, _,
      identifierLowering, addLowering, valueLowering, _⟩ :=
    lower_declaration_expression_decompose hlowering
  have identifierLocals :=
    resolveIdentifier_preservesLocals context name _ _ _ identifierLowering
  have added := addDeclaredLocal_success addLowering
  have valueLocals := lowerExpr_preservesLocals context value _ _ _ valueLowering
  refine
    ⟨?_, { sourceName := name, identifier := identifier, type := clightType, kind := kind },
      rfl, ?_⟩
  · rw [← identifierLocals]
    exact added.1
  · rw [valueLocals, added.2, identifierLocals]

/--
In a successfully lowered list whose first statements `declarations` are expression-initialized
automatic declarations, the name of every one of them is unbound in the initial local stack.
-/
theorem lowerStatements_expressionDeclarations_fresh {context : Context} :
    ∀ {declarations rest : List Surface.Statement} {initialState finalState : State}
      {clightStatements : List Clight.Statement},
      (∀ statement ∈ declarations,
        ∃ surfaceType name value,
          statement = .declare .automatic surfaceType name (some (.expression value))) →
      (lowerStatements context (declarations ++ rest)).run initialState =
        .ok (clightStatements, finalState) →
      ∀ {surfaceType : Surface.CType} {name : String} {value : Surface.Expr},
        .declare .automatic surfaceType name (some (.expression value)) ∈ declarations →
          findLocal? name initialState.locals = none
  | [], _, _, _, _, _, _, _, _, _, member => by simp at member
  | head :: declarations, rest, initialState, finalState, clightStatements, shapes, hlowering,
      surfaceType, name, value, member => by
      obtain ⟨headType, headName, headValue, rfl⟩ := shapes head List.mem_cons_self
      cases hhead :
          (lowerStatement context
              (.declare .automatic headType headName (some (.expression headValue)))).run
            initialState with
      | error error =>
          rw [List.cons_append, lowerStatements, StateT.run_bind, hhead] at hlowering
          cases hlowering
      | ok result =>
          obtain ⟨headStatement, middleState⟩ := result
          rw [List.cons_append, lowerStatements, StateT.run_bind, hhead] at hlowering
          change
            (do
              let tail ← lowerStatements context (declarations ++ rest)
              pure (headStatement :: tail)).run middleState =
                .ok (clightStatements, finalState) at hlowering
          obtain ⟨headFresh, binding, binding_name, middleLocals⟩ :=
            lower_declaration_expression_locals hhead
          cases htail : (lowerStatements context (declarations ++ rest)).run middleState with
          | error error =>
              rw [StateT.run_bind, htail] at hlowering
              cases hlowering
          | ok tailResult =>
              rcases List.mem_cons.mp member with same | member
              · cases same
                exact headFresh
              · have tailFresh :=
                  lowerStatements_expressionDeclarations_fresh
                    (fun statement member => shapes statement (List.mem_cons_of_mem _ member))
                    htail member
                rw [middleLocals] at tailFresh
                simp only [findLocal?] at tailFresh
                split at tailFresh
                · cases tailFresh
                · exact tailFresh

/--
An expression-initialized automatic declaration occurring directly in a successfully lowered
statement list occurs as its checked identifier and Clight type in the automatic variables
after the list.
-/
theorem lowerStatements_expressionDeclaration_member_variable {context : Context}
    {statements : List Surface.Statement} {surfaceType : Surface.CType} {name : String}
    {value : Surface.Expr} {identifier : Clight.Ident} {clightType : Clight.CType}
    {initialState finalState : State} {clightStatements : List Clight.Statement}
    (hlowering :
      (lowerStatements context statements).run initialState =
        .ok (clightStatements, finalState))
    (member : .declare .automatic surfaceType name (some (.expression value)) ∈ statements)
    (hidentifier : context.identifier name = some identifier)
    (htype : ofType context surfaceType = .ok clightType) :
    (identifier, clightType) ∈ finalState.variables := by
  obtain ⟨_, afterState, _, rest, restStatements, hhead, htail⟩ :=
    lowerStatements_member_split hlowering member
  obtain ⟨completeType, declaredType, kind, _, _, _, _, hdeclarationType, _⟩ :=
    lower_declaration_expression_decompose hhead
  have declared_eq : declaredType = clightType := by
    have translated := declarationType_expression_type hdeclarationType
    rw [htype] at translated
    exact (Except.ok.inj translated).symm
  subst declared_eq
  have kind_eq : kind = .variable :=
    declarationType_kind_variable context surfaceType completeType _ declaredType kind
      hdeclarationType
  subst kind_eq
  apply lowerStatements_preservesVariable context rest afterState restStatements finalState
    (identifier, declaredType) htail
  rw [lower_declaration_expression_variables_eq hdeclarationType hidentifier hhead]
  exact mem_addVariable.mpr (Or.inl rfl)

/-- A successfully lowered block lowers its body from the same state and then restores the
local stack. -/
theorem lower_block_inversion {context : Context} {initialState finalState : State}
    {surfaceBody : List Surface.Statement} {statement : Clight.Statement}
    (hlowering :
      (lowerStatement context (.block surfaceBody)).run initialState =
        .ok (statement, finalState)) :
    ∃ clightBody bodyState,
      (lowerStatements context surfaceBody).run initialState = .ok (clightBody, bodyState) ∧
        finalState = { bodyState with locals := initialState.locals } := by
  cases hbody : (lowerStatements context surfaceBody).run initialState with
  | error error =>
      change lowerStatements context surfaceBody initialState = .error error at hbody
      simp [lowerStatement, getThe, MonadState.get, MonadStateOf.get, modify,
        MonadState.modifyGet, MonadStateOf.modifyGet, StateT.get, StateT.run, StateT.bind,
        Bind.bind, Pure.pure, Except.bind, Except.pure, hbody] at hlowering
  | ok result =>
      obtain ⟨clightBody, bodyState⟩ := result
      rw [lower_block hbody] at hlowering
      injection hlowering with same
      injection same with _ final_eq
      exact ⟨clightBody, bodyState, rfl, final_eq.symm⟩

/--
**The temporaries of a buffered self tail call in the checked lowering**, for every program:
when the statements `.block (declarations ++ copies) :: rest`, with `declarations` the emitted
declarations of the indexed triples `entries`, lower successfully from `initialState`, the
temporary `_tmp_<index>` of every changed entry whose parameter type translates is unbound in
the initial local stack, and it occurs at the Clight type of that translation in the automatic
variables after the statements.
-/
theorem lowerStatements_bufferedBlock_temporaries {context : Context}
    {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
    {declarations copies rest : List Surface.Statement} {initialState finalState : State}
    {clightStatements : List Clight.Statement}
    (hdeclarations :
      entries.filterMapM ConstructorCorrespondence.emitTailDeclaration = .ok declarations)
    (hlowering :
      (lowerStatements context (.block (declarations ++ copies) :: rest)).run initialState =
        .ok (clightStatements, finalState)) :
    ∀ entry ∈ entries,
      Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false →
      ∀ {surfaceType : Surface.CType},
        Direct.ofImpureType entry.1.1.1.type = .ok surfaceType →
        findLocal? ("_tmp_" ++ toString entry.2) initialState.locals = none ∧
          ∀ {identifier : Clight.Ident} {clightType : Clight.CType},
            context.identifier ("_tmp_" ++ toString entry.2) = some identifier →
            ofType context surfaceType = .ok clightType →
            (identifier, clightType) ∈ finalState.variables := by
  intro entry member changed surfaceType typeEmission
  cases hhead : (lowerStatement context (.block (declarations ++ copies))).run initialState with
  | error error =>
      rw [lowerStatements, StateT.run_bind, hhead] at hlowering
      cases hlowering
  | ok result =>
      obtain ⟨headStatement, middleState⟩ := result
      rw [lowerStatements, StateT.run_bind, hhead] at hlowering
      change
        (do
          let tail ← lowerStatements context rest
          pure (headStatement :: tail)).run middleState =
            .ok (clightStatements, finalState) at hlowering
      cases htail : (lowerStatements context rest).run middleState with
      | error error =>
          rw [StateT.run_bind, htail] at hlowering
          cases hlowering
      | ok tailResult =>
          obtain ⟨tailStatements, tailState⟩ := tailResult
          rw [StateT.run_bind, htail] at hlowering
          injection hlowering with same
          injection same with _ final_eq
          subst final_eq
          obtain ⟨clightBody, bodyState, hbody, middle_eq⟩ := lower_block_inversion hhead
          have declarationMember :
              .declare .automatic surfaceType ("_tmp_" ++ toString entry.2)
                  (some (.expression entry.1.2)) ∈ declarations := by
            refine (filterMapM_ok_mem hdeclarations _).mpr ⟨entry, member, ?_⟩
            obtain ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩ := entry
            exact ConstructorCorrespondence.emitTailDeclaration_changed changed typeEmission
          have shapes :
              ∀ statement ∈ declarations,
                ∃ surfaceType name value,
                  statement = .declare .automatic surfaceType name (some (.expression value)) :=
            fun statement statementMember =>
              let ⟨_, emitted⟩ := (filterMapM_ok_mem hdeclarations statement).mp statementMember
              let ⟨_, surfaceType, _, statement_eq⟩ :=
                ConstructorCorrespondence.emitTailDeclaration_some emitted.2
              ⟨surfaceType, _, _, statement_eq⟩
          refine ⟨lowerStatements_expressionDeclarations_fresh shapes hbody declarationMember, ?_⟩
          intro identifier clightType hidentifier htype
          apply lowerStatements_preservesVariable context rest middleState tailStatements
            tailState (identifier, clightType) htail
          rw [middle_eq]
          exact
            (lowerStatements_expressionDeclaration_member_variable hbody
                (List.mem_append_left _ declarationMember) hidentifier htype :
              (identifier, clightType) ∈ bodyState.variables)

end CertiLean.EmitC.ToClight
