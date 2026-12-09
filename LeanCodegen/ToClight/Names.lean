/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Call.RefCount

/-!
# Local-name separation for ownership calls

This module separates the selected `lean_inc*` global identifier from every
automatic variable accumulated while a generated Surface-C function lowers.

The core lowering theorem is generic: if every automatic declaration uses a
source name different from one selected global name, and the source-name atom
table is injective, then successful lowering cannot add the selected global
identifier to the Clight automatic-variable list.
-/

namespace LeanCodegen.EmitC.OwnershipIncrementNames

open LeanCodegen.CompCert.V318

/-- One Clight identifier is absent from the accumulated automatic variables. -/
def VariableIdentifierAbsent
    (identifier : Clight.Ident)
    (state : ToClight.State) : Prop :=
  identifier ∉ state.variables.map Prod.fst

/--
A lowering computation preserves absence of one identifier from the automatic
variable list.
-/
def PreservesIdentifierAbsence
    (identifier : Clight.Ident)
    (computation : ToClight.LowerM α) : Prop :=
  ∀ initialState result finalState,
    computation.run initialState = .ok (result, finalState) →
    VariableIdentifierAbsent identifier initialState →
    VariableIdentifierAbsent identifier finalState

/-- A computation that leaves the automatic-variable list unchanged preserves the absence of any identifier from it. -/
theorem PreservesIdentifierAbsence.ofPreservesVariables
    {identifier : Clight.Ident}
    {computation : ToClight.LowerM α}
    (preserves : ToClight.PreservesVariables computation) :
    PreservesIdentifierAbsence identifier computation := by
  intro initialState result finalState lowered absent
  change identifier ∉ finalState.variables.map Prod.fst
  rw [preserves initialState result finalState lowered]
  exact absent

/-- If `computation` and every `next value` preserve the absence of `identifier`, so does `computation >>= next`. -/
theorem PreservesIdentifierAbsence.bind
    {identifier : Clight.Ident}
    {computation : ToClight.LowerM α}
    {next : α → ToClight.LowerM β}
    (head : PreservesIdentifierAbsence identifier computation)
    (tail :
      ∀ value, PreservesIdentifierAbsence identifier (next value)) :
    PreservesIdentifierAbsence identifier (computation >>= next) := by
  intro initialState result finalState lowered absent
  rw [StateT.run_bind] at lowered
  cases headLowering : computation.run initialState with
  | error error =>
      rw [headLowering] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [headLowering] at lowered
      exact
        tail value middleState result finalState lowered
          (head initialState value middleState headLowering absent)

/--
Result-indexed bind rule used when the next computation needs a fact exposed
by the successful result of the first computation.
-/
theorem PreservesIdentifierAbsence.bindWithResult
    {identifier : Clight.Ident}
    {computation : ToClight.LowerM α}
    {next : α → ToClight.LowerM β}
    {resultProperty : α → Prop}
    (head : PreservesIdentifierAbsence identifier computation)
    (property :
      ∀ initialState value finalState,
        computation.run initialState = .ok (value, finalState) →
        resultProperty value)
    (tail :
      ∀ value,
        resultProperty value →
        PreservesIdentifierAbsence identifier (next value)) :
    PreservesIdentifierAbsence identifier (computation >>= next) := by
  intro initialState result finalState lowered absent
  rw [StateT.run_bind] at lowered
  cases headLowering : computation.run initialState with
  | error error =>
      rw [headLowering] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [headLowering] at lowered
      exact
        tail value (property initialState value middleState headLowering)
          middleState result finalState lowered
          (head initialState value middleState headLowering absent)

/--
Adding a declaration whose atom differs from the selected global atom
preserves absence of that selected atom.
-/
theorem addDeclaredLocal_preservesIdentifierAbsence
    {identifier : Clight.Ident}
    (binding : ToClight.LocalBinding)
    (identifier_ne : binding.identifier ≠ identifier) :
    PreservesIdentifierAbsence identifier
      (ToClight.addDeclaredLocal binding) := by
  intro initialState result finalState lowered absent
  cases kind_eq : binding.kind
  · have variables_eq :=
      ToClight.addDeclaredLocal_variable_success kind_eq lowered
    change identifier ∉ finalState.variables.map Prod.fst
    change identifier ∉ initialState.variables.map Prod.fst at absent
    rw [variables_eq]
    intro member
    obtain ⟨listed, listedMember, listed_eq⟩ := List.mem_map.mp member
    rcases ToClight.mem_addVariable.mp listedMember with rfl | earlier
    · exact identifier_ne listed_eq
    · exact absent (List.mem_map.mpr ⟨listed, earlier, listed_eq⟩)
  · rw [ToClight.addDeclaredLocal, StateT.run_bind] at lowered
    cases localLowering :
        (ToClight.addLocal binding).run initialState with
    | error error =>
        rw [localLowering] at lowered
        cases lowered
    | ok pair =>
        obtain ⟨unitResult, localState⟩ := pair
        cases unitResult
        rw [localLowering] at lowered
        have variables_eq :=
          ToClight.addLocal_preserves_variables localLowering
        simp [kind_eq, modify, MonadState.modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet,
          StateT.run, Pure.pure, Except.pure] at lowered
        cases lowered
        change identifier ∉ localState.variables.map Prod.fst
        rw [variables_eq]
        exact absent

/--
Restoring a saved local-name stack retains the automatic-variable absence
established by the scoped computation.
-/
theorem scoped_preservesIdentifierAbsence
    {identifier : Clight.Ident}
    (computation : ToClight.LowerM α)
    (finish : α → β)
    (preserves :
      PreservesIdentifierAbsence identifier computation) :
    PreservesIdentifierAbsence identifier (do
      let savedLocals := (← get).locals
      let result ← computation
      modify fun state => { state with locals := savedLocals }
      pure (finish result)) := by
  intro initialState result finalState lowered absent
  obtain ⟨value, middleState, computationLowering, rfl, rfl⟩ :=
    ToClight.scoped_run_eq lowered
  exact preserves initialState value middleState computationLowering absent

/-
Proof-relevant evidence that every automatic declaration in a Surface-C
statement, statement list, or switch arm avoids one selected source name.
-/
mutual

/-- Evidence that every automatic declaration in a Surface-C statement, including nested statements, uses a name other
than `selectedName`. -/
inductive DeclaredNamesAvoidStatement
    (selectedName : String) : Surface.Statement → Prop where
  | skip :
      DeclaredNamesAvoidStatement selectedName .skip
  | expression (value : Surface.Expr) :
      DeclaredNamesAvoidStatement selectedName (.expression value)
  | assign (left right : Surface.Expr) :
      DeclaredNamesAvoidStatement selectedName (.assign left right)
  | declareAutomatic
      (type : Surface.CType)
      (name : String)
      (initializer : Option Surface.Initializer)
      (name_ne : name ≠ selectedName) :
      DeclaredNamesAvoidStatement selectedName
        (.declare .automatic type name initializer)
  | declareStatic
      (type : Surface.CType)
      (name : String)
      (initializer : Option Surface.Initializer) :
      DeclaredNamesAvoidStatement selectedName
        (.declare .static type name initializer)
  | declareExtern
      (type : Surface.CType)
      (name : String)
      (initializer : Option Surface.Initializer) :
      DeclaredNamesAvoidStatement selectedName
        (.declare .extern type name initializer)
  | block
      {body : List Surface.Statement}
      (bodySafe : DeclaredNamesAvoidStatements selectedName body) :
      DeclaredNamesAvoidStatement selectedName (.block body)
  | codeBlock
      {body : List Surface.Statement}
      (bodySafe : DeclaredNamesAvoidStatements selectedName body) :
      DeclaredNamesAvoidStatement selectedName (.codeBlock body)
  | sequence
      {body : List Surface.Statement}
      (bodySafe : DeclaredNamesAvoidStatements selectedName body) :
      DeclaredNamesAvoidStatement selectedName (.sequence body)
  | ifThenElse
      (style : Surface.IfStyle)
      (condition : Surface.Expr)
      {thenBranch elseBranch : Surface.Statement}
      (thenSafe : DeclaredNamesAvoidStatement selectedName thenBranch)
      (elseSafe : DeclaredNamesAvoidStatement selectedName elseBranch) :
      DeclaredNamesAvoidStatement selectedName
        (.ifThenElse style condition thenBranch elseBranch)
  | switch
      (discriminant : Surface.Expr)
      {arms : List (Option Nat × List Surface.Statement)}
      (armsSafe : DeclaredNamesAvoidArms selectedName arms) :
      DeclaredNamesAvoidStatement selectedName (.switch discriminant arms)
  | whileLoop
      (condition : Surface.Expr)
      {body : Surface.Statement}
      (bodySafe : DeclaredNamesAvoidStatement selectedName body) :
      DeclaredNamesAvoidStatement selectedName
        (.whileLoop condition body)
  | returnNone :
      DeclaredNamesAvoidStatement selectedName (.return none)
  | returnSome (value : Surface.Expr) :
      DeclaredNamesAvoidStatement selectedName (.return (some value))
  | gotoStatement (label : String) :
      DeclaredNamesAvoidStatement selectedName (.goto label)
  | label
      (name : String)
      {body : List Surface.Statement}
      (bodySafe : DeclaredNamesAvoidStatements selectedName body) :
      DeclaredNamesAvoidStatement selectedName (.label name body)

/-- Evidence that every statement of a Surface-C statement list satisfies `DeclaredNamesAvoidStatement selectedName`. -/
inductive DeclaredNamesAvoidStatements
    (selectedName : String) : List Surface.Statement → Prop where
  | nil :
      DeclaredNamesAvoidStatements selectedName []
  | cons
      {statement : Surface.Statement}
      {statements : List Surface.Statement}
      (headSafe : DeclaredNamesAvoidStatement selectedName statement)
      (tailSafe : DeclaredNamesAvoidStatements selectedName statements) :
      DeclaredNamesAvoidStatements selectedName (statement :: statements)

/-- Evidence that the body of every switch arm satisfies `DeclaredNamesAvoidStatements selectedName`. -/
inductive DeclaredNamesAvoidArms
    (selectedName : String) :
    List (Option Nat × List Surface.Statement) → Prop where
  | nil :
      DeclaredNamesAvoidArms selectedName []
  | cons
      (value : Option Nat)
      {body : List Surface.Statement}
      {arms : List (Option Nat × List Surface.Statement)}
      (bodySafe : DeclaredNamesAvoidStatements selectedName body)
      (tailSafe : DeclaredNamesAvoidArms selectedName arms) :
      DeclaredNamesAvoidArms selectedName ((value, body) :: arms)

end

/-
Syntax already known to contain no automatic declarations avoids every selected
source name.
-/
mutual

/-- A declaration-free Surface-C statement avoids every selected name in its automatic declarations. -/
theorem declarationFreeStatement_declaredNamesAvoid
    {selectedName : String}
    {statement : Surface.Statement}
    (free : ToClight.DeclarationFreeStatement statement) :
    DeclaredNamesAvoidStatement selectedName statement := by
  cases free with
  | skip =>
      exact .skip
  | expression value =>
      exact .expression value
  | assign left right =>
      exact .assign left right
  | block bodyFree =>
      exact .block
        (declarationFreeStatements_declaredNamesAvoid bodyFree)
  | codeBlock bodyFree =>
      exact .codeBlock
        (declarationFreeStatements_declaredNamesAvoid bodyFree)
  | sequence bodyFree =>
      exact .sequence
        (declarationFreeStatements_declaredNamesAvoid bodyFree)
  | ifThenElse style condition thenFree elseFree =>
      exact .ifThenElse style condition
        (declarationFreeStatement_declaredNamesAvoid thenFree)
        (declarationFreeStatement_declaredNamesAvoid elseFree)
  | switch discriminant armsFree =>
      exact .switch discriminant
        (declarationFreeArms_declaredNamesAvoid armsFree)
  | whileLoop condition bodyFree =>
      exact .whileLoop condition
        (declarationFreeStatement_declaredNamesAvoid bodyFree)
  | returnNone =>
      exact .returnNone
  | returnSome value =>
      exact .returnSome value
  | gotoStatement label =>
      exact .gotoStatement label
  | label name bodyFree =>
      exact .label name
        (declarationFreeStatements_declaredNamesAvoid bodyFree)

/-- A declaration-free Surface-C statement list avoids every selected name in its automatic declarations. -/
theorem declarationFreeStatements_declaredNamesAvoid
    {selectedName : String}
    {statements : List Surface.Statement}
    (free : ToClight.DeclarationFreeStatements statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  cases free with
  | nil =>
      exact .nil
  | cons headFree tailFree =>
      exact .cons
        (declarationFreeStatement_declaredNamesAvoid headFree)
        (declarationFreeStatements_declaredNamesAvoid tailFree)

/-- Declaration-free switch arms avoid every selected name in their automatic declarations. -/
theorem declarationFreeArms_declaredNamesAvoid
    {selectedName : String}
    {arms : List (Option Nat × List Surface.Statement)}
    (free : ToClight.DeclarationFreeArms arms) :
    DeclaredNamesAvoidArms selectedName arms := by
  cases free with
  | nil =>
      exact .nil
  | cons value bodyFree tailFree =>
      exact .cons value
        (declarationFreeStatements_declaredNamesAvoid bodyFree)
        (declarationFreeArms_declaredNamesAvoid tailFree)

end

/-- The concatenation of two statement lists that avoid `selectedName` avoids `selectedName`. -/
theorem DeclaredNamesAvoidStatements.append
    {selectedName : String}
    {left right : List Surface.Statement}
    (leftSafe : DeclaredNamesAvoidStatements selectedName left)
    (rightSafe : DeclaredNamesAvoidStatements selectedName right) :
    DeclaredNamesAvoidStatements selectedName (left ++ right) := by
  induction left generalizing right with
  | nil =>
      exact rightSafe
  | cons statement statements inductionHypothesis =>
      cases leftSafe with
      | cons headSafe tailSafe =>
          exact .cons headSafe
            (inductionHypothesis tailSafe rightSafe)

/--
Source-name separation and atom-table injectivity lift through all mutually
recursive Surface-C statement lowerers.
-/
theorem DeclaredNamesAvoidStatement.loweringPreservesIdentifierAbsence
    {context : ToClight.Context}
    {selectedName : String}
    {selectedIdentifier : Clight.Ident}
    (injective : context.SourceIdentifiersInjective)
    (selectedResolved :
      context.identifier selectedName = some selectedIdentifier)
    (statement : Surface.Statement) :
    DeclaredNamesAvoidStatement selectedName statement →
    PreservesIdentifierAbsence selectedIdentifier
      (ToClight.lowerStatement context statement) := by
  apply ToClight.lowerStatement.induct
    (context := context)
    (motive1 := fun statement =>
      DeclaredNamesAvoidStatement selectedName statement →
      PreservesIdentifierAbsence selectedIdentifier
        (ToClight.lowerStatement context statement))
    (motive2 := fun arms =>
      DeclaredNamesAvoidArms selectedName arms →
      PreservesIdentifierAbsence selectedIdentifier
        (ToClight.lowerArms context arms))
    (motive3 := fun statements =>
      DeclaredNamesAvoidStatements selectedName statements →
      PreservesIdentifierAbsence selectedIdentifier
        (ToClight.lowerStatements context statements))
  case case1 =>
    intro _safe
    rw [ToClight.lowerStatement]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        (ToClight.PreservesVariables.pure _)
  case case2 =>
    intro value _safe
    rw [ToClight.lowerStatement]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        ((ToClight.lowerEffect_preservesVariables context value).bind
          fun _ => ToClight.PreservesVariables.pure _)
  case case3 =>
    intro left right _safe
    rw [ToClight.lowerStatement]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        ((ToClight.lowerLValue_preservesVariables context left).bind
          fun _ =>
            (ToClight.lowerExpr_preservesVariables context right).bind
              fun _ => ToClight.PreservesVariables.pure _)
  case case4 =>
    intro storage type name initializer unsupported _safe
    rw [ToClight.lowerStatement]
    simp only [unsupported, ite_eq_left]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        (ToClight.PreservesVariables.throw _)
  case case5 =>
    intro storage type name initializer supported safe
    cases storage with
    | automatic =>
        cases safe with
        | declareAutomatic _ _ _ name_ne =>
            rw [ToClight.lowerStatement]
            simp only [supported]
            exact
              (PreservesIdentifierAbsence.ofPreservesVariables
                (ToClight.PreservesVariables.lift
                  (ToClight.declarationType context type initializer))).bind
                fun declaration =>
                  match declaration with
                  | (surfaceType, type', kind) =>
                      (PreservesIdentifierAbsence.ofPreservesVariables
                        (ToClight.resolveIdentifier_preservesVariables
                          context name)).bindWithResult
                        (fun initialState identifier finalState lowered =>
                          (ToClight.resolveIdentifier_success lowered).1)
                        fun identifier identifierResolved =>
                          let binding : ToClight.LocalBinding := {
                            sourceName := name
                            identifier := identifier
                            type := type'
                            kind := kind
                          }
                          (addDeclaredLocal_preservesIdentifierAbsence
                            binding
                            (ToClight.Context.SourceIdentifiersInjective.identifiers_ne
                              injective name_ne identifierResolved
                                selectedResolved)).bind fun _ =>
                            match initializer with
                            | none =>
                                PreservesIdentifierAbsence.ofPreservesVariables
                                  (ToClight.PreservesVariables.pure _)
                            | some value =>
                                PreservesIdentifierAbsence.ofPreservesVariables
                                  (ToClight.lowerInitializer_preservesVariables
                                    context binding surfaceType value)
    | static =>
        simp at supported
    | extern =>
        simp at supported
  case case6 =>
    intro body bodyIH safe
    cases safe with
    | block bodySafe =>
        rw [ToClight.lowerStatement]
        exact
          scoped_preservesIdentifierAbsence
            (ToClight.lowerStatements context body)
            Clight.Statement.sourceSeq
            (bodyIH bodySafe)
  case case7 =>
    intro body bodyIH safe
    cases safe with
    | codeBlock bodySafe =>
        rw [ToClight.lowerStatement]
        exact
          scoped_preservesIdentifierAbsence
            (ToClight.lowerStatements context body)
            Clight.Statement.sourceSeq
            (bodyIH bodySafe)
  case case8 =>
    intro body bodyIH safe
    cases safe with
    | sequence bodySafe =>
        rw [ToClight.lowerStatement]
        exact
          (bodyIH bodySafe).bind fun _ =>
            PreservesIdentifierAbsence.ofPreservesVariables
              (ToClight.PreservesVariables.pure _)
  case case9 =>
    intro style condition thenBranch elseBranch thenIH elseIH safe
    cases safe with
    | ifThenElse _ _ thenSafe elseSafe =>
        rw [ToClight.lowerStatement]
        exact
          (PreservesIdentifierAbsence.ofPreservesVariables
            (ToClight.lowerExpr_preservesVariables
              context condition)).bind fun _ =>
              (thenIH thenSafe).bind fun _ =>
                (elseIH elseSafe).bind fun _ =>
                  by
                    cases thenBranch <;> cases elseBranch <;>
                      exact
                        PreservesIdentifierAbsence.ofPreservesVariables
                          (ToClight.PreservesVariables.pure _)
  case case10 =>
    intro discriminant arms armsIH safe
    cases safe with
    | switch _ armsSafe =>
        rw [ToClight.lowerStatement]
        exact
          (PreservesIdentifierAbsence.ofPreservesVariables
            (ToClight.lowerExpr_preservesVariables
              context discriminant)).bind fun _ =>
              (armsIH armsSafe).bind fun _ =>
                PreservesIdentifierAbsence.ofPreservesVariables
                  (ToClight.PreservesVariables.pure _)
  case case11 =>
    intro condition body bodyIH safe
    cases safe with
    | whileLoop _ bodySafe =>
        rw [ToClight.lowerStatement]
        exact
          (PreservesIdentifierAbsence.ofPreservesVariables
            (ToClight.lowerExpr_preservesVariables
              context condition)).bind fun _ =>
              (bodyIH bodySafe).bind fun _ =>
                PreservesIdentifierAbsence.ofPreservesVariables
                  (ToClight.PreservesVariables.pure _)
  case case12 =>
    intro _safe
    rw [ToClight.lowerStatement]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        (ToClight.PreservesVariables.pure _)
  case case13 =>
    intro value _safe
    rw [ToClight.lowerStatement]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        ((ToClight.lowerExpr_preservesVariables context value).bind
          fun _ => ToClight.PreservesVariables.pure _)
  case case14 =>
    intro label _safe
    rw [ToClight.lowerStatement]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        ((ToClight.resolveIdentifier_preservesVariables
          context label).bind fun _ =>
            ToClight.PreservesVariables.pure _)
  case case15 =>
    intro name body bodyIH safe
    cases safe with
    | label _ bodySafe =>
        rw [ToClight.lowerStatement]
        exact
          (PreservesIdentifierAbsence.ofPreservesVariables
            (ToClight.resolveIdentifier_preservesVariables
              context name)).bind fun _ =>
              (bodyIH bodySafe).bind fun _ =>
                PreservesIdentifierAbsence.ofPreservesVariables
                  (ToClight.PreservesVariables.pure _)
  case case16 =>
    intro _safe
    rw [ToClight.lowerArms]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        (ToClight.PreservesVariables.pure _)
  case case17 =>
    intro value body arms bodyIH armsIH safe
    cases safe with
    | cons _ bodySafe tailSafe =>
        rw [ToClight.lowerArms]
        exact
          (bodyIH bodySafe).bind fun _ =>
            (armsIH tailSafe).bind fun _ =>
              PreservesIdentifierAbsence.ofPreservesVariables
                (ToClight.PreservesVariables.pure _)
  case case18 =>
    intro _safe
    rw [ToClight.lowerStatements]
    exact
      PreservesIdentifierAbsence.ofPreservesVariables
        (ToClight.PreservesVariables.pure _)
  case case19 =>
    intro statement statements headIH tailIH safe
    cases safe with
    | cons headSafe tailSafe =>
        rw [ToClight.lowerStatements]
        exact
          (headIH headSafe).bind fun _ =>
            (tailIH tailSafe).bind fun _ =>
                PreservesIdentifierAbsence.ofPreservesVariables
                  (ToClight.PreservesVariables.pure _)

/--
The statement-level mutual induction also gives the corresponding theorem for
an exact generated statement list.
-/
theorem DeclaredNamesAvoidStatements.loweringPreservesIdentifierAbsence
    {context : ToClight.Context}
    {selectedName : String}
    {selectedIdentifier : Clight.Ident}
    (injective : context.SourceIdentifiersInjective)
    (selectedResolved :
      context.identifier selectedName = some selectedIdentifier)
    (statements : List Surface.Statement)
    (safe : DeclaredNamesAvoidStatements selectedName statements) :
    PreservesIdentifierAbsence selectedIdentifier
      (ToClight.lowerStatements context statements) := by
  have wrapped :=
    DeclaredNamesAvoidStatement.loweringPreservesIdentifierAbsence
      injective selectedResolved (.sequence statements) (.sequence safe)
  intro initialState result finalState lowered absent
  apply wrapped initialState
    (Clight.Statement.sourceSeq result) finalState
  · rw [ToClight.lowerStatement]
    change
      ((ToClight.lowerStatements context statements >>= fun lowered =>
          pure (Clight.Statement.sourceSeq lowered)).run initialState) =
        .ok (Clight.Statement.sourceSeq result, finalState)
    rw [StateT.run_bind, lowered]
    rfl
  · exact absent

end LeanCodegen.EmitC.OwnershipIncrementNames
