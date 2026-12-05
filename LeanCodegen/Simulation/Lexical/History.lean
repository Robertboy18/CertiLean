/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Lexical.Scope

/-!
# Lexical join history and its decorations

The runtime keeps every join declaration it installs, while an LCNF body sees
only those in its lexical prefix. `JoinEnv.AgreesOnLexicalJoins` states that two join
environments agree on the joins a scope admits, with reflexivity, transitivity,
restriction and insertion lemmas. `JoinHistory` records the lexical
construction history of a join environment. Its join steps record, for each join, the exact
scope and environment captured when its body was declared, which is the prefix used to
simulate the generated C label body.

`DeclaredJoinParameterLocals` and `LexicalJoinParameterLocals` carry
the generated parameter-local certificates of joins still ahead in the current code and
of joins already visible. Both are transported through lowering-state rebasing, and
`DeclaredLocals` (Simulation/Locals/Declared.lean) builds the first from the actual lowering and
transports it along every continuation. `VariableHistory` attaches caller-chosen dependent
data to each variable step of a join history, with `map`, `mapWithLookup` and a `lookup`
that returns the data for the captured prefix.
-/

/-!
## Lexical history of join declarations

The runtime keeps every dynamically installed join declaration.
An LCNF body sees only the declarations in its lexical prefix.  This module
records that prefix independently of the larger runtime environment.

Looking up a visible join recovers the exact scope and join environment that
were captured when its body was declared.  The recovered prefix is the one
used when recursively simulating the generated C label body.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF

/--
Two join environments agree on every join identifier admitted by one lexical
scope.
-/
def JoinEnv.AgreesOnLexicalJoins
    (scope : Scope)
    (left right : JoinEnv) : Prop :=
  ∀ fvarId arity,
    scope.joins fvarId arity →
      left fvarId = right fvarId

namespace JoinEnv.AgreesOnLexicalJoins

/-- A join environment agrees with itself on every lexical scope. -/
theorem refl
    (scope : Scope)
    (joins : JoinEnv) :
    JoinEnv.AgreesOnLexicalJoins scope joins joins := by
  intro _ _ _
  rfl

/-- Lexical join-environment agreement is transitive. -/
theorem trans
    {scope : Scope}
    {first second third : JoinEnv}
    (firstSecond :
      JoinEnv.AgreesOnLexicalJoins scope first second)
    (secondThird :
      JoinEnv.AgreesOnLexicalJoins scope second third) :
    JoinEnv.AgreesOnLexicalJoins scope first third := by
  intro fvarId arity hjoin
  exact (firstSecond fvarId arity hjoin).trans
    (secondThird fvarId arity hjoin)

/-- Agreement restricts from a larger lexical scope to a smaller one. -/
theorem restrict
    {smaller larger : Scope}
    {left right : JoinEnv}
    (extension :
      ScopeExtension smaller larger)
    (agreement :
      JoinEnv.AgreesOnLexicalJoins larger left right) :
    JoinEnv.AgreesOnLexicalJoins smaller left right := by
  intro fvarId arity hjoin
  exact agreement fvarId arity
    (extension.joins fvarId arity hjoin)

/-- Adding a local variable does not change lexical join agreement. -/
theorem addVariable
    {scope : Scope}
    {left right : JoinEnv}
    (agreement :
      JoinEnv.AgreesOnLexicalJoins scope left right)
    (fvarId : FVarId) :
    JoinEnv.AgreesOnLexicalJoins
      (scope.addVariable fvarId) left right :=
  agreement

/-- Adding a function parameter does not change lexical join agreement. -/
theorem addParam
    {scope : Scope}
    {left right : JoinEnv}
    (agreement :
      JoinEnv.AgreesOnLexicalJoins scope left right)
    (parameter : Param .impure) :
    JoinEnv.AgreesOnLexicalJoins
      (scope.addParam parameter) left right :=
  addVariable agreement parameter.fvarId

/-- Adding function parameters does not change lexical join agreement. -/
theorem addParams
    {scope : Scope}
    {left right : JoinEnv}
    (agreement :
      JoinEnv.AgreesOnLexicalJoins scope left right)
    (parameters : List (Param .impure)) :
    JoinEnv.AgreesOnLexicalJoins
      (scope.addParams parameters) left right := by
  induction parameters generalizing scope with
  | nil =>
      exact agreement
  | cons parameter parameters inductionHypothesis =>
      exact
        inductionHypothesis
          (addParam agreement parameter)

/--
Inserting the same fresh declaration into both environments preserves
agreement and exposes the new join at the extended scope.
-/
theorem insertBoth
    {scope : Scope}
    {left right : JoinEnv}
    (agreement :
      JoinEnv.AgreesOnLexicalJoins scope left right)
    (declaration : FunDecl .impure) :
    JoinEnv.AgreesOnLexicalJoins
      (scope.addJoin declaration.fvarId declaration.params.size)
      (left.insert declaration)
      (right.insert declaration) := by
  intro fvarId arity hjoin
  by_cases identifier_eq : fvarId = declaration.fvarId
  · subst fvarId
    simp only [JoinEnv.insert,
      beq_self_eq_true, ite_true]
  · change
      (fvarId = declaration.fvarId ∧
          arity = declaration.params.size) ∨
        scope.joins fvarId arity
      at hjoin
    have oldJoin : scope.joins fvarId arity :=
      hjoin.elim
        (fun hnew => False.elim (identifier_eq hnew.1))
        id
    simp only [JoinEnv.insert,
      beq_false_of_ne identifier_eq,
      Bool.false_eq_true, ite_false]
    exact
      agreement fvarId arity oldJoin

/--
Inserting a lexically fresh declaration on the right leaves all older visible
join lookups unchanged.
-/
theorem insertFreshRight
    {scope : Scope}
    {joins : JoinEnv}
    (joinNames :
      Scope.JoinNamesUsed scope)
    (declaration : FunDecl .impure)
    (fresh : scope.Fresh declaration.fvarId) :
    JoinEnv.AgreesOnLexicalJoins
      scope joins (joins.insert declaration) := by
  intro fvarId arity hjoin
  have identifier_ne : fvarId ≠ declaration.fvarId := by
    intro identifier_eq
    subst fvarId
    exact fresh (joinNames declaration.fvarId arity hjoin)
  simp only [JoinEnv.insert,
    beq_false_of_ne identifier_ne,
    Bool.false_eq_true, ite_false]

end JoinEnv.AgreesOnLexicalJoins

/--
The lexical construction history of one join environment.

Variable steps retain the environment.  Join steps record the exact ready body
at the prefix captured by the declaration.
-/
inductive JoinHistory
    (globals : GlobalInfo)
    (limits : RuntimeLimits) :
    Scope → JoinEnv → Type where
  | empty :
      JoinHistory globals limits
        Scope.empty JoinEnv.empty
  | addVariable
      {scope : Scope}
      {joins : JoinEnv}
      (history :
        JoinHistory globals limits scope joins)
      (fvarId : FVarId) :
      JoinHistory globals limits
        (scope.addVariable fvarId) joins
  | addJoin
      {scope : Scope}
      {joins : JoinEnv}
      (history :
        JoinHistory globals limits scope joins)
      (declaration : FunDecl .impure)
      (bodyReady :
        CodeReady globals limits
          (scope.addParams declaration.params.toList)
          declaration.value)
      (fresh : scope.Fresh declaration.fvarId) :
      JoinHistory globals limits
        (scope.addJoin declaration.fvarId declaration.params.size)
        (joins.insert declaration)

namespace JoinHistory

/-- Add one function parameter to a lexical join history. -/
def addParam
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins)
    (parameter : Param .impure) :
    JoinHistory globals limits
      (scope.addParam parameter) joins :=
  history.addVariable parameter.fvarId

/-- Add a list of function parameters to a lexical join history. -/
def addParams
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins) :
    (parameters : List (Param .impure)) →
      JoinHistory globals limits
        (scope.addParams parameters) joins
  | [] => history
  | parameter :: parameters =>
      (history.addParam parameter).addParams parameters

/-- Every join in a lexical history is recorded in the scope's used set. -/
theorem joinNamesAccounted
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins) :
    Scope.JoinNamesUsed scope := by
  induction history with
  | empty =>
      exact Scope.JoinNamesUsed.empty
  | addVariable history fvarId inductionHypothesis =>
      exact
        Scope.JoinNamesUsed.addVariable
          inductionHypothesis fvarId
  | addJoin history declaration bodyReady fresh inductionHypothesis =>
      exact
        Scope.JoinNamesUsed.addJoin
          inductionHypothesis declaration.fvarId declaration.params.size

/-- Every variable in a lexical history is recorded in the used-name set. -/
theorem variableNamesAccounted
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins) :
    VariableNamesAccounted scope := by
  induction history with
  | empty =>
      exact VariableNamesAccounted.empty
  | addVariable history fvarId inductionHypothesis =>
      exact
        VariableNamesAccounted.addVariable
          inductionHypothesis fvarId
  | addJoin history declaration bodyReady fresh inductionHypothesis =>
      exact
        VariableNamesAccounted.addJoin
          inductionHypothesis declaration.fvarId declaration.params.size

/--
`history.Declares capture declaration` holds when one join step of `history`
adds `declaration` to the prefix `capture`.
-/
def Declares
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    (capture :
      Σ scope joins, JoinHistory globals limits scope joins)
    (declaration : FunDecl .impure) :
    {scope : Scope} →
      {joins : JoinEnv} →
        JoinHistory globals limits scope joins → Prop
  | _, _, .empty => False
  | _, _, .addVariable history _ => Declares capture declaration history
  | _, _, .addJoin history newDeclaration _ _ =>
      ((⟨_, _, history⟩ :
          Σ scope joins, JoinHistory globals limits scope joins) =
          capture ∧
        newDeclaration = declaration) ∨
      Declares capture declaration history

/-- Adding parameters to a history declares no further join. -/
theorem declares_addParams
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {capture :
      Σ scope joins, JoinHistory globals limits scope joins}
    {declaration : FunDecl .impure} :
    {scope : Scope} →
      {joins : JoinEnv} →
        (history : JoinHistory globals limits scope joins) →
          (parameters : List (Param .impure)) →
            (history.addParams parameters).Declares capture declaration →
              history.Declares capture declaration
  | _, _, _, [], declared => declared
  | _, _, history, parameter :: parameters, declared =>
      declares_addParams (history.addParam parameter) parameters declared

/-- The empty history extended by parameters declares no join. -/
theorem not_declares_empty_addParams
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {capture :
      Σ scope joins, JoinHistory globals limits scope joins}
    {declaration : FunDecl .impure}
    (parameters : List (Param .impure)) :
    ¬ ((JoinHistory.empty (globals := globals)
          (limits := limits)).addParams parameters).Declares
        capture declaration :=
  declares_addParams JoinHistory.empty parameters

/--
The exact lexical prefix captured by one selected join declaration.
-/
structure Selection
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    (currentScope : Scope)
    (currentJoins : JoinEnv)
    (fvarId : FVarId)
    (arity : Nat)
    (declaration : FunDecl .impure) : Type where
  captureScope : Scope
  captureJoins : JoinEnv
  captureHistory :
    JoinHistory globals limits captureScope captureJoins
  captureExtends :
    ScopeExtension captureScope currentScope
  captureAgreement :
    JoinEnv.AgreesOnLexicalJoins
      captureScope captureJoins currentJoins
  declarationId :
    declaration.fvarId = fvarId
  declarationArity :
    declaration.params.size = arity
  bodyReady :
    CodeReady globals limits
      (captureScope.addParams declaration.params.toList)
      declaration.value

namespace Selection

/-- A selected prefix remains selected after adding one local variable. -/
def addVariable
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {fvarId : FVarId}
    {arity : Nat}
    {declaration : FunDecl .impure}
    (selection :
      Selection (globals := globals) (limits := limits)
        scope joins fvarId arity declaration)
    (newVariable : FVarId) :
    Selection (globals := globals) (limits := limits)
      (scope.addVariable newVariable) joins
      fvarId arity declaration where
  captureScope := selection.captureScope
  captureJoins := selection.captureJoins
  captureHistory := selection.captureHistory
  captureExtends :=
    selection.captureExtends.trans
      (ScopeExtension.addVariable scope newVariable)
  captureAgreement := selection.captureAgreement
  declarationId := selection.declarationId
  declarationArity := selection.declarationArity
  bodyReady := selection.bodyReady

/-- A selected prefix remains selected after adding one later fresh join. -/
def addJoin
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {fvarId : FVarId}
    {arity : Nat}
    {declaration : FunDecl .impure}
    (selection :
      Selection (globals := globals) (limits := limits)
        scope joins fvarId arity declaration)
    (joinNames :
      Scope.JoinNamesUsed scope)
    (newDeclaration : FunDecl .impure)
    (fresh : scope.Fresh newDeclaration.fvarId) :
    Selection (globals := globals) (limits := limits)
      (scope.addJoin newDeclaration.fvarId newDeclaration.params.size)
      (joins.insert newDeclaration)
      fvarId arity declaration where
  captureScope := selection.captureScope
  captureJoins := selection.captureJoins
  captureHistory := selection.captureHistory
  captureExtends :=
    selection.captureExtends.trans
      (ScopeExtension.addJoin
        scope newDeclaration.fvarId newDeclaration.params.size)
  captureAgreement :=
    selection.captureAgreement.trans
      ((JoinEnv.AgreesOnLexicalJoins.insertFreshRight
          joinNames newDeclaration fresh).restrict
        selection.captureExtends)
  declarationId := selection.declarationId
  declarationArity := selection.declarationArity
  bodyReady := selection.bodyReady

end Selection

end JoinHistory

end LeanCodegen.EmitC.Simulation

/-!
## Generated join-parameter locals across lexical execution

Declaration lowering creates automatic locals for every parameter
of every join on the current declaration-producing spine. Execution then
crosses those join declarations one at a time, moving their generated-local
certificates from the current-code provider into the visible lexical prefix.

This module records those two stages independently:

* `DeclaredJoinParameterLocals` covers declarations still ahead in
  the exact current code;
* `LexicalJoinParameterLocals` covers declarations already visible
  through the current lexical join scope.

Both predicates contain only compiler facts. Runtime target correspondence is
attached later at the jump boundary.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC.SemanticBridge

/--
Generated parameter-local certificates for every join declaration still on
the declaration-producing spine of the exact current code.
-/
def DeclaredJoinParameterLocals
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (code : Code .impure) : Prop :=
  ∀ {declaration : FunDecl .impure},
    DeclaredJoinOnSpine directContext declaration code →
      GeneratedJoinParameterVariableLocalBoundary clightContext
        loweringState declaration.params.toList

namespace DeclaredJoinParameterLocals

/--
Transport the complete provider through preservation of local lookups and
automatic-variable membership.
-/
theorem rebaseLoweringState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {code : Code .impure}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item},
        item ∈ initialState.variables →
          item ∈ finalState.variables)
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        initialState code) :
    DeclaredJoinParameterLocals directContext clightContext
      finalState code := by
  intro declaration spine
  exact
    (locals spine).rebaseLoweringState preserves
      preservesVariable

/-- Select the generated parameter locals of the leading join declaration. -/
theorem joinPointHead
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.jp declaration next)) :
    GeneratedJoinParameterLocalBoundary clightContext loweringState
      declaration.params.toList :=
  (locals (.head next)).toGenerated

end DeclaredJoinParameterLocals

/--
Generated parameter-local certificates for every join visible in one lexical
prefix and its exact lexical join environment.
-/
structure LexicalJoinParameterLocals
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (scope : Scope)
    (joins : JoinEnv) : Prop where
  parameters :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          GeneratedJoinParameterLocalBoundary clightContext
            loweringState declaration.params.toList

namespace LexicalJoinParameterLocals

/-- No join is visible in the empty lexical prefix. -/
theorem empty
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State) :
    LexicalJoinParameterLocals clightContext loweringState
      Scope.empty JoinEnv.empty := by
  constructor
  intro fvarId arity declaration inScope found
  exact False.elim inScope

/-- Adding a local variable leaves visible join locals unchanged. -/
theorem addVariable
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {scope : Scope}
    {joins : JoinEnv}
    (locals :
      LexicalJoinParameterLocals clightContext loweringState
        scope joins)
    (fvarId : FVarId) :
    LexicalJoinParameterLocals clightContext loweringState
      (scope.addVariable fvarId) joins where
  parameters inScope found :=
    locals.parameters inScope found

/-- Adding function parameters leaves visible join locals unchanged. -/
theorem addParams
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {scope : Scope}
    {joins : JoinEnv}
    (locals :
      LexicalJoinParameterLocals clightContext loweringState
        scope joins) :
    (parameters : List (Param .impure)) →
      LexicalJoinParameterLocals clightContext loweringState
        (scope.addParams parameters) joins
  | [] => locals
  | parameter :: parameters =>
      (locals.addVariable parameter.fvarId).addParams parameters

/--
Restrict visible join locals to an earlier lexical prefix and its agreeing
join environment.
-/
theorem restrict
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {smallerScope largerScope : Scope}
    {smallerJoins largerJoins : JoinEnv}
    (locals :
      LexicalJoinParameterLocals clightContext loweringState
        largerScope largerJoins)
    (extension :
      ScopeExtension smallerScope largerScope)
    (agreement :
      JoinEnv.AgreesOnLexicalJoins
        smallerScope smallerJoins largerJoins) :
    LexicalJoinParameterLocals clightContext loweringState
      smallerScope smallerJoins where
  parameters inScope found :=
    locals.parameters
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)

/-- Add one newly crossed join declaration to the visible lexical prefix. -/
theorem insert
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {scope : Scope}
    {joins : JoinEnv}
    (locals :
      LexicalJoinParameterLocals clightContext loweringState
        scope joins)
    (declaration : FunDecl .impure)
    (parameters :
      GeneratedJoinParameterLocalBoundary clightContext
        loweringState declaration.params.toList) :
    LexicalJoinParameterLocals clightContext loweringState
      (scope.addJoin declaration.fvarId declaration.params.size)
      (joins.insert declaration) := by
  constructor
  intro fvarId arity selectedDeclaration inScope found
  by_cases identifier_eq : fvarId = declaration.fvarId
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact parameters
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact locals.parameters oldJoin oldFound

/-- Transport visible join locals through preservation of local lookups. -/
theorem rebaseLoweringState
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {scope : Scope}
    {joins : JoinEnv}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (locals :
      LexicalJoinParameterLocals clightContext initialState
        scope joins) :
    LexicalJoinParameterLocals clightContext finalState
      scope joins where
  parameters inScope found :=
    (locals.parameters inScope found).rebaseLoweringState preserves

end LexicalJoinParameterLocals

end LeanCodegen.EmitC.Simulation

/-!
## Variable data carried by lexical history

`JoinHistory` records the exact lexical prefix captured by every
join declaration. This module decorates each variable step in that history
with caller-chosen dependent data.

The main lookup theorem mirrors lexical join lookup and returns the decoration
of the exact captured prefix. It is intentionally independent of generated-C
placement: later modules instantiate the data with concrete emitted-local
origins while reusing the same scope and join-history proof.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF

universe u v w

/--
Dependent data for every variable insertion in one join
history.

Join insertions preserve the variable data unchanged. Variable insertions
retain data indexed by the actual `FVarId` added to the lexical scope.
-/
inductive VariableHistory
    (VariableData : FVarId → Type u)
    {globals : GlobalInfo}
    {limits : RuntimeLimits} :
    {scope : Scope} →
      {joins : JoinEnv} →
        JoinHistory globals limits scope joins →
          Type u where
  | empty :
      VariableHistory VariableData
        (JoinHistory.empty (globals := globals) (limits := limits))
  | addVariable
      {scope : Scope}
      {joins : JoinEnv}
      {history :
        JoinHistory globals limits scope joins}
      (variables :
        VariableHistory VariableData history)
      (fvarId : FVarId)
      (data : VariableData fvarId) :
      VariableHistory VariableData
        (JoinHistory.addVariable history fvarId)
  | addJoin
      {scope : Scope}
      {joins : JoinEnv}
      {history :
        JoinHistory globals limits scope joins}
      (variables :
        VariableHistory VariableData history)
      (declaration : FunDecl .impure)
      (bodyReady :
        CodeReady globals limits
          (scope.addParams declaration.params.toList)
          declaration.value)
      (fresh : scope.Fresh declaration.fvarId) :
      VariableHistory VariableData
        (JoinHistory.addJoin
          history declaration bodyReady fresh)

/-- Dependent variable data aligned with an LCNF parameter list. -/
inductive ParameterVariableData
    (VariableData : FVarId → Type u) :
    List (Param .impure) → Type u where
  | nil :
      ParameterVariableData VariableData []
  | cons
      {parameter : Param .impure}
      {parameters : List (Param .impure)}
      (head : VariableData parameter.fvarId)
      (tail :
        ParameterVariableData VariableData parameters) :
      ParameterVariableData VariableData
        (parameter :: parameters)

namespace VariableHistory

/--
Transform the dependent data stored at every variable step while preserving
the exact lexical join history.

This is the common transport used when a checked lowering-state extension
preserves all previously resolved generated locals.
-/
noncomputable def map
    {VariableData : FVarId → Type u}
    {MappedData : FVarId → Type v}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history :
      JoinHistory globals limits scope joins}
    (variables :
      VariableHistory VariableData history)
    (transform :
      ∀ fvarId, VariableData fvarId → MappedData fvarId) :
    VariableHistory MappedData history := by
  induction variables with
  | empty =>
      exact .empty
  | addVariable variables fvarId data inductionHypothesis =>
      exact
        .addVariable inductionHypothesis fvarId
          (transform fvarId data)
  | addJoin variables declaration bodyReady fresh inductionHypothesis =>
      exact
        .addJoin inductionHypothesis declaration bodyReady fresh

/--
Transform every variable step using dependent data resolved from the final
lexical scope.

The resolver is restricted along recursive prefixes. At a variable insertion,
the newly visible identifier is supplied directly while all earlier
identifiers are resolved through the old scope.
-/
noncomputable def mapWithLookup
    {VariableData : FVarId → Type u}
    {LookupData : FVarId → Type v}
    {MappedData : FVarId → Type w}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history :
      JoinHistory globals limits scope joins}
    (variables :
      VariableHistory VariableData history)
    (lookup :
      ∀ {fvarId}, scope.variables fvarId → LookupData fvarId)
    (transform :
      ∀ fvarId, VariableData fvarId → LookupData fvarId →
        MappedData fvarId) :
    VariableHistory MappedData history := by
  induction variables with
  | empty =>
      exact .empty
  | addVariable variables fvarId data inductionHypothesis =>
      exact
        .addVariable
          (inductionHypothesis
            (fun oldVariable =>
              lookup (Or.inr oldVariable)))
          fvarId
          (transform fvarId data
            (lookup (Or.inl rfl)))
  | addJoin variables declaration bodyReady fresh inductionHypothesis =>
      exact
        .addJoin
          (inductionHypothesis lookup)
          declaration bodyReady fresh

/-- Extend decorated history by one function parameter. -/
def addParam
    {VariableData : FVarId → Type u}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history :
      JoinHistory globals limits scope joins}
    (variables :
      VariableHistory VariableData history)
    (parameter : Param .impure)
    (data : VariableData parameter.fvarId) :
    VariableHistory VariableData
      (history.addParam parameter) :=
  variables.addVariable parameter.fvarId data

/-- Extend decorated history by an aligned list of function parameters. -/
def addParams
    {VariableData : FVarId → Type u}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history :
      JoinHistory globals limits scope joins}
    (variables :
      VariableHistory VariableData history) :
    {parameters : List (Param .impure)} →
      ParameterVariableData VariableData parameters →
        VariableHistory VariableData
          (history.addParams parameters)
  | [], .nil => variables
  | _ :: _, .cons head tail =>
      (variables.addParam _ head).addParams tail

/--
Every variable admitted by the indexed lexical scope has corresponding
dependent data in the decorated history.
-/
theorem get
    {VariableData : FVarId → Type u}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history :
      JoinHistory globals limits scope joins}
    (variables :
      VariableHistory VariableData history)
    {fvarId : FVarId}
    (inScope : scope.variables fvarId) :
    Nonempty (VariableData fvarId) := by
  induction variables with
  | empty =>
      exact False.elim inScope
  | addVariable variables newVariable data inductionHypothesis =>
      change fvarId = newVariable ∨ _ at inScope
      rcases inScope with identifier_eq | oldVariable
      · subst fvarId
        exact ⟨data⟩
      · exact inductionHypothesis oldVariable
  | addJoin variables declaration bodyReady fresh inductionHypothesis =>
      exact inductionHypothesis inScope

/--
One selected join together with variable data for the exact lexical prefix
captured when that join was declared.
-/
structure Selection
    {VariableData : FVarId → Type u}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins)
    (variables :
      VariableHistory VariableData history)
    (fvarId : FVarId)
    (arity : Nat)
    (declaration : FunDecl .impure) : Type u where
  join :
    JoinHistory.Selection
      (globals := globals) (limits := limits)
      scope joins fvarId arity declaration
  captureVariables :
    VariableHistory VariableData join.captureHistory
  declared :
    history.Declares
      ⟨join.captureScope, join.captureJoins, join.captureHistory⟩ declaration

namespace Selection

end Selection

/--
Look up a lexically visible join and recover dependent variable data for the
exact prefix captured by its declaration.
-/
theorem lookup
    {VariableData : FVarId → Type u}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins)
    (variables :
      VariableHistory VariableData history)
    {fvarId : FVarId}
    {arity : Nat}
    (inScope : scope.joins fvarId arity)
    {declaration : FunDecl .impure}
    (found : joins fvarId = some declaration) :
    Nonempty
      (Selection history variables fvarId arity declaration) := by
  induction variables with
  | empty =>
      exact False.elim inScope
  | addVariable variables newVariable data inductionHypothesis =>
      rcases inductionHypothesis inScope found with ⟨selection⟩
      exact
        ⟨{
          join := selection.join.addVariable newVariable
          captureVariables := selection.captureVariables
          declared := selection.declared
        }⟩
  | @addJoin scope joins history variables newDeclaration bodyReady fresh
      inductionHypothesis =>
      by_cases identifier_eq : fvarId = newDeclaration.fvarId
      · subst fvarId
        have declaration_eq : declaration = newDeclaration := by
          simp only [JoinEnv.insert,
            beq_self_eq_true, ite_true] at found
          exact (Option.some.inj found).symm
        subst declaration
        have arity_eq :
            newDeclaration.params.size = arity := by
          change
            (newDeclaration.fvarId = newDeclaration.fvarId ∧
                arity = newDeclaration.params.size) ∨
              scope.joins newDeclaration.fvarId arity
            at inScope
          rcases inScope with newJoin | oldJoin
          · exact newJoin.2.symm
          · exact False.elim
              (fresh
                (history.joinNamesAccounted
                  newDeclaration.fvarId arity oldJoin))
        exact
          ⟨{
            join := {
              captureScope := scope
              captureJoins := joins
              captureHistory := history
              captureExtends :=
                ScopeExtension.addJoin
                  scope newDeclaration.fvarId
                    newDeclaration.params.size
              captureAgreement :=
                JoinEnv.AgreesOnLexicalJoins.insertFreshRight
                  history.joinNamesAccounted newDeclaration fresh
              declarationId := rfl
              declarationArity := arity_eq
              bodyReady := bodyReady
            }
            captureVariables := variables
            declared := Or.inl ⟨rfl, rfl⟩
          }⟩
      · have oldJoin : scope.joins fvarId arity := by
          change
            (fvarId = newDeclaration.fvarId ∧
                arity = newDeclaration.params.size) ∨
              scope.joins fvarId arity
            at inScope
          exact inScope.elim
            (fun newJoin =>
              False.elim (identifier_eq newJoin.1))
            id
        have oldFound :
            joins fvarId = some declaration := by
          simpa only [JoinEnv.insert,
            beq_false_of_ne identifier_eq,
            Bool.false_eq_true, ite_false] using found
        rcases inductionHypothesis oldJoin oldFound with
          ⟨selection⟩
        exact
          ⟨{
            join :=
              selection.join.addJoin history.joinNamesAccounted
                newDeclaration fresh
            captureVariables := selection.captureVariables
            declared := Or.inr selection.declared
          }⟩

end VariableHistory

end LeanCodegen.EmitC.Simulation
