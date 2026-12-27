/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Lexical.History

/-!
# Lexical spines of join histories

A `JoinHistory` records how a lexical join environment was built, but
not from which function body. `LexicalSpine root history code` ties the history
at `code` to the body of `root`: `code` is reached from the root body, entered
with the history of its parameters, through let continuations, join
declarations and their bodies, selected `cases` arms and the continuations of
the impure update instructions, and `history` is the history built along that
path. The unanchored root `none` imposes no constraint.

`LexicalSpine.declares` is the use of a spine: every join declared by the
history at a spine point is declared at a spine point `.jp declaration next`
whose history is the captured prefix. `LexicalSpine.joinBody` moves the spine
into the body of such a selected join.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF

/-- The parameters and body of one generated function, the root of a spine. -/
structure LexicalRoot where
  /-- The function parameters, bound before the body. -/
  parameters : List (Param .impure)
  /-- The function body. -/
  body : Code .impure

/--
`LexicalSpine root history code`: under the root `some root`, `code` is
reached from `root.body`, entered with the parameter history of
`root.parameters`, and `history` is the lexical history built along the path.
Under the root `none` every history and code are related.
-/
inductive LexicalSpine
    {globals : GlobalInfo}
    {limits : RuntimeLimits} :
    Option LexicalRoot →
      {scope : Scope} →
        {joins : JoinEnv} →
          JoinHistory globals limits scope joins →
            Code .impure → Prop where
  | unanchored
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {code : Code .impure} :
      LexicalSpine none history code
  | root
      (root : LexicalRoot) :
      LexicalSpine (some root)
        (JoinHistory.empty.addParams root.parameters) root.body
  | letNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {declaration : LetDecl .impure}
      {next : Code .impure} :
      LexicalSpine root history (.let declaration next) →
        LexicalSpine root (history.addVariable declaration.fvarId) next
  | joinPointNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {declaration : FunDecl .impure}
      {next : Code .impure}
      (bodyReady :
        CodeReady globals limits
          (scope.addParams declaration.params.toList) declaration.value)
      (fresh : scope.Fresh declaration.fvarId) :
      LexicalSpine root history (.jp declaration next) →
        LexicalSpine root (history.addJoin declaration bodyReady fresh) next
  | joinPointBody
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {declaration : FunDecl .impure}
      {next : Code .impure} :
      LexicalSpine root history (.jp declaration next) →
        LexicalSpine root (history.addParams declaration.params.toList)
          declaration.value
  | casesSelected
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {caseInfo : Cases .impure}
      {tag : Nat}
      {body : Code .impure} :
      LexicalSpine root history (.cases caseInfo) →
        selectAlt? tag caseInfo.alts.toList = some body →
          LexicalSpine root history body
  | objectSetNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {objectId : FVarId}
      {index : Nat}
      {value : Arg .impure}
      {next : Code .impure} :
      LexicalSpine root history (.oset objectId index value next) →
        LexicalSpine root history next
  | usizeSetNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {objectId valueId : FVarId}
      {index : Nat}
      {next : Code .impure} :
      LexicalSpine root history (.uset objectId index valueId next) →
        LexicalSpine root history next
  | scalarSetNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {objectId valueId : FVarId}
      {wordIndex offset : Nat}
      {type : Expr}
      {next : Code .impure} :
      LexicalSpine root history
          (.sset objectId wordIndex offset valueId type next) →
        LexicalSpine root history next
  | setTagNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {objectId : FVarId}
      {tag : Nat}
      {next : Code .impure} :
      LexicalSpine root history (.setTag objectId tag next) →
        LexicalSpine root history next
  | incrementNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {objectId : FVarId}
      {count : Nat}
      {check persistent : Bool}
      {next : Code .impure} :
      LexicalSpine root history (.inc objectId count check persistent next) →
        LexicalSpine root history next
  | decrementNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {objectId : FVarId}
      {count : Nat}
      {check persistent : Bool}
      {objects : Option Nat}
      {next : Code .impure} :
      LexicalSpine root history
          (.dec objectId count check persistent objects next) →
        LexicalSpine root history next
  | deleteNext
      {root : Option LexicalRoot}
      {scope : Scope}
      {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins}
      {objectId : FVarId}
      {next : Code .impure} :
      LexicalSpine root history (.del objectId next) →
        LexicalSpine root history next

namespace LexicalSpine

/--
Every join declared by the history at a spine point is declared at a spine
point `.jp declaration next` whose history is the captured prefix.
-/
theorem declares
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {root : Option LexicalRoot}
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {code : Code .impure}
    (spine : LexicalSpine root history code)
    {capture :
      Σ scope joins, JoinHistory globals limits scope joins}
    {declaration : FunDecl .impure}
    (declared : history.Declares capture declaration) :
    ∃ next, LexicalSpine root capture.2.2 (.jp declaration next) := by
  induction spine with
  | unanchored =>
      exact ⟨.unreach default, .unanchored⟩
  | root root =>
      exact False.elim
        (JoinHistory.not_declares_empty_addParams
          root.parameters declared)
  | letNext _ inductionHypothesis =>
      exact inductionHypothesis declared
  | @joinPointNext _ _ _ history newDeclaration next _ _ previous
      inductionHypothesis =>
      rcases declared with ⟨capture_eq, declaration_eq⟩ | declared
      · subst capture_eq
        subst declaration_eq
        exact ⟨next, previous⟩
      · exact inductionHypothesis declared
  | @joinPointBody _ _ _ history newDeclaration _ _ inductionHypothesis =>
      exact inductionHypothesis
        (JoinHistory.declares_addParams history
          newDeclaration.params.toList declared)
  | casesSelected _ _ inductionHypothesis =>
      exact inductionHypothesis declared
  | objectSetNext _ inductionHypothesis =>
      exact inductionHypothesis declared
  | usizeSetNext _ inductionHypothesis =>
      exact inductionHypothesis declared
  | scalarSetNext _ inductionHypothesis =>
      exact inductionHypothesis declared
  | setTagNext _ inductionHypothesis =>
      exact inductionHypothesis declared
  | incrementNext _ inductionHypothesis =>
      exact inductionHypothesis declared
  | decrementNext _ inductionHypothesis =>
      exact inductionHypothesis declared
  | deleteNext _ inductionHypothesis =>
      exact inductionHypothesis declared

/--
The body of a join declared by the history at a spine point is a spine point,
with the captured prefix extended by the join parameters.
-/
theorem joinBody
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {root : Option LexicalRoot}
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {code : Code .impure}
    (spine : LexicalSpine root history code)
    {capture :
      Σ scope joins, JoinHistory globals limits scope joins}
    {declaration : FunDecl .impure}
    (declared : history.Declares capture declaration) :
    LexicalSpine root (capture.2.2.addParams declaration.params.toList)
      declaration.value := by
  rcases spine.declares declared with ⟨_, declaration_spine⟩
  exact declaration_spine.joinPointBody

end LexicalSpine

/--
`CodeJoinFree code`: `code` contains no join declaration, in any continuation
or `cases` alternative.
-/
inductive CodeJoinFree : Code .impure → Prop where
  | letDecl
      {declaration : LetDecl .impure}
      {next : Code .impure} :
      CodeJoinFree next → CodeJoinFree (.let declaration next)
  | jump
      {fvarId : FVarId}
      {arguments : Array (Arg .impure)} :
      CodeJoinFree (.jmp fvarId arguments)
  | cases
      {caseInfo : Cases .impure} :
      (∀ alt ∈ caseInfo.alts.toList, CodeJoinFree alt.getCode) →
        CodeJoinFree (.cases caseInfo)
  | returnValue
      {fvarId : FVarId} :
      CodeJoinFree (.return fvarId)
  | unreachable
      {type : Expr} :
      CodeJoinFree (.unreach type)
  | objectSet
      {objectId : FVarId}
      {index : Nat}
      {value : Arg .impure}
      {next : Code .impure} :
      CodeJoinFree next → CodeJoinFree (.oset objectId index value next)
  | usizeSet
      {objectId valueId : FVarId}
      {index : Nat}
      {next : Code .impure} :
      CodeJoinFree next → CodeJoinFree (.uset objectId index valueId next)
  | scalarSet
      {objectId valueId : FVarId}
      {wordIndex offset : Nat}
      {type : Expr}
      {next : Code .impure} :
      CodeJoinFree next →
        CodeJoinFree (.sset objectId wordIndex offset valueId type next)
  | setTag
      {objectId : FVarId}
      {tag : Nat}
      {next : Code .impure} :
      CodeJoinFree next → CodeJoinFree (.setTag objectId tag next)
  | increment
      {objectId : FVarId}
      {count : Nat}
      {check persistent : Bool}
      {next : Code .impure} :
      CodeJoinFree next →
        CodeJoinFree (.inc objectId count check persistent next)
  | decrement
      {objectId : FVarId}
      {count : Nat}
      {check persistent : Bool}
      {objects : Option Nat}
      {next : Code .impure} :
      CodeJoinFree next →
        CodeJoinFree (.dec objectId count check persistent objects next)
  | delete
      {objectId : FVarId}
      {next : Code .impure} :
      CodeJoinFree next → CodeJoinFree (.del objectId next)

/-- The alternative selected from a join-free `cases` is join-free. -/
theorem CodeJoinFree.selected
    {caseInfo : Cases .impure}
    {tag : Nat}
    {body : Code .impure}
    (joinFree : CodeJoinFree (.cases caseInfo))
    (selection : selectAlt? tag caseInfo.alts.toList = some body) :
    CodeJoinFree body := by
  cases joinFree with
  | cases alternatives =>
      obtain ⟨alt, member, rfl⟩ := selectAlt?_mem selection
      exact alternatives alt member

namespace LexicalSpine

/--
If the root body is one join declaration whose body and continuation are
join-free, every join declared by the history at a spine point is that
declaration, captured with the history of the root parameters.
-/
theorem declares_eq_of_singleJoin
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {root : LexicalRoot}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (body_eq : root.body = .jp declaration next)
    (nextJoinFree : CodeJoinFree next)
    (valueJoinFree : CodeJoinFree declaration.value)
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {code : Code .impure}
    (spine : LexicalSpine (some root) history code)
    {capture :
      Σ scope joins, JoinHistory globals limits scope joins}
    {declared : FunDecl .impure}
    (declares : history.Declares capture declared) :
    declared = declaration ∧
      capture =
        ⟨_, _, JoinHistory.empty.addParams root.parameters⟩ := by
  have invariant :
      ∀ {anchor : Option LexicalRoot}
        {scope : Scope}
        {joins : JoinEnv}
        {history : JoinHistory globals limits scope joins}
        {code : Code .impure},
        LexicalSpine anchor history code →
          anchor = some root →
            (∀ {capture :
                Σ scope joins, JoinHistory globals limits scope joins}
                {declared : FunDecl .impure},
                history.Declares capture declared →
                  declared = declaration ∧
                    capture =
                      ⟨_, _,
                        JoinHistory.empty.addParams
                          root.parameters⟩) ∧
              ((code = root.body ∧
                  (⟨_, _, history⟩ :
                      Σ scope joins,
                        JoinHistory globals limits scope joins) =
                    ⟨_, _,
                      JoinHistory.empty.addParams root.parameters⟩) ∨
                CodeJoinFree code) := by
    intro anchor scope joins history code spine
    induction spine with
    | unanchored =>
        intro anchor_eq
        cases anchor_eq
    | root root' =>
        intro anchor_eq
        cases anchor_eq
        exact
          ⟨fun declares =>
            False.elim
              (JoinHistory.not_declares_empty_addParams _ declares),
            Or.inl ⟨rfl, rfl⟩⟩
    | letNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | letDecl joinFree => exact joinFree
    | joinPointNext _ _ _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        rcases located with ⟨code_eq, history_eq⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
          refine ⟨?_, Or.inr nextJoinFree⟩
          intro capture declared declares
          rcases declares with ⟨capture_eq, declared_eq⟩ | declares
          · exact ⟨declared_eq.symm, capture_eq.symm.trans history_eq⟩
          · exact declaresEq declares
        · cases joinFree
    | joinPointBody _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
          exact
            ⟨fun declares =>
              declaresEq
                (JoinHistory.declares_addParams _ _ declares),
              Or.inr valueJoinFree⟩
        · cases joinFree
    | casesSelected _ selection inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · exact joinFree.selected selection
    | objectSetNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | objectSet joinFree => exact joinFree
    | usizeSetNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | usizeSet joinFree => exact joinFree
    | scalarSetNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | scalarSet joinFree => exact joinFree
    | setTagNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | setTag joinFree => exact joinFree
    | incrementNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | increment joinFree => exact joinFree
    | decrementNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | decrement joinFree => exact joinFree
    | deleteNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresEq, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresEq declares, Or.inr ?_⟩
        rcases located with ⟨code_eq, _⟩ | joinFree
        · rw [body_eq] at code_eq
          cases code_eq
        · cases joinFree with
          | delete joinFree => exact joinFree
  exact (invariant spine rfl).1 declares

end LexicalSpine

end CertiLean.EmitC.Simulation
