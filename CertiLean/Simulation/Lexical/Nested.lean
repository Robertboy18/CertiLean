/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Lexical.Blocks

/-!
# The emitted statements of the blocks of a body

`Direct.emitCode` emits a code as one C block, and it emits every join body (as the body of the
join's label) and every `cases` alternative (as an `if` branch or a `switch` arm) by
`Direct.emitCode` again, as a block nested in the first one.

* `SurfaceNested outer inner scope`: `inner` is `outer` or a statement nested in it through
  blocks, labels, `if` branches and `switch` arms, and `scope` lists statements that come before
  it in the enclosing statement lists, so that their declarations are lowered before it;
* `SurfaceNested.trans`: nesting is transitive, and the scopes add up;
* `BlockPosition.emission`: if the body `root` emits, every emitted block `block` of `root`
  emits to a block nested in the statement of `root`, which starts with the declarations of
  `block`; the basic-block and join-point statements at every point `code` of the spine of
  `block` are statements of that block after its declarations, and the declarations of `root`
  are in the scope of the block or are its own;
* `BlockPosition.joinLabel`: the label of a join at a point of the spine of an emitted block is
  nested in the statement of `root`, with the join body's statement as its body, and the
  declarations of the block and of `root` are in its scope;
* `LexicalSpine.joinLabel`: the label of every join that the history at a point of a lexical
  spine declares is nested in the statement of the root body, with the declarations of the root
  body in its scope.

All results hold for every function body, wherever its joins are declared.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF

/--
`SurfaceNested outer inner scope`: `inner` is `outer`, or a statement of a `codeBlock`, of the
body of a `label`, a branch of an `ifThenElse` or a statement of an arm of a `switch` that is
nested in `outer`. `scope` lists statements that come before `inner` in the enclosing statement
lists on the way from `outer` (the `before` part of each list `before ++ body` with `inner` nested
in `body`).
-/
inductive SurfaceNested (outer : Surface.Statement) :
    Surface.Statement → List Surface.Statement → Prop where
  | refl : SurfaceNested outer outer []
  | codeBlock {scope before body : List Surface.Statement} {inner : Surface.Statement} :
      SurfaceNested outer (.codeBlock (before ++ body)) scope → inner ∈ body →
        SurfaceNested outer inner (before ++ scope)
  | label {name : String} {scope before body : List Surface.Statement}
      {inner : Surface.Statement} :
      SurfaceNested outer (.label name (before ++ body)) scope → inner ∈ body →
        SurfaceNested outer inner (before ++ scope)
  | ifThen {style : Surface.IfStyle} {condition : Surface.Expr}
      {thenBranch elseBranch : Surface.Statement} {scope : List Surface.Statement} :
      SurfaceNested outer (.ifThenElse style condition thenBranch elseBranch) scope →
        SurfaceNested outer thenBranch scope
  | ifElse {style : Surface.IfStyle} {condition : Surface.Expr}
      {thenBranch elseBranch : Surface.Statement} {scope : List Surface.Statement} :
      SurfaceNested outer (.ifThenElse style condition thenBranch elseBranch) scope →
        SurfaceNested outer elseBranch scope
  | switchArm {discriminant : Surface.Expr} {arms : List (Option Nat × List Surface.Statement)}
      {arm : Option Nat × List Surface.Statement} {scope before body : List Surface.Statement}
      {inner : Surface.Statement} :
      SurfaceNested outer (.switch discriminant arms) scope → arm ∈ arms →
        arm.2 = before ++ body → inner ∈ body → SurfaceNested outer inner (before ++ scope)

/-- **Nesting is transitive.** A statement nested in `middle` is nested in every statement that
`middle` is nested in, with the statements before it in both scopes. -/
theorem SurfaceNested.trans {outer middle inner : Surface.Statement}
    {outerScope scope : List Surface.Statement} (first : SurfaceNested outer middle outerScope)
    (second : SurfaceNested middle inner scope) :
    SurfaceNested outer inner (scope ++ outerScope) := by
  induction second with
  | refl => exact first
  | codeBlock _ member ih => rw [List.append_assoc]; exact .codeBlock ih member
  | label _ member ih => rw [List.append_assoc]; exact .label ih member
  | ifThen _ ih => exact .ifThen ih
  | ifElse _ ih => exact .ifElse ih
  | switchArm _ armMember arm_eq member ih =>
      rw [List.append_assoc]; exact .switchArm ih armMember arm_eq member

namespace BlockPosition

/-- An emitted code is the block of its declarations, basic block and join points. -/
private theorem emitCode_parts {context : Direct.Context} {code : Code .impure}
    {statement : Surface.Statement}
    (emitted : Direct.emitCode context code = .ok statement) :
    ∃ declarations basicBlock joinPoints,
      Direct.declareVariables context code = .ok declarations ∧
        Direct.emitBasicBlock context code = .ok basicBlock ∧
        Direct.emitJoinPoints context code = .ok joinPoints ∧
        statement = .codeBlock (declarations ++ basicBlock ++ joinPoints) := by
  simp only [Direct.emitCode, Bind.bind, Except.bind, Pure.pure, Except.pure] at emitted
  repeat' split at emitted
  all_goals first
    | contradiction
    | (injection emitted with statement_eq
       exact ⟨_, _, _, by assumption, by assumption, by assumption, statement_eq.symm⟩)

/-- The basic block of a `cases` is its one emitted case statement. -/
private theorem basicBlock_cases {context : Direct.Context} {caseInfo : Cases .impure}
    {basicBlock : List Surface.Statement}
    (emitted : Direct.emitBasicBlock context (.cases caseInfo) = .ok basicBlock) :
    ∃ statement, Direct.emitCases context caseInfo = .ok statement ∧ basicBlock = [statement] := by
  simp only [Direct.emitBasicBlock, Bind.bind, Except.bind, Pure.pure, Except.pure] at emitted
  repeat' split at emitted
  all_goals first
    | contradiction
    | (injection emitted with basicBlock_eq
       exact ⟨_, by assumption, basicBlock_eq.symm⟩)

/-- The join points of a code headed by a join: its label over the join body's statement, then
the join points of the continuation. -/
private theorem joinPoints_jp {context : Direct.Context} {declaration : FunDecl .impure}
    {next : Code .impure} {joinPoints : List Surface.Statement}
    (emitted : Direct.emitJoinPoints context (.jp declaration next) = .ok joinPoints) :
    ∃ body rest, Direct.emitCode context declaration.value = .ok body ∧
      Direct.emitJoinPoints context next = .ok rest ∧
      joinPoints = .label (Direct.binderName declaration.binderName) [body] :: rest := by
  cases declaration
  simp only [Direct.emitJoinPoints, Bind.bind, Except.bind, Pure.pure, Except.pure] at emitted
  repeat' split at emitted
  all_goals first
    | contradiction
    | (injection emitted with joinPoints_eq
       exact ⟨_, _, by assumption, by assumption, joinPoints_eq.symm⟩)

/-- Every alternative of an emitted switch is emitted into a statement of one of its arms. -/
private theorem switchArms_body {context : Direct.Context} {replaceFinal : Bool}
    {alternatives : List (Alt .impure)} {arms : List (Option Nat × List Surface.Statement)}
    (emitted : Direct.emitSwitchArms context replaceFinal alternatives = .ok arms)
    {alt : Alt .impure} (member : alt ∈ alternatives) :
    ∃ body arm, Direct.emitCode context alt.getCode = .ok body ∧ arm ∈ arms ∧ body ∈ arm.2 := by
  match alternatives with
  | [] => cases member
  | [.ctorAlt info code] =>
      cases bodyEmission : Direct.emitCode context code with
      | error error =>
          simp only [Direct.emitSwitchArms, bodyEmission] at emitted
          cases emitted
      | ok body =>
          rcases List.mem_singleton.mp member with rfl
          cases replaceFinal <;>
            simp only [Direct.emitSwitchArms, bodyEmission] at emitted <;>
            injection emitted with arms_eq <;>
            subst arms <;>
            exact ⟨body, _, bodyEmission, .head _, .head _⟩
  | [.default code] =>
      cases bodyEmission : Direct.emitCode context code with
      | error error =>
          simp only [Direct.emitSwitchArms, bodyEmission] at emitted
          cases emitted
      | ok body =>
          rcases List.mem_singleton.mp member with rfl
          simp only [Direct.emitSwitchArms, bodyEmission] at emitted
          injection emitted with arms_eq
          subst arms
          exact ⟨body, _, bodyEmission, .head _, .head _⟩
  | .ctorAlt info code :: next :: alternatives =>
      cases bodyEmission : Direct.emitCode context code with
      | error error =>
          simp only [Direct.emitSwitchArms, bodyEmission] at emitted
          cases emitted
      | ok body =>
          cases restEmission : Direct.emitSwitchArms context replaceFinal (next :: alternatives) with
          | error error =>
              simp only [Direct.emitSwitchArms, bodyEmission, restEmission] at emitted
              cases emitted
          | ok rest =>
              simp only [Direct.emitSwitchArms, bodyEmission, restEmission] at emitted
              injection emitted with arms_eq
              subst arms
              rcases List.mem_cons.mp member with rfl | member
              · exact ⟨body, _, bodyEmission, .head _, .head _⟩
              · obtain ⟨inner, arm, innerEmission, armMember, innerMember⟩ :=
                  switchArms_body restEmission member
                exact ⟨inner, arm, innerEmission, .tail _ armMember, innerMember⟩
  | .default code :: next :: alternatives =>
      cases bodyEmission : Direct.emitCode context code with
      | error error =>
          simp only [Direct.emitSwitchArms, bodyEmission] at emitted
          cases emitted
      | ok body =>
          cases restEmission : Direct.emitSwitchArms context replaceFinal (next :: alternatives) with
          | error error =>
              simp only [Direct.emitSwitchArms, bodyEmission, restEmission] at emitted
              cases emitted
          | ok rest =>
              simp only [Direct.emitSwitchArms, bodyEmission, restEmission] at emitted
              injection emitted with arms_eq
              subst arms
              rcases List.mem_cons.mp member with rfl | member
              · exact ⟨body, _, bodyEmission, .head _, .head _⟩
              · obtain ⟨inner, arm, innerEmission, armMember, innerMember⟩ :=
                  switchArms_body restEmission member
                exact ⟨inner, arm, innerEmission, .tail _ armMember, innerMember⟩

/-- Every alternative of an emitted `cases` is emitted into a statement nested in the case
statement: an `if` branch or a statement of a `switch` arm. -/
private theorem caseAlternatives_body {context : Direct.Context} {tag : Surface.Expr}
    {alternatives : List (Alt .impure)} {statement outer : Surface.Statement}
    (emitted : Direct.emitCaseAlternatives context tag alternatives = .ok statement)
    {alt : Alt .impure} (member : alt ∈ alternatives) {scope : List Surface.Statement}
    (nested : SurfaceNested outer statement scope) :
    ∃ body, Direct.emitCode context alt.getCode = .ok body ∧ SurfaceNested outer body scope := by
  have switchCase
      (switchEmission :
        (do
          let arms ←
            Direct.emitSwitchArms context (Direct.switchReplacesFinal alternatives) alternatives
          return Surface.Statement.switch tag arms) = .ok statement) :
      ∃ body, Direct.emitCode context alt.getCode = .ok body ∧ SurfaceNested outer body scope := by
    cases armsEmission :
        Direct.emitSwitchArms context (Direct.switchReplacesFinal alternatives) alternatives with
    | error error =>
        rw [armsEmission] at switchEmission
        cases switchEmission
    | ok arms =>
        rw [armsEmission] at switchEmission
        injection switchEmission with statement_eq
        subst statement
        obtain ⟨body, arm, bodyEmission, armMember, bodyMember⟩ :=
          switchArms_body armsEmission member
        exact ⟨body, bodyEmission, .switchArm (before := []) nested armMember rfl bodyMember⟩
  match alternatives with
  | [] =>
      exact switchCase (by simpa only [Direct.emitCaseAlternatives] using emitted)
  | [.ctorAlt info code] =>
      exact switchCase (by simpa only [Direct.emitCaseAlternatives] using emitted)
  | [.default code] =>
      exact switchCase (by simpa only [Direct.emitCaseAlternatives] using emitted)
  | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] =>
      cases thenEmission : Direct.emitCode context thenCode with
      | error error =>
          simp only [Direct.emitCaseAlternatives, thenEmission] at emitted
          cases emitted
      | ok thenBranch =>
          cases elseEmission : Direct.emitCode context elseCode with
          | error error =>
              simp only [Direct.emitCaseAlternatives, thenEmission, elseEmission] at emitted
              cases emitted
          | ok elseBranch =>
              cases literalEmission : Direct.natLiteral context info.cidx with
              | error error =>
                  simp only [Direct.emitCaseAlternatives, thenEmission, elseEmission,
                    literalEmission] at emitted
                  cases emitted
              | ok literal =>
                  simp only [Direct.emitCaseAlternatives, thenEmission, elseEmission,
                    literalEmission] at emitted
                  injection emitted with statement_eq
                  subst statement
                  rcases List.mem_cons.mp member with rfl | member
                  · exact ⟨thenBranch, thenEmission, .ifThen nested⟩
                  · rcases List.mem_singleton.mp member with rfl
                    exact ⟨elseBranch, elseEmission, .ifElse nested⟩
  | .ctorAlt info thenCode :: .default elseCode :: [] =>
      cases thenEmission : Direct.emitCode context thenCode with
      | error error =>
          simp only [Direct.emitCaseAlternatives, thenEmission] at emitted
          cases emitted
      | ok thenBranch =>
          cases elseEmission : Direct.emitCode context elseCode with
          | error error =>
              simp only [Direct.emitCaseAlternatives, thenEmission, elseEmission] at emitted
              cases emitted
          | ok elseBranch =>
              cases literalEmission : Direct.natLiteral context info.cidx with
              | error error =>
                  simp only [Direct.emitCaseAlternatives, thenEmission, elseEmission,
                    literalEmission] at emitted
                  cases emitted
              | ok literal =>
                  simp only [Direct.emitCaseAlternatives, thenEmission, elseEmission,
                    literalEmission] at emitted
                  injection emitted with statement_eq
                  subst statement
                  rcases List.mem_cons.mp member with rfl | member
                  · exact ⟨thenBranch, thenEmission, .ifThen nested⟩
                  · rcases List.mem_singleton.mp member with rfl
                    exact ⟨elseBranch, elseEmission, .ifElse nested⟩
  | .default firstCode :: second :: [] =>
      exact switchCase (by simpa only [Direct.emitCaseAlternatives] using emitted)
  | first :: second :: third :: remaining =>
      exact switchCase (by simpa only [Direct.emitCaseAlternatives] using emitted)

/-- Every alternative of an emitted `cases` is emitted into a statement nested in the case
statement. -/
private theorem cases_body {context : Direct.Context} {caseInfo : Cases .impure}
    {statement outer : Surface.Statement}
    (emitted : Direct.emitCases context caseInfo = .ok statement)
    {alt : Alt .impure} (member : alt ∈ caseInfo.alts.toList)
    {scope : List Surface.Statement} (nested : SurfaceNested outer statement scope) :
    ∃ body, Direct.emitCode context alt.getCode = .ok body ∧ SurfaceNested outer body scope := by
  match caseInfo with
  | .mk typeName resultType discriminant ⟨alternatives⟩ =>
      cases tagEmission : Direct.emitTag context discriminant with
      | error error =>
          simp only [Direct.emitCases, tagEmission] at emitted
          cases emitted
      | ok tag =>
          simp only [Direct.emitCases, tagEmission] at emitted
          exact caseAlternatives_body emitted member nested

/-- A code emitted to a statement nested in `outer` is emitted to a block nested in `outer`
that starts with its declarations, after which come its basic block and its join points. -/
private theorem start {context : Direct.Context} {code : Code .impure}
    {outer statement : Surface.Statement} {scope : List Surface.Statement}
    (emitted : Direct.emitCode context code = .ok statement)
    (nested : SurfaceNested outer statement scope) :
    ∃ declarations statements, Direct.declareVariables context code = .ok declarations ∧
      SurfaceNested outer (.codeBlock (declarations ++ statements)) scope ∧
      Direct.emitCode context code = .ok (.codeBlock (declarations ++ statements)) ∧
      (∃ basicBlock, Direct.emitBasicBlock context code = .ok basicBlock ∧
        basicBlock ⊆ statements) ∧
      ∃ joinPoints, Direct.emitJoinPoints context code = .ok joinPoints ∧
        joinPoints ⊆ statements := by
  obtain ⟨declarations, basicBlock, joinPoints, declarationsEmission, basicEmission, joinEmission,
    rfl⟩ := emitCode_parts emitted
  refine ⟨declarations, basicBlock ++ joinPoints, declarationsEmission, ?_, ?_,
    ⟨basicBlock, basicEmission, fun _ member => List.mem_append_left _ member⟩, joinPoints,
    joinEmission, fun _ member => List.mem_append_right _ member⟩
  · simpa only [List.append_assoc] using nested
  · simpa only [List.append_assoc] using emitted

/--
**The emitted blocks of an emitted body are nested in its statement.** If `root` emits to
`rootStatement`, then for every point `code` of the spine of an emitted block `block` of `root`,
`block` emits to a block nested in `rootStatement` that starts with the declarations of `block`,
and the basic block and the join points emitted at `code` are statements of that block after
these declarations. The declarations of `root` are in the scope of that block or are its own.
-/
theorem emission {context : Direct.Context} {root block code : Code .impure}
    (position : BlockPosition context root block code) {rootStatement : Surface.Statement}
    (rootEmission : Direct.emitCode context root = .ok rootStatement) :
    ∃ declarations statements scope, Direct.declareVariables context block = .ok declarations ∧
      SurfaceNested rootStatement (.codeBlock (declarations ++ statements)) scope ∧
      Direct.emitCode context block = .ok (.codeBlock (declarations ++ statements)) ∧
      (∀ rootDeclarations, Direct.declareVariables context root = .ok rootDeclarations →
        rootDeclarations ⊆ declarations ++ scope) ∧
      (∃ basicBlock, Direct.emitBasicBlock context code = .ok basicBlock ∧
        basicBlock ⊆ statements) ∧
      ∃ joinPoints, Direct.emitJoinPoints context code = .ok joinPoints ∧
        joinPoints ⊆ statements := by
  induction position with
  | root =>
      obtain ⟨declarations, statements, declarationsEmission, nested, emitted, basic, joins⟩ :=
        start rootEmission .refl
      refine ⟨declarations, statements, [], declarationsEmission, nested, emitted,
        fun rootDeclarations rootDeclarationsEmission => ?_, basic, joins⟩
      cases Except.ok.inj (rootDeclarationsEmission.symm.trans declarationsEmission)
      exact fun _ member => List.mem_append_left _ member
  | joinBody _ ih =>
      obtain ⟨declarations, statements, scope, -, nested, -, rootIn, -, joinPoints, joinEmission,
        joinMember⟩ := ih
      obtain ⟨body, rest, bodyEmission, -, rfl⟩ := joinPoints_jp joinEmission
      have labelNested :
          SurfaceNested rootStatement (.label _ [body]) (declarations ++ scope) :=
        .codeBlock nested (joinMember (.head _))
      obtain ⟨innerDeclarations, innerStatements, innerEmission, innerNested, emitted, basic,
        joins⟩ := start bodyEmission (.label (before := []) labelNested (.head _))
      exact ⟨innerDeclarations, innerStatements, _, innerEmission, innerNested, emitted,
        fun rootDeclarations rootDeclarationsEmission _ member =>
          List.mem_append_right _ (rootIn rootDeclarations rootDeclarationsEmission member),
        basic, joins⟩
  | alternative _ member ih =>
      obtain ⟨declarations, statements, scope, -, nested, -, rootIn,
        ⟨basicBlock, basicEmission, basicMember⟩, -⟩ := ih
      obtain ⟨statement, casesEmission, rfl⟩ := basicBlock_cases basicEmission
      obtain ⟨body, bodyEmission, bodyNested⟩ :=
        cases_body casesEmission member (.codeBlock nested (basicMember (.head _)))
      obtain ⟨innerDeclarations, innerStatements, innerEmission, innerNested, emitted, basic,
        joins⟩ := start bodyEmission bodyNested
      exact ⟨innerDeclarations, innerStatements, _, innerEmission, innerNested, emitted,
        fun rootDeclarations rootDeclarationsEmission _ member =>
          List.mem_append_right _ (rootIn rootDeclarations rootDeclarationsEmission member),
        basic, joins⟩
  | joinNext _ ih =>
      obtain ⟨declarations, statements, scope, declarationsEmission, nested, blockEmission, rootIn,
        ⟨basicBlock, basicEmission, basicMember⟩, joinPoints, joinEmission, joinMember⟩ := ih
      obtain ⟨body, rest, -, restEmission, rfl⟩ := joinPoints_jp joinEmission
      refine ⟨declarations, statements, scope, declarationsEmission, nested, blockEmission, rootIn,
        ⟨basicBlock, ?_, basicMember⟩, rest, restEmission,
        fun _ member => joinMember (List.mem_cons_of_mem _ member)⟩
      simpa only [Direct.emitBasicBlock] using basicEmission
  | letNext _ notTail ih =>
      obtain ⟨declarations, statements, scope, declarationsEmission, nested, blockEmission, rootIn,
        ⟨basicBlock, basicEmission, basicMember⟩, joinPoints, joinEmission, joinMember⟩ := ih
      refine ⟨declarations, statements, scope, declarationsEmission, nested, blockEmission, rootIn,
        ?_, joinPoints, ?_, joinMember⟩
      · simp only [Bool.not_eq_true] at notTail
        simp only [Direct.emitBasicBlock, notTail, Bool.false_eq_true, ↓reduceIte, Bind.bind,
          Except.bind, Pure.pure, Except.pure] at basicEmission
        repeat' split at basicEmission
        all_goals first
          | contradiction
          | (injection basicEmission with basicBlock_eq
             subst basicBlock_eq
             exact ⟨_, by assumption, fun _ member => basicMember (List.mem_append_right _ member)⟩)
      · simpa only [Direct.emitJoinPoints] using joinEmission
  | objectSetNext _ ih | usizeSetNext _ ih | scalarSetNext _ ih | setTagNext _ ih
  | incrementNext _ ih | decrementNext _ ih | deleteNext _ ih =>
      obtain ⟨declarations, statements, scope, declarationsEmission, nested, blockEmission, rootIn,
        ⟨basicBlock, basicEmission, basicMember⟩, joinPoints, joinEmission, joinMember⟩ := ih
      refine ⟨declarations, statements, scope, declarationsEmission, nested, blockEmission, rootIn,
        ?_, joinPoints, ?_, joinMember⟩
      · simp only [Direct.emitBasicBlock, Bind.bind, Except.bind, Pure.pure,
          Except.pure] at basicEmission
        repeat' split at basicEmission
        all_goals first
          | contradiction
          | exact ⟨basicBlock, basicEmission, basicMember⟩
          | (injection basicEmission with basicBlock_eq
             subst basicBlock_eq
             exact ⟨_, by assumption, fun _ member => basicMember (List.mem_cons_of_mem _ member)⟩)
      · simpa only [Direct.emitJoinPoints] using joinEmission

/-- **The label of a join of an emitted block is nested in the body's statement.** If `root`
emits to `rootStatement`, the label of a join at a point of the spine of an emitted block `block`
of `root` is nested in `rootStatement`, and its body is the statement of the join body. The
declarations of `block` and of `root` are in the scope of the label. -/
theorem joinLabel {context : Direct.Context} {root block next : Code .impure}
    {declaration : FunDecl .impure}
    (position : BlockPosition context root block (.jp declaration next))
    {rootStatement : Surface.Statement}
    (rootEmission : Direct.emitCode context root = .ok rootStatement) :
    ∃ body declarations scope, Direct.emitCode context declaration.value = .ok body ∧
      Direct.declareVariables context block = .ok declarations ∧
      SurfaceNested rootStatement (.label (Direct.binderName declaration.binderName) [body])
        (declarations ++ scope) ∧
      ∀ rootDeclarations, Direct.declareVariables context root = .ok rootDeclarations →
        rootDeclarations ⊆ declarations ++ scope := by
  obtain ⟨declarations, statements, scope, declarationsEmission, nested, -, rootIn, -, joinPoints,
    joinEmission, joinMember⟩ := position.emission rootEmission
  obtain ⟨body, rest, bodyEmission, -, rfl⟩ := joinPoints_jp joinEmission
  exact ⟨body, declarations, scope, bodyEmission, declarationsEmission,
    .codeBlock nested (joinMember (.head _)), rootIn⟩

end BlockPosition

/-- **The label of every join of a lexical spine is nested in the root's statement.** If the
root body emits to `rootStatement`, the label of every join `declared` that the history at a
point of the lexical spine at `root` declares is nested in `rootStatement`, its body is the
statement of the join body, and the declarations of the root body are in its scope. -/
theorem LexicalSpine.joinLabel
    {context : Direct.Context}
    {root : LexicalRoot}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {code : Code .impure}
    (spine : LexicalSpine (some root) history code)
    {capture : Σ scope joins, JoinHistory globals limits scope joins}
    {declared : FunDecl .impure}
    (declares : history.Declares capture declared)
    {rootStatement : Surface.Statement}
    (rootEmission : Direct.emitCode context root.body = .ok rootStatement) :
    ∃ body labelScope, Direct.emitCode context declared.value = .ok body ∧
      SurfaceNested rootStatement (.label (Direct.binderName declared.binderName) [body])
        labelScope ∧
      ∀ rootDeclarations, Direct.declareVariables context root.body = .ok rootDeclarations →
        rootDeclarations ⊆ labelScope := by
  obtain ⟨_, _, position⟩ := spine.blockPosition (context := context) declares
  obtain ⟨body, _, _, bodyEmission, -, nested, rootIn⟩ := position.joinLabel rootEmission
  exact ⟨body, _, bodyEmission, nested, rootIn⟩

end CertiLean.EmitC.Simulation
