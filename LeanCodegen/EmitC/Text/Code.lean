/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Text.Block

/-!
# Rendered text of complete code blocks

The C text of whole function bodies. `declarations?` lists the variable
declarations the emitter places at the top of a code block (let binders up to a tail
call, and join parameters), and `declareVariables_text` matches it with
`Direct.declareVariables`. The mutual functions `switchArmsFull?`,
`caseAlternativesFull?`, `casesFull?`, `basicBlockFull?`,
`joinPointsFull?` and `codeFull?` give the text of a code block with
nested case bodies and join-point labels: its declarations, then its basic block, then
its join points.

A family of `noCodeDeclarationPrefix` lemmas shows that no emitted basic block begins
with an uninitialized declaration the code-block renderer would fold into the
declaration prefix, and `emitBasicBlock_nonempty` shows emitted basic blocks are never
empty. The closing mutual theorems, ending in `emitCodeFull_text`, prove that the
Surface C from `Direct.emitCode` renders exactly to `codeFull?`.
-/

namespace LeanCodegen.EmitC.ConstructorCorrespondence

open Lean

open Lean.Compiler.LCNF

/-- The (Surface-C type, binder name) pairs of `parameters`, in order; `none` if some parameter type has no Surface-C
type. -/
def parameterDeclarations? :
    List (Param .impure) →
      Option (List (Surface.CType × String))
  | [] =>
      some []
  | parameter :: parameters => do
      let type ← resultValue?
        (Direct.ofImpureType parameter.type)
      let rest ← parameterDeclarations? parameters
      pure ((type, Direct.binderName parameter.binderName) :: rest)

/-- The (type, name) pairs of the variables declared at the top of the code block `code`: its let binders before a tail
call and the parameters of its join points, skipping `inc`, `dec`, `del`, `setTag`, `sset`, `uset` and `oset` and
stopping at `cases`, `return`, `jmp` or `unreach`; `none` if some type has no Surface-C type. -/
def declarations?
    (context : Direct.Context) :
    Code .impure → Option (List (Surface.CType × String))
  | code@(.let declaration next) =>
      if Direct.isTailCall context code then
        some []
      else do
        let type ← resultValue?
          (Direct.ofImpureType declaration.type)
        let rest ← declarations? context next
        pure
          ((type, Direct.binderName declaration.binderName) :: rest)
  | .jp declaration next => do
      let declarations ←
        parameterDeclarations?
          declaration.params.toList
      let rest ← declarations? context next
      return declarations ++ rest
  | .del (k := next) ..
  | .dec (k := next) ..
  | .inc (k := next) ..
  | .setTag (k := next) ..
  | .sset (k := next) ..
  | .uset (k := next) ..
  | .oset (k := next) .. =>
      declarations? context next
  | .cases ..
  | .return ..
  | .jmp ..
  | .unreach .. =>
      some []

termination_by code => 6 * sizeOf code
decreasing_by all_goals decreasing_tactic

/-- If declaring each of `parameters` as an automatic uninitialized variable succeeds with `statements`, then
`parameterDeclarations? parameters` is some `declarations` with
`statements = Surface.Statement.codeDeclarations declarations`. -/
theorem parameterDeclarations_text
    {parameters : List (Param .impure)}
    {statements : List Surface.Statement}
    (hemitted :
      parameters.mapM (fun parameter => do
        return Surface.Statement.declare .automatic
          (← Direct.ofImpureType parameter.type)
          (Direct.binderName parameter.binderName) none) =
        .ok statements) :
    ∃ declarations,
      parameterDeclarations? parameters =
        some declarations ∧
      statements =
        Surface.Statement.codeDeclarations declarations := by
  induction parameters generalizing statements with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure] at hemitted
      injection hemitted with hequal
      subst statements
      exact ⟨[], rfl, rfl⟩
  | cons parameter parameters inductionHypothesis =>
      cases htype :
          Direct.ofImpureType parameter.type with
      | error error =>
          simp only [List.mapM_cons, htype, Bind.bind,
            Except.bind] at hemitted
          cases hemitted
      | ok type =>
          cases hrest :
              parameters.mapM (fun parameter => do
                return Surface.Statement.declare .automatic
                  (← Direct.ofImpureType parameter.type)
                  (Direct.binderName parameter.binderName)
                  none) with
          | error error =>
              simp only [List.mapM_cons, htype, Bind.bind,
                Except.bind, pure, Except.pure] at hemitted
              erw [hrest] at hemitted
              simp only at hemitted
              cases hemitted
          | ok rest =>
              simp only [List.mapM_cons, htype, Bind.bind,
                Except.bind, pure, Except.pure] at hemitted
              erw [hrest] at hemitted
              simp only at hemitted
              injection hemitted with hequal
              subst statements
              obtain ⟨declarations, hproduction, hstatements⟩ :=
                inductionHypothesis hrest
              refine
                ⟨(type,
                    Direct.binderName parameter.binderName) ::
                    declarations, ?_, ?_⟩
              · simp [parameterDeclarations?, resultValue?,
                  htype, hproduction]
              · simp [Surface.Statement.codeDeclarations,
                  hstatements]

/--
Every source parameter represented by a successful declaration
traversal occurs with the exact surface type emitted for that parameter.
-/
theorem parameterDeclarations_member
    {parameters : List (Param .impure)}
    {parameter : Param .impure}
    {declarations : List (Surface.CType × String)}
    (hproduction :
      parameterDeclarations? parameters =
        some declarations)
    (member : parameter ∈ parameters) :
    ∃ surfaceType,
      Direct.ofImpureType parameter.type = .ok surfaceType ∧
        (surfaceType, Direct.binderName parameter.binderName) ∈
          declarations := by
  induction parameters generalizing declarations with
  | nil =>
      simp at member
  | cons head parameters inductionHypothesis =>
      cases htype :
          Direct.ofImpureType head.type with
      | error error =>
          simp [parameterDeclarations?, resultValue?,
            htype] at hproduction
      | ok headType =>
          cases hrest :
              parameterDeclarations? parameters with
          | none =>
              simp [parameterDeclarations?, resultValue?,
                htype, hrest] at hproduction
          | some rest =>
              simp [parameterDeclarations?, resultValue?,
                htype, hrest] at hproduction
              subst declarations
              simp only [List.mem_cons] at member
              rcases member with member | member
              · subst parameter
                exact ⟨headType, htype, List.mem_cons_self⟩
              · obtain ⟨surfaceType, typeEmission,
                    declarationMember⟩ :=
                  inductionHypothesis hrest member
                exact
                  ⟨surfaceType, typeEmission,
                    by simp [declarationMember]⟩

/-- If `Direct.declareVariables context code` succeeds with `statements`, then `declarations? context code` is some
`declarations` with `statements = Surface.Statement.codeDeclarations declarations`. -/
theorem declareVariables_text
    {context : Direct.Context}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.declareVariables context code = .ok statements) :
    ∃ declarations,
      declarations? context code = some declarations ∧
      statements =
        Surface.Statement.codeDeclarations declarations := by
  match code with
  | .let declaration next =>
      by_cases htail :
          Direct.isTailCall context (.let declaration next)
      · simp only [Direct.declareVariables, htail, ite_true]
          at hemitted
        injection hemitted with hequal
        subst statements
        exact ⟨[], by simp [declarations?, htail], rfl⟩
      · cases htype :
            Direct.ofImpureType declaration.type with
        | error error =>
            simp only [Direct.declareVariables, htail,
              htype, Bind.bind, Except.bind] at hemitted
            cases hemitted
        | ok type =>
            cases hrest :
                Direct.declareVariables context next with
            | error error =>
                simp only [Direct.declareVariables, htail,
                  htype, hrest, Bind.bind, Except.bind]
                  at hemitted
                cases hemitted
            | ok rest =>
                simp only [Direct.declareVariables, htail,
                  htype, hrest, Bind.bind, Except.bind,
                  pure, Except.pure] at hemitted
                injection hemitted with hequal
                subst statements
                obtain
                  ⟨declarations, hproduction, hstatements⟩ :=
                    declareVariables_text hrest
                refine
                  ⟨(type,
                      Direct.binderName declaration.binderName) ::
                      declarations, ?_, ?_⟩
                · simp [declarations?, htail,
                    resultValue?, htype, hproduction]
                · simp [Surface.Statement.codeDeclarations,
                    hstatements]
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      cases hdeclarations :
          declaration.params.toList.mapM
            (fun parameter => do
              return Surface.Statement.declare .automatic
                (← Direct.ofImpureType parameter.type)
                (Direct.binderName parameter.binderName)
                none) with
      | error error =>
          simp only [Direct.declareVariables, Bind.bind,
            Except.bind] at hemitted
          erw [hdeclarations] at hemitted
          simp only at hemitted
          cases hemitted
      | ok declarationStatements =>
          cases hrest :
              Direct.declareVariables context next with
          | error error =>
              simp only [Direct.declareVariables, Bind.bind,
                Except.bind] at hemitted
              erw [hdeclarations, hrest] at hemitted
              simp only at hemitted
              cases hemitted
          | ok rest =>
              simp only [Direct.declareVariables, Bind.bind,
                Except.bind] at hemitted
              erw [hdeclarations, hrest] at hemitted
              simp only [pure, Except.pure] at hemitted
              injection hemitted with hequal
              subst statements
              obtain
                ⟨declarations, hdeclaration,
                  hdeclarationStatements⟩ :=
                    parameterDeclarations_text hdeclarations
              obtain ⟨restDeclarations, hrestEmitted,
                  hrestStatements⟩ :=
                declareVariables_text hrest
              refine
                ⟨declarations ++ restDeclarations, ?_, ?_⟩
              · simp [declarations?,
                  hdeclaration, hrestEmitted]
              · simp [Surface.Statement.codeDeclarations,
                  hdeclarationStatements, hrestStatements,
                  List.map_append]
  | .jmp fvarId arguments =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      exact ⟨[], by simp [declarations?], rfl⟩
  | .cases cases =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      exact ⟨[], by simp [declarations?], rfl⟩
  | .return fvarId =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      exact ⟨[], by simp [declarations?], rfl⟩
  | .unreach type =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      exact ⟨[], by simp [declarations?], rfl⟩
  | .oset objectId index argument next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext
  | .uset objectId index valueId next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext
  | .sset objectId wordIndex offset valueId type next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext
  | .setTag fvarId tag next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext
  | .inc fvarId count check persistent next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext
  | .dec fvarId count check persistent objects next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext
  | .del fvarId next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext

termination_by 6 * sizeOf code
decreasing_by all_goals decreasing_tactic

mutual

  def switchArmsFull?
      (context : Direct.Context) :
      Bool → List (Alt .impure) → Option String
    | _, [] =>
        some ""
    | replaceFinal, [.ctorAlt info code] => do
        let body ← codeFull? context code
        if replaceFinal then
          return "default: \n" ++ body
        else
          return "case " ++ toString info.cidx ++ ":\n" ++ body
    | _, [.default code] => do
        let body ← codeFull? context code
        return "default: \n" ++ body
    | replaceFinal,
        .ctorAlt info code :: next :: alternatives => do
        let body ← codeFull? context code
        let rest ←
          switchArmsFull? context replaceFinal
            (next :: alternatives)
        return "case " ++ toString info.cidx ++ ":\n" ++
          body ++ rest
    | replaceFinal,
        .default code :: next :: alternatives => do
        let body ← codeFull? context code
        let rest ←
          switchArmsFull? context replaceFinal
            (next :: alternatives)
        return "default: \n" ++ body ++ rest

  termination_by _ alternatives =>
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  def caseAlternativesFull?
      (context : Direct.Context) (tag : String) :
      List (Alt .impure) → Option String
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] => do
        let thenBranch ← codeFull? context thenCode
        let elseBranch ← codeFull? context elseCode
        let _ ← resultValue?
          (Direct.natLiteral context info.cidx)
        return "if (" ++ tag ++ " == " ++ toString info.cidx ++
          ")\n" ++ thenBranch ++ "else\n" ++ elseBranch
    | .ctorAlt info thenCode :: .default elseCode :: [] => do
        let thenBranch ← codeFull? context thenCode
        let elseBranch ← codeFull? context elseCode
        let _ ← resultValue?
          (Direct.natLiteral context info.cidx)
        return "if (" ++ tag ++ " == " ++ toString info.cidx ++
          ")\n" ++ thenBranch ++ "else\n" ++ elseBranch
    | alternatives => do
        let arms ←
          switchArmsFull? context
            (Direct.switchReplacesFinal alternatives) alternatives
        return "switch(" ++ tag ++ ")\n{\n" ++ arms ++ "}\n"

  termination_by alternatives =>
    6 * sizeOf alternatives + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  def casesFull?
      (context : Direct.Context) :
      Cases .impure → Option String
    | .mk _ _ discriminant ⟨alternatives⟩ => do
        let value ← resultValue? (context.local discriminant)
        let some type := context.localType discriminant
          | none
        caseAlternativesFull? context
          (emittedTag value type) alternatives

  termination_by cases =>
    6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  def basicBlockFull?
      (context : Direct.Context) :
      Code .impure → Option String
    | .jp (k := next) .. =>
        basicBlockFull? context next
    | code@(.let declaration next) =>
        if Direct.isTailCall context code then
          tailCall? context declaration
        else do
          let declarationText ←
            let? context declaration
          let nextText ←
            basicBlockFull? context next
          return declarationText ++ nextText
    | .inc fvarId count check persistent next =>
        if persistent then
          basicBlockFull? context next
        else do
          let value ← resultValue? (context.local fvarId)
          let _ ← resultValue?
            (Direct.emitIncrement context fvarId count check)
          let nextText ←
            basicBlockFull? context next
          return emittedIncrement value.render count check ++
            nextText
    | .dec fvarId count check persistent objects next =>
        if persistent then
          basicBlockFull? context next
        else do
          let value ← resultValue? (context.local fvarId)
          let _ ← resultValue?
            (Direct.emitDecrement
              context fvarId count check objects)
          let nextText ←
            basicBlockFull? context next
          return emittedDecrement value.render check objects ++
            nextText
    | .del fvarId next => do
        let value ← resultValue? (context.local fvarId)
        let nextText ← basicBlockFull? context next
        return delete value.render ++ nextText
    | .setTag fvarId tag next => do
        let value ← resultValue? (context.local fvarId)
        let _ ← resultValue? (Direct.natLiteral context tag)
        let nextText ← basicBlockFull? context next
        return setTag value.render tag ++ nextText
    | .oset objectId index argument next => do
        let object ← resultValue? (context.local objectId)
        let value ← resultValue?
          (Direct.emitArg context argument)
        let _ ← resultValue? (Direct.natLiteral context index)
        let nextText ← basicBlockFull? context next
        return objectSet
            object.render index value.render ++ nextText
    | .uset objectId index valueId next => do
        let object ← resultValue? (context.local objectId)
        let value ← resultValue? (context.local valueId)
        let _ ← resultValue? (Direct.natLiteral context index)
        let nextText ← basicBlockFull? context next
        return uSizeSet
            object.render index value.render ++ nextText
    | .sset objectId wordIndex offset valueId type next => do
        let object ← resultValue? (context.local objectId)
        let value ← resultValue? (context.local valueId)
        let operation ← Direct.scalarUpdateName? type
        let _ ← resultValue?
          (Direct.offsetExpression context wordIndex offset)
        let _ ← resultValue?
          (Direct.emitScalarUpdate
            context objectId wordIndex offset valueId type)
        let nextText ← basicBlockFull? context next
        return scalarUpdate operation object.render
            (Correspondence.emittedOffsetExpression
              wordIndex offset)
            value.render ++ nextText
    | .cases cases =>
        casesFull? context cases
    | .return fvarId => do
        let value ← resultValue? (context.local fvarId)
        return "return " ++ value.render ++ ";\n"
    | .jmp fvarId arguments => do
        let some join := context.joinInfo fvarId
          | none
        if arguments.size != join.params.size then
          none
        else do
          let values ← resultValue?
            (Direct.emitArgs context arguments)
          let _ ← resultValue?
            ((join.params.toList.zip values).mapM
              (fun assignment => do
                return Surface.Statement.assign
                  (← Direct.parameterExpression assignment.1)
                  assignment.2))
          return emittedJump join values
    | .unreach .. =>
        some "lean_internal_panic_unreachable();\n"

  termination_by code =>
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  def joinPointsFull?
      (context : Direct.Context) :
      Code .impure → Option String
    | .jp (.mk _ name _ _ bodyCode) next => do
        let body ← codeFull? context bodyCode
        let rest ← joinPointsFull? context next
        return Direct.binderName name ++ ":\n" ++ body ++ rest
    | .let (k := next) ..
    | .del (k := next) ..
    | .dec (k := next) ..
    | .inc (k := next) ..
    | .setTag (k := next) ..
    | .sset (k := next) ..
    | .uset (k := next) ..
    | .oset (k := next) .. =>
        joinPointsFull? context next
    | .cases ..
    | .return ..
    | .jmp ..
    | .unreach .. =>
        some ""

  termination_by code =>
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  def codeFull?
      (context : Direct.Context)
      (code : Code .impure) : Option String := do
    let declarations ← declarations? context code
    let basicBlock ← basicBlockFull? context code
    let joinPoints ← joinPointsFull? context code
    return "{\n" ++
      Surface.Statement.renderCodeDeclarationList declarations ++
      (if declarations.isEmpty then "" else "\n") ++
      basicBlock ++ joinPoints ++ "}\n"

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

/-- The statements emitted by `Direct.emitLet` satisfy `Surface.Statement.noCodeDeclarationPrefix`: they do not begin
with an automatic uninitialized declaration. -/
theorem emitLet_noCodeDeclarationPrefix
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.noCodeDeclarationPrefix statements := by
  cases statements with
  | nil =>
      trivial
  | cons statement statements =>
      cases statement <;> try trivial
      case declare storage type name initializer =>
        cases storage <;> cases initializer <;> try trivial
        simp only [Surface.Statement.noCodeDeclarationPrefix]
        simp only [Direct.emitLet] at hemitted
        repeat' first
          | split at hemitted
          | simp_all [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
              Direct.emitPartialApplication,
              Direct.emitClosureApplication,
              Direct.emitLiteral, Direct.assignment]
        all_goals
          simp only [Bind.bind, Except.bind, Functor.map,
            Except.map] at hemitted
          repeat' first
            | split at hemitted
            | simp_all

/-- `Direct.emitLet` never succeeds with an empty statement list. -/
theorem emitLet_nonempty
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    statements ≠ [] := by
  cases statements with
  | nil =>
      simp only [Direct.emitLet] at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
            Direct.emitPartialApplication,
            Direct.emitClosureApplication,
            Direct.emitLiteral, Direct.assignment]
      all_goals
        simp only [Bind.bind, Except.bind, Functor.map,
          Except.map] at hemitted
        repeat' first
          | split at hemitted
          | simp_all
  | cons statement statements =>
      simp

/-- If `left` is nonempty and satisfies `Surface.Statement.noCodeDeclarationPrefix`, then so does `left ++ right`. -/
theorem noCodeDeclarationPrefix_append_of_left
    {left right : List Surface.Statement}
    (hleft : Surface.Statement.noCodeDeclarationPrefix left)
    (hnonempty : left ≠ []) :
    Surface.Statement.noCodeDeclarationPrefix (left ++ right) := by
  cases left with
  | nil =>
      exact False.elim (hnonempty rfl)
  | cons statement statements =>
      cases statement <;> try trivial
      case declare storage type name initializer =>
        cases storage <;> cases initializer <;>
          simp_all [Surface.Statement.noCodeDeclarationPrefix]

/-- If `triples.filterMapM emitTailAssignment` succeeds with `statements`, then `statements ++ [.goto "_start"]`
satisfies `Surface.Statement.noCodeDeclarationPrefix`. -/
theorem tailAssignments_noCodeDeclarationPrefix
    {triples : List TailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailAssignment = .ok statements) :
    Surface.Statement.noCodeDeclarationPrefix
      (statements ++ [.goto "_start"]) := by
  induction triples generalizing statements with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure]
        at hemitted
      injection hemitted with hequal
      subst statements
      trivial
  | cons triple triples inductionHypothesis =>
      rcases triple with ⟨⟨parameter, argument⟩, surfaceArgument⟩
      cases hsame :
          Direct.parameterEqualsArgument parameter argument with
      | true =>
          simp only [List.filterMapM_cons, emitTailAssignment,
            hsame, ite_true, pure, Bind.bind, Pure.pure,
            Except.bind, Except.pure] at hemitted
          exact inductionHypothesis hemitted
      | false =>
          cases hparameter :
              Direct.parameterExpression parameter with
          | error error =>
              simp only [List.filterMapM_cons,
                emitTailAssignment, hsame, hparameter,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok expression =>
              cases hrest :
                  triples.filterMapM emitTailAssignment with
              | error error =>
                  simp only [List.filterMapM_cons,
                    emitTailAssignment, hsame, hparameter,
                    hrest, Bind.bind, Pure.pure, Except.bind,
                    Except.pure] at hemitted
                  cases hemitted
              | ok rest =>
                  simp only [List.filterMapM_cons,
                    emitTailAssignment, hsame, hparameter,
                    hrest, Bind.bind, Pure.pure, Except.bind,
                    Except.pure] at hemitted
                  injection hemitted with hequal
                  subst statements
                  trivial

/-- The statements emitted by `Direct.emitTailCall` satisfy `Surface.Statement.noCodeDeclarationPrefix`. -/
theorem emitTailCall_noCodeDeclarationPrefix
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitTailCall context declaration = .ok statements) :
    Surface.Statement.noCodeDeclarationPrefix statements := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, assignmentsEmission,
    prefixEmission, rfl⟩ := SemanticBridge.emitTailCall_decompose hemitted
  cases prefixEmission with
  | direct => exact tailAssignments_noCodeDeclarationPrefix assignmentsEmission
  | buffered => trivial

/-- If `tailCall? context declaration` is `some text`, then `text` is not the empty string. -/
theorem tailCall_text_nonempty
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {text : String}
    (hproduction :
      tailCall? context declaration = some text) :
    text ≠ "" := by
  simp only [tailCall?] at hproduction
  repeat' first
    | split at hproduction
    | simp_all [resultValue?]
  all_goals
    try simp only [Option.bind] at hproduction
    repeat' first
      | split at hproduction
      | simp_all
  all_goals
    subst text
    intro hempty
    try simp only [← String.append_assoc] at hempty
    have hsuffix := (String.append_eq_empty_iff.mp hempty).2
    simp at hsuffix

/-- `Direct.emitTailCall` never succeeds with an empty statement list. -/
theorem emitTailCall_nonempty
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitTailCall context declaration = .ok statements) :
    statements ≠ [] := by
  intro hequal
  subst statements
  have hproduction := emitTailCall_text hemitted
  have htext := tailCall_text_nonempty hproduction
  exact htext (by
    simp [Surface.Statement.renderAll])

/-- If assigning each value of `assignments` to its parameter's `Direct.parameterExpression` succeeds with `statements`,
then `statements ++ [.goto label]` satisfies `Surface.Statement.noCodeDeclarationPrefix`. -/
theorem jumpAssignments_noCodeDeclarationPrefix
    {assignments : List (Param .impure × Surface.Expr)}
    {statements : List Surface.Statement}
    (label : String)
    (hemitted :
      assignments.mapM (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) =
        .ok statements) :
    Surface.Statement.noCodeDeclarationPrefix
      (statements ++ [.goto label]) := by
  induction assignments generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst statements
      trivial
  | cons assignment assignments inductionHypothesis =>
      rcases assignment with ⟨parameter, value⟩
      cases hparameter :
          Direct.parameterExpression parameter with
      | error error =>
          simp only [List.mapM_cons, hparameter] at hemitted
          cases hemitted
      | ok expression =>
          cases hrest :
              assignments.mapM (fun assignment => do
                return Surface.Statement.assign
                  (← Direct.parameterExpression assignment.1)
                  assignment.2) with
          | error error =>
              simp only [List.mapM_cons, hparameter, hrest] at hemitted
              cases hemitted
          | ok rest =>
              simp only [List.mapM_cons, hparameter, hrest] at hemitted
              injection hemitted with hequal
              subst statements
              trivial

/-- If `Direct.emitIncrement` succeeds with `statement`, then `statement :: tail` satisfies
`Surface.Statement.noCodeDeclarationPrefix` for every `tail`. -/
theorem emitIncrement_noCodeDeclarationPrefix
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {statement : Surface.Statement}
    {tail : List Surface.Statement}
    (hemitted :
      Direct.emitIncrement context fvarId count check =
        .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix (statement :: tail) := by
  cases statement <;> try trivial
  case declare storage type name initializer =>
    cases storage <;> cases initializer <;> try trivial
    simp only [Surface.Statement.noCodeDeclarationPrefix]
    simp only [Direct.emitIncrement] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
    all_goals
      simp only [Bind.bind, Except.bind, Functor.map,
        Except.map] at hemitted
      repeat' first
        | split at hemitted
        | simp_all

/-- If `Direct.emitDecrement` succeeds with `statement`, then `statement :: tail` satisfies
`Surface.Statement.noCodeDeclarationPrefix` for every `tail`. -/
theorem emitDecrement_noCodeDeclarationPrefix
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {statement : Surface.Statement}
    {tail : List Surface.Statement}
    (hemitted :
      Direct.emitDecrement context fvarId count check objects =
        .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix (statement :: tail) := by
  cases statement <;> try trivial
  case declare storage type name initializer =>
    cases storage <;> cases initializer <;> try trivial
    simp only [Surface.Statement.noCodeDeclarationPrefix]
    simp only [Direct.emitDecrement] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
    all_goals
      simp only [Bind.bind, Except.bind, Functor.map,
        Except.map] at hemitted
      repeat' first
        | split at hemitted
        | simp_all

/-- If `Direct.emitScalarUpdate` succeeds with `statement`, then `statement :: tail` satisfies
`Surface.Statement.noCodeDeclarationPrefix` for every `tail`. -/
theorem emitScalarUpdate_noCodeDeclarationPrefix
    {context : Direct.Context}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {statement : Surface.Statement}
    {tail : List Surface.Statement}
    (hemitted :
      Direct.emitScalarUpdate
          context objectId wordIndex offset valueId type =
        .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix (statement :: tail) := by
  cases statement <;> try trivial
  case declare storage ctype name initializer =>
    cases storage <;> cases initializer <;> try trivial
    simp only [Surface.Statement.noCodeDeclarationPrefix]
    simp only [Direct.emitScalarUpdate] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
    all_goals
      simp only [Bind.bind, Except.bind, Functor.map,
        Except.map] at hemitted
      repeat' first
        | split at hemitted
        | simp_all

/-- If building `Surface.Statement.switch tag arms` from the arms of `armsResult` succeeds with `statement`, then
`[statement]` satisfies `Surface.Statement.noCodeDeclarationPrefix`. -/
theorem switchEmission_noCodeDeclarationPrefix
    {tag : Surface.Expr}
    {armsResult :
      Direct.EmitResult
        (List (Option Nat × List Surface.Statement))}
    {statement : Surface.Statement}
    (hemitted :
      (do
        let arms ← armsResult
        return Surface.Statement.switch tag arms) =
          .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix [statement] := by
  cases armsResult with
  | error error =>
      simp only [Bind.bind, Except.bind] at hemitted
      cases hemitted
  | ok arms =>
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        at hemitted
      injection hemitted with hequal
      rw [← hequal]
      trivial

/-- If building the `Surface.Statement.ifThenElse` on `tag` equal to the literal of `literalResult`, with branches from
`thenResult` and `elseResult`, succeeds with `statement`, then `[statement]` satisfies
`Surface.Statement.noCodeDeclarationPrefix`. -/
theorem ifEmission_noCodeDeclarationPrefix
    {tag : Surface.Expr}
    {thenResult elseResult :
      Direct.EmitResult Surface.Statement}
    {literalResult : Direct.EmitResult Surface.Expr}
    {statement : Surface.Statement}
    (hemitted :
      (do
        let thenBranch ← thenResult
        let elseBranch ← elseResult
        let literal ← literalResult
        return Surface.Statement.ifThenElse
          .code
          (.binary .equal tag literal (.int .signed))
          thenBranch elseBranch) =
          .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix [statement] := by
  cases thenResult with
  | error error =>
      simp only [Bind.bind, Except.bind] at hemitted
      cases hemitted
  | ok thenBranch =>
      cases elseResult with
      | error error =>
          simp only [Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok elseBranch =>
          cases literalResult with
          | error error =>
              simp only [Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok literal =>
              simp only [Bind.bind, Except.bind, Pure.pure,
                Except.pure] at hemitted
              injection hemitted with hequal
              rw [← hequal]
              trivial

/-- If `Direct.emitCaseAlternatives context tag alternatives` succeeds with `statement`, then `[statement]` satisfies
`Surface.Statement.noCodeDeclarationPrefix`. -/
theorem emitCaseAlternatives_noCodeDeclarationPrefix
    {context : Direct.Context}
    {tag : Surface.Expr}
    {alternatives : List (Alt .impure)}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitCaseAlternatives context tag alternatives =
        .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix [statement] := by
  cases alternatives with
  | nil =>
      exact switchEmission_noCodeDeclarationPrefix
        (by simpa only [Direct.emitCaseAlternatives] using hemitted)
  | cons first rest =>
      cases rest with
      | nil =>
          cases first with
          | alt ctorName parameters code purity =>
              cases purity
          | ctorAlt info code purity =>
              cases purity
              exact switchEmission_noCodeDeclarationPrefix
                (by
                  simpa only [Direct.emitCaseAlternatives] using
                    hemitted)
          | default code =>
              exact switchEmission_noCodeDeclarationPrefix
                (by
                  simpa only [Direct.emitCaseAlternatives] using
                    hemitted)
      | cons second rest =>
          cases rest with
          | nil =>
              cases first with
              | alt ctorName parameters code purity =>
                  cases purity
              | ctorAlt info thenCode purity =>
                  cases purity
                  cases second with
                  | alt ctorName parameters code purity =>
                      cases purity
                  | ctorAlt otherInfo elseCode purity =>
                      cases purity
                      exact ifEmission_noCodeDeclarationPrefix
                        (by
                          simpa only [Direct.emitCaseAlternatives]
                            using hemitted)
                  | default elseCode =>
                      exact ifEmission_noCodeDeclarationPrefix
                        (by
                          simpa only [Direct.emitCaseAlternatives]
                            using hemitted)
              | default firstCode =>
                  cases second with
                  | alt ctorName parameters code purity =>
                      cases purity
                  | ctorAlt info secondCode purity =>
                      cases purity
                      exact switchEmission_noCodeDeclarationPrefix
                        (by
                          simpa only [Direct.emitCaseAlternatives]
                            using hemitted)
                  | default secondCode =>
                      exact switchEmission_noCodeDeclarationPrefix
                        (by
                          simpa only [Direct.emitCaseAlternatives]
                            using hemitted)
          | cons third rest =>
              cases first with
              | alt ctorName parameters code purity =>
                  cases purity
              | ctorAlt info code purity =>
                  cases purity
                  exact switchEmission_noCodeDeclarationPrefix
                    (by
                      simpa only [Direct.emitCaseAlternatives] using
                        hemitted)
              | default code =>
                  exact switchEmission_noCodeDeclarationPrefix
                    (by
                      simpa only [Direct.emitCaseAlternatives] using
                        hemitted)

/-- If `Direct.emitCases context cases` succeeds with `statement`, then `[statement]` satisfies
`Surface.Statement.noCodeDeclarationPrefix`. -/
theorem emitCases_noCodeDeclarationPrefix
    {context : Direct.Context}
    {cases : Cases .impure}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitCases context cases = .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix [statement] := by
  rcases cases with ⟨typeName, resultType, discriminant,
    ⟨alternatives⟩⟩
  cases htag : Direct.emitTag context discriminant with
  | error error =>
      simp only [Direct.emitCases, htag] at hemitted
      cases hemitted
  | ok tag =>
      simp only [Direct.emitCases, htag] at hemitted
      exact emitCaseAlternatives_noCodeDeclarationPrefix hemitted

/-- The statements emitted by `Direct.emitBasicBlock` satisfy `Surface.Statement.noCodeDeclarationPrefix`. -/
theorem emitBasicBlock_noCodeDeclarationPrefix
    {context : Direct.Context}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitBasicBlock context code = .ok statements) :
    Surface.Statement.noCodeDeclarationPrefix statements := by
  match code with
  | .let declaration next =>
      cases htail :
          Direct.isTailCall context (.let declaration next) with
      | true =>
          have htailEmission :
              Direct.emitTailCall context declaration =
                .ok statements := by
            simpa only [Direct.emitBasicBlock, htail, ite_true] using
              hemitted
          exact emitTailCall_noCodeDeclarationPrefix htailEmission
      | false =>
          cases hlet : Direct.emitLet context declaration with
          | error error =>
              simp only [Direct.emitBasicBlock, htail,
                Bool.false_eq_true, ↓reduceIte, hlet,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok letStatements =>
              cases hnext :
                  Direct.emitBasicBlock context next with
              | error error =>
                  simp only [Direct.emitBasicBlock, htail,
                    Bool.false_eq_true, ↓reduceIte, hlet, hnext,
                    Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok nextStatements =>
                  simp only [Direct.emitBasicBlock, htail,
                    Bool.false_eq_true, ↓reduceIte, hlet, hnext,
                    Bind.bind, Except.bind] at hemitted
                  injection hemitted with hequal
                  rw [← hequal]
                  exact noCodeDeclarationPrefix_append_of_left
                    (emitLet_noCodeDeclarationPrefix hlet)
                    (emitLet_nonempty hlet)
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      have hnext :
          Direct.emitBasicBlock context next = .ok statements := by
        simpa only [Direct.emitBasicBlock] using hemitted
      exact emitBasicBlock_noCodeDeclarationPrefix hnext
  | .jmp fvarId arguments =>
      cases hjoin : context.joinInfo fvarId with
      | none =>
          simp only [Direct.emitBasicBlock, hjoin] at hemitted
          cases hemitted
      | some join =>
          by_cases harity : arguments.size = join.params.size
          · cases hvalues : Direct.emitArgs context arguments with
            | error error =>
                simp only [Direct.emitBasicBlock, hjoin, harity,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  hvalues, Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok values =>
                cases hassignments :
                    (join.params.toList.zip values).mapM
                      (fun assignment => do
                        return Surface.Statement.assign
                          (← Direct.parameterExpression assignment.1)
                          assignment.2) with
                | error error =>
                    simp only [Direct.emitBasicBlock, hjoin, harity,
                      bne_self_eq_false, Bool.false_eq_true,
                      ↓reduceIte, hvalues, Bind.bind, Except.bind]
                      at hemitted
                    erw [hassignments] at hemitted
                    cases hemitted
                | ok assignments =>
                    simp only [Direct.emitBasicBlock, hjoin, harity,
                      bne_self_eq_false, Bool.false_eq_true,
                      ↓reduceIte, hvalues, Bind.bind, Except.bind]
                      at hemitted
                    erw [hassignments] at hemitted
                    simp only at hemitted
                    injection hemitted with hequal
                    rw [← hequal]
                    exact jumpAssignments_noCodeDeclarationPrefix
                      (Direct.binderName join.binderName)
                      hassignments
          · have harityBoolean :
                (arguments.size != join.params.size) = true := by
              simpa using harity
            simp only [Direct.emitBasicBlock, hjoin,
              harityBoolean, ite_true] at hemitted
            cases hemitted
  | .cases caseData =>
      cases hcases : Direct.emitCases context caseData with
      | error error =>
          simp only [Direct.emitBasicBlock, hcases] at hemitted
          cases hemitted
      | ok caseStatement =>
          simp only [Direct.emitBasicBlock, hcases] at hemitted
          injection hemitted with hequal
          rw [← hequal]
          exact emitCases_noCodeDeclarationPrefix hcases
  | .return fvarId =>
      cases hlocal : context.local fvarId with
      | error error =>
          simp only [Direct.emitBasicBlock, hlocal] at hemitted
          cases hemitted
      | ok value =>
          simp only [Direct.emitBasicBlock, hlocal] at hemitted
          injection hemitted with hequal
          rw [← hequal]
          trivial
  | .unreach type =>
      simp only [Direct.emitBasicBlock] at hemitted
      injection hemitted with hequal
      rw [← hequal]
      trivial
  | .inc fvarId count check persistent next purity =>
      cases persistent with
      | true =>
          have hnext :
              Direct.emitBasicBlock context next = .ok statements := by
            simpa only [Direct.emitBasicBlock, ite_true] using hemitted
          exact emitBasicBlock_noCodeDeclarationPrefix hnext
      | false =>
          cases hincrement :
              Direct.emitIncrement context fvarId count check with
          | error error =>
              simp only [Direct.emitBasicBlock, hincrement,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok increment =>
              cases hnext :
                  Direct.emitBasicBlock context next with
              | error error =>
                  simp only [Direct.emitBasicBlock, hincrement, hnext,
                    Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok nextStatements =>
                  simp only [Direct.emitBasicBlock, hincrement, hnext,
                    Bind.bind, Except.bind] at hemitted
                  injection hemitted with hequal
                  rw [← hequal]
                  exact
                    emitIncrement_noCodeDeclarationPrefix hincrement
  | .dec fvarId count check persistent objects next purity =>
      cases persistent with
      | true =>
          have hnext :
              Direct.emitBasicBlock context next = .ok statements := by
            simpa only [Direct.emitBasicBlock, ite_true] using hemitted
          exact emitBasicBlock_noCodeDeclarationPrefix hnext
      | false =>
          cases hdecrement :
              Direct.emitDecrement
                context fvarId count check objects with
          | error error =>
              simp only [Direct.emitBasicBlock, hdecrement,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok decrement =>
              cases hnext :
                  Direct.emitBasicBlock context next with
              | error error =>
                  simp only [Direct.emitBasicBlock, hdecrement, hnext,
                    Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok nextStatements =>
                  simp only [Direct.emitBasicBlock, hdecrement, hnext,
                    Bind.bind, Except.bind] at hemitted
                  injection hemitted with hequal
                  rw [← hequal]
                  exact
                    emitDecrement_noCodeDeclarationPrefix hdecrement
  | .del fvarId next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Surface.Statement.noCodeDeclarationPrefix,
            Pure.pure, Except.pure]
      all_goals
        rw [← hemitted]
        trivial
  | .setTag fvarId tag next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Surface.Statement.noCodeDeclarationPrefix,
            Pure.pure, Except.pure]
      all_goals
        rw [← hemitted]
        trivial
  | .oset objectId index argument next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Surface.Statement.noCodeDeclarationPrefix,
            Pure.pure, Except.pure]
      all_goals
        rw [← hemitted]
        trivial
  | .uset objectId index valueId next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Surface.Statement.noCodeDeclarationPrefix,
            Pure.pure, Except.pure]
      all_goals
        rw [← hemitted]
        trivial
  | .sset objectId wordIndex offset valueId type next purity =>
      cases hupdate :
          Direct.emitScalarUpdate
            context objectId wordIndex offset valueId type with
      | error error =>
          simp only [Direct.emitBasicBlock, hupdate,
            Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok update =>
          cases hnext :
              Direct.emitBasicBlock context next with
          | error error =>
              simp only [Direct.emitBasicBlock, hupdate, hnext,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok nextStatements =>
              simp only [Direct.emitBasicBlock, hupdate, hnext,
                Bind.bind, Except.bind] at hemitted
              injection hemitted with hequal
              rw [← hequal]
              exact emitScalarUpdate_noCodeDeclarationPrefix hupdate

termination_by 6 * sizeOf code + 4
decreasing_by all_goals decreasing_tactic

/-- `Direct.emitBasicBlock context code` never succeeds with the empty statement list. -/
theorem emitBasicBlock_nil_impossible
    {context : Direct.Context}
    {code : Code .impure}
    (hemitted :
      Direct.emitBasicBlock context code = .ok []) :
    False := by
  match code with
  | .let declaration next =>
      cases htail :
          Direct.isTailCall context (.let declaration next) with
      | true =>
          have htailEmission :
              Direct.emitTailCall context declaration = .ok [] := by
            simpa only [Direct.emitBasicBlock, htail, ite_true] using
              hemitted
          exact emitTailCall_nonempty htailEmission rfl
      | false =>
          cases hlet : Direct.emitLet context declaration with
          | error error =>
              simp only [Direct.emitBasicBlock, htail,
                Bool.false_eq_true, ↓reduceIte, hlet,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok letStatements =>
              cases hnext :
                  Direct.emitBasicBlock context next with
              | error error =>
                  simp only [Direct.emitBasicBlock, htail,
                    Bool.false_eq_true, ↓reduceIte, hlet, hnext,
                    Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok nextStatements =>
                  simp only [Direct.emitBasicBlock, htail,
                    Bool.false_eq_true, ↓reduceIte, hlet, hnext,
                    Bind.bind, Except.bind] at hemitted
                  injection hemitted with happend
                  have hletEmpty :=
                    (List.append_eq_nil_iff.mp happend).1
                  exact emitLet_nonempty hlet hletEmpty
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      have hnext :
          Direct.emitBasicBlock context next = .ok [] := by
        simpa only [Direct.emitBasicBlock] using hemitted
      exact emitBasicBlock_nil_impossible hnext
  | .jmp fvarId arguments =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .cases caseData =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .return fvarId =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .unreach type =>
      simp only [Direct.emitBasicBlock] at hemitted
      cases hemitted
  | .inc fvarId count check persistent next purity =>
      cases persistent with
      | true =>
          have hnext :
              Direct.emitBasicBlock context next = .ok [] := by
            simpa only [Direct.emitBasicBlock, ite_true] using hemitted
          exact emitBasicBlock_nil_impossible hnext
      | false =>
          simp only [Direct.emitBasicBlock] at hemitted
          simp only [Bind.bind, Except.bind]
            at hemitted
          repeat' first
            | split at hemitted
            | simp_all [Pure.pure, Except.pure]
  | .dec fvarId count check persistent objects next purity =>
      cases persistent with
      | true =>
          have hnext :
              Direct.emitBasicBlock context next = .ok [] := by
            simpa only [Direct.emitBasicBlock, ite_true] using hemitted
          exact emitBasicBlock_nil_impossible hnext
      | false =>
          simp only [Direct.emitBasicBlock] at hemitted
          simp only [Bind.bind, Except.bind]
            at hemitted
          repeat' first
            | split at hemitted
            | simp_all [Pure.pure, Except.pure]
  | .del fvarId next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .setTag fvarId tag next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .oset objectId index argument next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .uset objectId index valueId next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .sset objectId wordIndex offset valueId type next purity =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]

termination_by 6 * sizeOf code + 4
decreasing_by all_goals decreasing_tactic

/-- The statements emitted by `Direct.emitBasicBlock` form a nonempty list. -/
theorem emitBasicBlock_nonempty
    {context : Direct.Context}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitBasicBlock context code = .ok statements) :
    statements ≠ [] := by
  intro hequal
  subst statements
  exact emitBasicBlock_nil_impossible hemitted

mutual

  theorem emitSwitchArmsFull_text
      {context : Direct.Context}
      {replaceFinal : Bool}
      {alternatives : List (Alt .impure)}
      {arms : List (Option Nat × List Surface.Statement)}
      (hemitted :
        Direct.emitSwitchArms context replaceFinal alternatives =
          .ok arms) :
      switchArmsFull? context replaceFinal alternatives =
        some (Surface.Statement.renderArms arms) := by
    match alternatives with
    | [] =>
        simp only [Direct.emitSwitchArms] at hemitted
        injection hemitted with hequal
        subst arms
        simp [switchArmsFull?,
          Surface.Statement.renderArms]
    | [.ctorAlt info code] =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            have hbodyEmitted :=
              emitCodeFull_text hbody
            cases replaceFinal <;>
              simp only [Direct.emitSwitchArms, hbody] at hemitted <;>
              injection hemitted with hequal <;>
              subst arms <;>
              simp [switchArmsFull?, hbodyEmitted,
                Surface.Statement.renderArms,
                Surface.Statement.renderAll, String.append_assoc]
    | [.default code] =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            have hbodyEmitted :=
              emitCodeFull_text hbody
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            injection hemitted with hequal
            subst arms
            simp [switchArmsFull?, hbodyEmitted,
              Surface.Statement.renderArms,
              Surface.Statement.renderAll]
    | .ctorAlt info code :: next :: alternatives =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            cases hrest :
                Direct.emitSwitchArms context replaceFinal
                  (next :: alternatives) with
            | error error =>
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                cases hemitted
            | ok rest =>
                have hbodyEmitted :=
                  emitCodeFull_text hbody
                have hrestEmitted :=
                  emitSwitchArmsFull_text hrest
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                injection hemitted with hequal
                subst arms
                simp [switchArmsFull?, hbodyEmitted,
                  hrestEmitted, Surface.Statement.renderArms,
                  Surface.Statement.renderAll, String.append_assoc]
    | .default code :: next :: alternatives =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            cases hrest :
                Direct.emitSwitchArms context replaceFinal
                  (next :: alternatives) with
            | error error =>
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                cases hemitted
            | ok rest =>
                have hbodyEmitted :=
                  emitCodeFull_text hbody
                have hrestEmitted :=
                  emitSwitchArmsFull_text hrest
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                injection hemitted with hequal
                subst arms
                simp [switchArmsFull?, hbodyEmitted,
                  hrestEmitted, Surface.Statement.renderArms,
                  Surface.Statement.renderAll, String.append_assoc]

  termination_by
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  theorem emitCaseAlternativesFull_text
      {context : Direct.Context}
      {tag : Surface.Expr}
      {alternatives : List (Alt .impure)}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCaseAlternatives context tag alternatives =
          .ok statement) :
      caseAlternativesFull?
          context tag.render alternatives =
        some statement.render := by
    have switchCase
        (hswitch :
          (do
            let arms ←
              Direct.emitSwitchArms context
                (Direct.switchReplacesFinal alternatives)
                alternatives
            return Surface.Statement.switch tag arms) =
            .ok statement) :
        (do
          let rendered ←
            switchArmsFull? context
              (Direct.switchReplacesFinal alternatives)
              alternatives
          return "switch(" ++ tag.render ++ ")\n{\n" ++
            rendered ++ "}\n") =
          some statement.render := by
      cases harms :
          Direct.emitSwitchArms context
            (Direct.switchReplacesFinal alternatives)
            alternatives with
      | error error =>
          rw [harms] at hswitch
          cases hswitch
      | ok arms =>
          have harmsEmitted :=
            emitSwitchArmsFull_text harms
          rw [harms] at hswitch
          injection hswitch with hequal
          subst statement
          rw [harmsEmitted]
          simp [Surface.Statement.render, String.append_assoc]
    match alternatives with
    | [] =>
        simpa only [caseAlternativesFull?] using
          switchCase
            (by
              simpa only [Direct.emitCaseAlternatives] using
                hemitted)
    | [.ctorAlt info code] =>
        simpa only [caseAlternativesFull?] using
          switchCase
            (by
              simpa only [Direct.emitCaseAlternatives] using
                hemitted)
    | [.default code] =>
        simpa only [caseAlternativesFull?] using
          switchCase
            (by
              simpa only [Direct.emitCaseAlternatives] using
                hemitted)
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] =>
        cases hthen : Direct.emitCode context thenCode with
        | error error =>
            simp only [Direct.emitCaseAlternatives, hthen] at hemitted
            cases hemitted
        | ok thenBranch =>
            cases helse : Direct.emitCode context elseCode with
            | error error =>
                simp only [Direct.emitCaseAlternatives, hthen, helse]
                  at hemitted
                cases hemitted
            | ok elseBranch =>
                cases hliteral :
                    Direct.natLiteral context info.cidx with
                | error error =>
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    cases hemitted
                | ok literal =>
                    have hthenEmitted :=
                      emitCodeFull_text hthen
                    have helseEmitted :=
                      emitCodeFull_text helse
                    have hliteralRender :=
                      Correspondence.integerLiteral_render hliteral
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    injection hemitted with hequal
                    subst statement
                    simp [caseAlternativesFull?,
                      hthenEmitted, helseEmitted, resultValue?,
                      hliteral, hliteralRender,
                      Surface.Statement.render, Surface.Expr.render,
                      Surface.BinaryOperation.render,
                      Surface.IntegerSuffix.render,
                      String.append_assoc]
    | .ctorAlt info thenCode :: .default elseCode :: [] =>
        cases hthen : Direct.emitCode context thenCode with
        | error error =>
            simp only [Direct.emitCaseAlternatives, hthen] at hemitted
            cases hemitted
        | ok thenBranch =>
            cases helse : Direct.emitCode context elseCode with
            | error error =>
                simp only [Direct.emitCaseAlternatives, hthen, helse]
                  at hemitted
                cases hemitted
            | ok elseBranch =>
                cases hliteral :
                    Direct.natLiteral context info.cidx with
                | error error =>
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    cases hemitted
                | ok literal =>
                    have hthenEmitted :=
                      emitCodeFull_text hthen
                    have helseEmitted :=
                      emitCodeFull_text helse
                    have hliteralRender :=
                      Correspondence.integerLiteral_render hliteral
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    injection hemitted with hequal
                    subst statement
                    simp [caseAlternativesFull?,
                      hthenEmitted, helseEmitted, resultValue?,
                      hliteral, hliteralRender,
                      Surface.Statement.render, Surface.Expr.render,
                      Surface.BinaryOperation.render,
                      Surface.IntegerSuffix.render,
                      String.append_assoc]
    | .default firstCode :: second :: [] =>
        simpa only [caseAlternativesFull?] using
          switchCase
            (by
              simpa only [Direct.emitCaseAlternatives] using
                hemitted)
    | first :: second :: third :: remaining =>
        simpa only [caseAlternativesFull?] using
          switchCase
            (by
              simpa only [Direct.emitCaseAlternatives] using
                hemitted)

  termination_by
    6 * sizeOf alternatives + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  theorem emitCasesFull_text
      {context : Direct.Context}
      {cases : Cases .impure}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCases context cases = .ok statement) :
      casesFull? context cases =
        some statement.render := by
    match cases with
    | .mk typeName resultType discriminant ⟨alternatives⟩ =>
      cases hlocal : context.local discriminant with
      | error error =>
          simp only [Direct.emitCases, Direct.emitTag, hlocal]
            at hemitted
          cases hemitted
      | ok value =>
          cases htype : context.localType discriminant with
          | none =>
              simp only [Direct.emitCases, Direct.emitTag, hlocal,
                htype] at hemitted
              cases hemitted
          | some type =>
              cases htag : Direct.emitTag context discriminant with
              | error error =>
                  simp only [Direct.emitCases, htag] at hemitted
                  cases hemitted
              | ok tag =>
                  simp only [Direct.emitCases, htag] at hemitted
                  have halternatives :=
                    emitCaseAlternativesFull_text hemitted
                  have htagRender :=
                    emitTag_render hlocal htype htag
                  simpa [casesFull?, resultValue?,
                    hlocal, htype, htagRender] using halternatives

  termination_by
    6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  theorem emitBasicBlockFull_text
      {context : Direct.Context}
      {code : Code .impure}
      {statements : List Surface.Statement}
      (hemitted :
        Direct.emitBasicBlock context code = .ok statements) :
      basicBlockFull? context code =
        some (Surface.Statement.renderAll statements) := by
    have hold :=
      emitBasicBlock_text hemitted
    rw [← hold]
    match code with
    | .let declaration next =>
        cases htail :
            Direct.isTailCall context (.let declaration next) with
        | true =>
            simp [basicBlockFull?, basicBlock?,
              htail]
        | false =>
            cases hlet : Direct.emitLet context declaration with
            | error error =>
                simp only [Direct.emitBasicBlock, htail,
                  Bool.false_eq_true, ↓reduceIte, hlet,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok letStatements =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, htail,
                      Bool.false_eq_true, ↓reduceIte, hlet, hnext,
                      Bind.bind, Except.bind] at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hnextFull :=
                      emitBasicBlockFull_text hnext
                    have hnextOld :=
                      emitBasicBlock_text hnext
                    simp [basicBlockFull?,
                      basicBlock?, htail, hnextFull,
                      hnextOld]
    | .fun declaration next purity =>
        cases purity
    | .jp declaration next =>
        have hnext :
            Direct.emitBasicBlock context next = .ok statements := by
          simpa only [Direct.emitBasicBlock] using hemitted
        have hnextFull :=
          emitBasicBlockFull_text hnext
        have hnextOld :=
          emitBasicBlock_text hnext
        simp [basicBlockFull?, basicBlock?,
          hnextFull, hnextOld]
    | .jmp fvarId arguments =>
        simp [basicBlockFull?, basicBlock?]
        rfl
    | .cases caseData =>
        cases hcases : Direct.emitCases context caseData with
        | error error =>
            simp only [Direct.emitBasicBlock, hcases] at hemitted
            cases hemitted
        | ok caseStatement =>
            have hcasesFull :=
              emitCasesFull_text hcases
            have hcasesOld :=
              emitCases_render hcases
            simp [basicBlockFull?,
              basicBlock?, hcasesFull, hcasesOld,
              resultValue?]
    | .return fvarId =>
        simp [basicBlockFull?, basicBlock?]
    | .unreach type =>
        simp [basicBlockFull?, basicBlock?]
    | .oset objectId index argument next purity =>
        cases hobject : context.local objectId with
        | error error =>
            simp only [Direct.emitBasicBlock, hobject,
              Bind.bind, Except.bind] at hemitted
            cases hemitted
        | ok object =>
            cases hvalue : Direct.emitArg context argument with
            | error error =>
                simp only [Direct.emitBasicBlock, hobject, hvalue,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok value =>
                cases hindex :
                    Direct.natLiteral context index with
                | error error =>
                    simp only [Direct.emitBasicBlock, hobject, hvalue,
                      hindex, Bind.bind, Except.bind] at hemitted
                    cases hemitted
                | ok indexExpression =>
                    cases hnext :
                        Direct.emitBasicBlock context next with
                    | error error =>
                        simp only [Direct.emitBasicBlock, hobject,
                          hvalue, hindex, hnext, Bind.bind,
                          Except.bind] at hemitted
                        cases hemitted
                    | ok nextStatements =>
                        have hnextFull :=
                          emitBasicBlockFull_text hnext
                        have hnextOld :=
                          emitBasicBlock_text hnext
                        simp [basicBlockFull?,
                          basicBlock?, hnextFull, hnextOld]
    | .uset objectId index valueId next purity =>
        cases hobject : context.local objectId with
        | error error =>
            simp only [Direct.emitBasicBlock, hobject,
              Bind.bind, Except.bind] at hemitted
            cases hemitted
        | ok object =>
            cases hvalue : context.local valueId with
            | error error =>
                simp only [Direct.emitBasicBlock, hobject, hvalue,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok value =>
                cases hindex :
                    Direct.natLiteral context index with
                | error error =>
                    simp only [Direct.emitBasicBlock, hobject, hvalue,
                      hindex, Bind.bind, Except.bind] at hemitted
                    cases hemitted
                | ok indexExpression =>
                    cases hnext :
                        Direct.emitBasicBlock context next with
                    | error error =>
                        simp only [Direct.emitBasicBlock, hobject,
                          hvalue, hindex, hnext, Bind.bind,
                          Except.bind] at hemitted
                        cases hemitted
                    | ok nextStatements =>
                        have hnextFull :=
                          emitBasicBlockFull_text hnext
                        have hnextOld :=
                          emitBasicBlock_text hnext
                        simp [basicBlockFull?,
                          basicBlock?, hnextFull, hnextOld]
    | .sset objectId wordIndex offset valueId type next purity =>
        cases hupdate :
            Direct.emitScalarUpdate
              context objectId wordIndex offset valueId type with
        | error error =>
            simp only [Direct.emitBasicBlock, hupdate,
              Bind.bind, Except.bind] at hemitted
            cases hemitted
        | ok update =>
            cases hnext :
                Direct.emitBasicBlock context next with
            | error error =>
                simp only [Direct.emitBasicBlock, hupdate, hnext,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok nextStatements =>
                have hnextFull :=
                  emitBasicBlockFull_text hnext
                have hnextOld :=
                  emitBasicBlock_text hnext
                simp [basicBlockFull?,
                  basicBlock?, hnextFull, hnextOld]
    | .setTag fvarId tag next purity =>
        cases hlocal : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, hlocal,
              Bind.bind, Except.bind] at hemitted
            cases hemitted
        | ok value =>
            cases htag : Direct.natLiteral context tag with
            | error error =>
                simp only [Direct.emitBasicBlock, hlocal, htag,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok tagExpression =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, hlocal, htag,
                      hnext, Bind.bind, Except.bind] at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hnextFull :=
                      emitBasicBlockFull_text hnext
                    have hnextOld :=
                      emitBasicBlock_text hnext
                    simp [basicBlockFull?,
                      basicBlock?, hnextFull, hnextOld]
    | .inc fvarId count check persistent next purity =>
        cases persistent with
        | true =>
            have hnext :
                Direct.emitBasicBlock context next = .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using hemitted
            have hnextFull :=
              emitBasicBlockFull_text hnext
            have hnextOld :=
              emitBasicBlock_text hnext
            simp [basicBlockFull?, basicBlock?,
              hnextFull, hnextOld]
        | false =>
            cases hincrement :
                Direct.emitIncrement context fvarId count check with
            | error error =>
                simp only [Direct.emitBasicBlock, hincrement,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok increment =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, hincrement,
                      hnext, Bind.bind, Except.bind] at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hnextFull :=
                      emitBasicBlockFull_text hnext
                    have hnextOld :=
                      emitBasicBlock_text hnext
                    simp [basicBlockFull?,
                      basicBlock?, hnextFull, hnextOld]
    | .dec fvarId count check persistent objects next purity =>
        cases persistent with
        | true =>
            have hnext :
                Direct.emitBasicBlock context next = .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using hemitted
            have hnextFull :=
              emitBasicBlockFull_text hnext
            have hnextOld :=
              emitBasicBlock_text hnext
            simp [basicBlockFull?, basicBlock?,
              hnextFull, hnextOld]
        | false =>
            cases hdecrement :
                Direct.emitDecrement
                  context fvarId count check objects with
            | error error =>
                simp only [Direct.emitBasicBlock, hdecrement,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok decrement =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, hdecrement,
                      hnext, Bind.bind, Except.bind] at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hnextFull :=
                      emitBasicBlockFull_text hnext
                    have hnextOld :=
                      emitBasicBlock_text hnext
                    simp [basicBlockFull?,
                      basicBlock?, hnextFull, hnextOld]
    | .del fvarId next purity =>
        cases hlocal : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, hlocal,
              Bind.bind, Except.bind] at hemitted
            cases hemitted
        | ok value =>
            cases hnext :
                Direct.emitBasicBlock context next with
            | error error =>
                simp only [Direct.emitBasicBlock, hlocal, hnext,
                  Bind.bind, Except.bind] at hemitted
                cases hemitted
            | ok nextStatements =>
                have hnextFull :=
                  emitBasicBlockFull_text hnext
                have hnextOld :=
                  emitBasicBlock_text hnext
                simp [basicBlockFull?,
                  basicBlock?, hnextFull, hnextOld]

  termination_by
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  theorem emitJoinPointsFull_text
      {context : Direct.Context}
      {code : Code .impure}
      {statements : List Surface.Statement}
      (hemitted :
        Direct.emitJoinPoints context code = .ok statements) :
      joinPointsFull? context code =
        some (Surface.Statement.renderAll statements) := by
    match code with
    | .jp (.mk type name params value bodyCode) next =>
        cases hbody : Direct.emitCode context bodyCode with
        | error error =>
            simp only [Direct.emitJoinPoints, hbody] at hemitted
            cases hemitted
        | ok body =>
            cases hrest :
                Direct.emitJoinPoints context next with
            | error error =>
                simp only [Direct.emitJoinPoints, hbody, hrest]
                  at hemitted
                cases hemitted
            | ok rest =>
                have hbodyEmitted :=
                  emitCodeFull_text hbody
                have hrestEmitted :=
                  emitJoinPointsFull_text hrest
                simp only [Direct.emitJoinPoints, hbody, hrest]
                  at hemitted
                injection hemitted with hequal
                subst statements
                simp [joinPointsFull?, hbodyEmitted,
                  hrestEmitted, Surface.Statement.renderAll,
                  Surface.Statement.render, String.append_assoc]
    | .let declaration next =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .fun declaration next purity =>
        cases purity
    | .jmp fvarId arguments =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [joinPointsFull?,
          Surface.Statement.renderAll]
    | .cases caseData =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [joinPointsFull?,
          Surface.Statement.renderAll]
    | .return fvarId =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [joinPointsFull?,
          Surface.Statement.renderAll]
    | .unreach type =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [joinPointsFull?,
          Surface.Statement.renderAll]
    | .oset objectId index argument next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .uset objectId index valueId next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .sset objectId wordIndex offset valueId type next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .setTag fvarId tag next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .inc fvarId count check persistent next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .dec fvarId count check persistent objects next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .del fvarId next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext

  termination_by
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  theorem emitCodeFull_text
      {context : Direct.Context}
      {code : Code .impure}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCode context code = .ok statement) :
      codeFull? context code =
        some statement.render := by
    cases hdeclarations :
        Direct.declareVariables context code with
    | error error =>
        simp only [Direct.emitCode, hdeclarations] at hemitted
        cases hemitted
    | ok declarationStatements =>
        cases hbasic :
            Direct.emitBasicBlock context code with
        | error error =>
            simp only [Direct.emitCode, hdeclarations, hbasic]
              at hemitted
            cases hemitted
        | ok basicStatements =>
            cases hjoins :
                Direct.emitJoinPoints context code with
            | error error =>
                simp only [Direct.emitCode, hdeclarations, hbasic,
                  hjoins] at hemitted
                cases hemitted
            | ok joinStatements =>
                simp only [Direct.emitCode, hdeclarations, hbasic,
                  hjoins] at hemitted
                injection hemitted with hequal
                subst statement
                obtain ⟨declarations, hdeclarationsEmitted,
                    hdeclarationStatements⟩ :=
                  declareVariables_text hdeclarations
                have hbasicEmitted :=
                  emitBasicBlockFull_text hbasic
                have hjoinsEmitted :=
                  emitJoinPointsFull_text hjoins
                have hbasicPrefix :=
                  emitBasicBlock_noCodeDeclarationPrefix hbasic
                have hbasicNonempty :=
                  emitBasicBlock_nonempty hbasic
                have hbodyPrefix :
                    Surface.Statement.noCodeDeclarationPrefix
                      (basicStatements ++ joinStatements) :=
                  noCodeDeclarationPrefix_append_of_left
                    hbasicPrefix hbasicNonempty
                rw [hdeclarationStatements]
                rw [List.append_assoc]
                rw [Surface.Statement.codeBlock_codeDeclarations_render
                  declarations (basicStatements ++ joinStatements)
                  hbodyPrefix]
                rw [statement_renderAll_append]
                simp [codeFull?,
                  hdeclarationsEmitted, hbasicEmitted,
                  hjoinsEmitted, String.append_assoc]

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

end LeanCodegen.EmitC.ConstructorCorrespondence
