/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Text.Block

import all CertiLean.EmitC.Surface
import all Lean.Compiler.LCNF.Basic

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

@[expose] public section

namespace CertiLean.EmitC.ConstructorCorrespondence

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

/-- The (type, name) pairs of the variables declared at the top of the code block `code`: its let binders and the
parameters of its join points, skipping `inc`, `dec`, `del`, `setTag`, `sset`, `uset` and `oset` and stopping at a tail
call (`Direct.isTailCall`, whose binder is not declared), `cases`, `return`, `jmp` or `unreach`; `none` if some type has
no Surface-C type. -/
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
        Surface.Statement.codeDeclarations declarations :=
  Readiness.mapM_ok_induction
    (motive := fun parameters statements => ∃ declarations,
      parameterDeclarations? parameters = some declarations ∧
      statements = Surface.Statement.codeDeclarations declarations)
    ⟨[], rfl, rfl⟩
    (fun parameter statement _ _ hhead tail => by
      obtain ⟨declarations, hproduction, hstatements⟩ := tail
      lowering_cases hhead with type
      subst hhead
      exact ⟨(type, Direct.binderName parameter.binderName) :: declarations,
        by simp [parameterDeclarations?, resultValue?, htype, hproduction],
        by simp [Surface.Statement.codeDeclarations, hstatements]⟩)
    hemitted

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
      · lowering_cases hemitted [Direct.declareVariables, htail] with type rest
        subst hemitted
        obtain ⟨declarations, hproduction, hstatements⟩ := declareVariables_text hrest
        exact ⟨(type, Direct.binderName declaration.binderName) :: declarations,
          by simp [declarations?, htail, resultValue?, htype, hproduction],
          by simp [Surface.Statement.codeDeclarations, hstatements]⟩
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      lowering_cases hemitted [Direct.declareVariables] with declarationStatements rest
      subst hemitted
      obtain ⟨declarations, hdeclaration, hdeclarationStatements⟩ :=
        parameterDeclarations_text hdeclarationStatements
      obtain ⟨restDeclarations, hrestEmitted, hrestStatements⟩ := declareVariables_text hrest
      refine ⟨declarations ++ restDeclarations, ?_, ?_⟩
      · simp [declarations?, hdeclaration, hrestEmitted]
      · simp [Surface.Statement.codeDeclarations, hdeclarationStatements, hrestStatements,
          List.map_append]
  | .jmp _ _
  | .cases _
  | .return _
  | .unreach _ =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      exact ⟨[], by simp [declarations?], rfl⟩
  | .oset _ _ _ next _
  | .uset _ _ _ next _
  | .sset _ _ _ _ _ next _
  | .setTag _ _ next _
  | .inc _ _ _ _ next _
  | .dec _ _ _ _ _ next _
  | .del _ next _ =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      simpa [Direct.declareVariables, declarations?] using
        declareVariables_text
          (context := context) (code := next) hnext

termination_by 6 * sizeOf code
decreasing_by all_goals decreasing_tactic

mutual

  /-- The C text of the arms of a `switch` over `alternatives`: each arm is `case i:` (constructor index `i`) or
  `default: `, followed by the `codeFull?` text of its body; when `replaceFinal` holds, a final constructor arm is
  rendered as `default: `. `none` if some body has no text. -/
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

  /-- The C text of a case split on the tag text `tag`: for two alternatives whose first is a constructor of index
  `i` and whose second is a constructor or the default, `if (tag == i)` with the two bodies as branches; otherwise a
  `switch(tag)` whose arms are `switchArmsFull?` at `Direct.switchReplacesFinal alternatives`. `none` if some body
  has no text or `i` has no literal. -/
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

  /-- The C text of `cases`: `caseAlternativesFull?` of its alternatives on the emitted tag of its discriminant;
  `none` if the discriminant has no local value or no local type. -/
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

  /-- The C text of the basic block of `code`: the statements of its instructions in order, with join-point
  declarations and persistent `inc` and `dec` skipped, ending at a tail call (its `tailCall?` text), a `cases`
  (`casesFull?`), a `return`, a `jmp` (`none` if the argument count differs from the join point's parameter count) or
  `unreach`. `none` if some instruction has no text. -/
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

  /-- The C text of the join points declared along the instruction sequence of `code`: for each `jp`, its label
  line and the `codeFull?` text of its body, in order. It does not enter the bodies of `cases`. `none` if some body
  has no text. -/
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

  /-- The C text of the code block `code`: `{`, the declarations of `declarations?` (followed by one more newline when
  there are any), the `basicBlockFull?` text, the `joinPointsFull?` text, and `}`. -/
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

/-- The first statement of a successful `filterMapM` emission is the statement emitted for some element. -/
theorem filterMapM_head {α : Type} {emit : α → Except Direct.Error (Option Surface.Statement)} :
    ∀ {xs : List α} {statement : Surface.Statement} {rest : List Surface.Statement},
      xs.filterMapM emit = .ok (statement :: rest) → ∃ a, emit a = .ok (some statement) := fun h =>
  Readiness.filterMapM_ok_induction
    (motive := fun _ statements => ∀ statement rest, statements = statement :: rest →
      ∃ a, emit a = .ok (some statement))
    (fun _ _ h => nomatch h)
    (fun _ _ _ _ ih => ih)
    (fun a _ _ _ ha _ _ _ h => by injection h with h; exact ⟨a, h ▸ ha⟩)
    h _ _ rfl

/-- If `triples.filterMapM emitTailAssignment` succeeds with `statements`, then `statements ++ [.goto "_start"]`
satisfies `Surface.Statement.noCodeDeclarationPrefix`. -/
theorem tailAssignments_noCodeDeclarationPrefix
    {triples : List TailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailAssignment = .ok statements) :
    Surface.Statement.noCodeDeclarationPrefix
      (statements ++ [.goto "_start"]) := by
  cases statements with
  | nil => trivial
  | cons statement rest =>
      obtain ⟨_, emitted⟩ := filterMapM_head hemitted
      obtain ⟨_, _, _, rfl⟩ := emitTailAssignment_some emitted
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
  cases assignments with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst statements
      trivial
  | cons assignment assignments =>
      obtain ⟨statement, rest, rfl, head, _⟩ := Readiness.mapM_cons_ok hemitted
      lowering_cases head with expression
      subst head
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
      Except Direct.Error
        (List (Option Nat × List Surface.Statement))}
    {statement : Surface.Statement}
    (hemitted :
      (do
        let arms ← armsResult
        return Surface.Statement.switch tag arms) =
          .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix [statement] := by
  lowering_cases hemitted with arms
  subst hemitted
  trivial

/-- If building the `Surface.Statement.ifThenElse` on `tag` equal to the literal of `literalResult`, with branches from
`thenResult` and `elseResult`, succeeds with `statement`, then `[statement]` satisfies
`Surface.Statement.noCodeDeclarationPrefix`. -/
theorem ifEmission_noCodeDeclarationPrefix
    {tag : Surface.Expr}
    {thenResult elseResult :
      Except Direct.Error Surface.Statement}
    {literalResult : Except Direct.Error Surface.Expr}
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
  lowering_cases hemitted with thenBranch elseBranch literal
  subst hemitted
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
  match alternatives with
  | []
  | [.ctorAlt _ _]
  | [.default _]
  | .default _ :: _ :: []
  | _ :: _ :: _ :: _ =>
      exact switchEmission_noCodeDeclarationPrefix
        (by simpa only [Direct.emitCaseAlternatives] using hemitted)
  | .ctorAlt _ _ :: .ctorAlt _ _ :: []
  | .ctorAlt _ _ :: .default _ :: [] =>
      exact ifEmission_noCodeDeclarationPrefix
        (by simpa only [Direct.emitCaseAlternatives] using hemitted)

/-- If `Direct.emitCases context cases` succeeds with `statement`, then `[statement]` satisfies
`Surface.Statement.noCodeDeclarationPrefix`. -/
theorem emitCases_noCodeDeclarationPrefix
    {context : Direct.Context}
    {cases : Cases .impure}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitCases context cases = .ok statement) :
    Surface.Statement.noCodeDeclarationPrefix [statement] := by
  rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
  lowering_cases hemitted [Direct.emitCases] with tag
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
          lowering_cases hemitted [Direct.emitBasicBlock, htail]
          exact emitTailCall_noCodeDeclarationPrefix hemitted
      | false =>
          lowering_cases hemitted [Direct.emitBasicBlock, htail] with letStatements _
          subst hemitted
          exact noCodeDeclarationPrefix_append_of_left
            (emitLet_noCodeDeclarationPrefix hletStatements)
            (emitLet_nonempty hletStatements)
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      have hnext :
          Direct.emitBasicBlock context next = .ok statements := by
        simpa only [Direct.emitBasicBlock] using hemitted
      exact emitBasicBlock_noCodeDeclarationPrefix hnext
  | .jmp fvarId arguments =>
      obtain ⟨join, _, _, -, -, -, hassignments, rfl⟩ := Direct.emitBasicBlock_jmp_ok hemitted
      exact jumpAssignments_noCodeDeclarationPrefix (Direct.binderName join.binderName) hassignments
  | .cases caseData =>
      lowering_cases hemitted [Direct.emitBasicBlock] with caseStatement
      subst hemitted
      exact emitCases_noCodeDeclarationPrefix hcaseStatement
  | .return fvarId =>
      lowering_cases hemitted [Direct.emitBasicBlock] with _
      subst hemitted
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
          lowering_cases hemitted [Direct.emitBasicBlock] with increment _
          subst hemitted
          exact emitIncrement_noCodeDeclarationPrefix hincrement
  | .dec fvarId count check persistent objects next purity =>
      cases persistent with
      | true =>
          have hnext :
              Direct.emitBasicBlock context next = .ok statements := by
            simpa only [Direct.emitBasicBlock, ite_true] using hemitted
          exact emitBasicBlock_noCodeDeclarationPrefix hnext
      | false =>
          lowering_cases hemitted [Direct.emitBasicBlock] with decrement _
          subst hemitted
          exact emitDecrement_noCodeDeclarationPrefix hdecrement
  | .del _ _ _
  | .setTag _ _ _ _
  | .oset _ _ _ _ _
  | .uset _ _ _ _ _ =>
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
      lowering_cases hemitted [Direct.emitBasicBlock] with update _
      subst hemitted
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
          lowering_cases hemitted [Direct.emitBasicBlock, htail] with letStatements nextStatements
          exact emitLet_nonempty hletStatements (List.append_eq_nil_iff.mp hemitted).1
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      have hnext :
          Direct.emitBasicBlock context next = .ok [] := by
        simpa only [Direct.emitBasicBlock] using hemitted
      exact emitBasicBlock_nil_impossible hnext
  | .jmp _ _
  | .cases _
  | .return _
  | .del _ _ _
  | .setTag _ _ _ _
  | .oset _ _ _ _ _
  | .uset _ _ _ _ _
  | .sset _ _ _ _ _ _ _ =>
      simp only [Direct.emitBasicBlock] at hemitted
      simp only [Bind.bind, Except.bind]
        at hemitted
      repeat' first
        | split at hemitted
        | simp_all [Pure.pure, Except.pure]
  | .unreach type =>
      simp only [Direct.emitBasicBlock] at hemitted
      cases hemitted
  | .inc _ _ _ persistent next _
  | .dec _ _ _ persistent _ next _ =>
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

  /-- If `Direct.emitSwitchArms context replaceFinal alternatives` succeeds with `arms`, then
  `switchArmsFull?` on the same arguments is the rendering of `arms`. -/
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
    | alternative :: alternatives =>
        obtain ⟨body, rest, hbody, hrest, rfl⟩ := Direct.emitSwitchArms_cons_ok hemitted
        have hsize : sizeOf alternative.getCode < sizeOf (alternative :: alternatives) := by
          cases alternative <;> simp [Alt.getCode] <;> omega
        have hbodyEmitted := emitCodeFull_text hbody
        rcases alternative with ⟨_, _, _, himpure⟩ | ⟨info, code⟩ | code
        · cases himpure
        all_goals
          simp only [Alt.getCode] at hbodyEmitted
          cases alternatives with
          | nil =>
              simp only [Direct.emitSwitchArms] at hrest
              injection hrest with hrest
              subst hrest
              cases replaceFinal <;>
                simp [switchArmsFull?, hbodyEmitted, Surface.Statement.renderArms,
                  Surface.Statement.renderAll, String.append_assoc]
          | cons next alternatives =>
              have hrestEmitted := emitSwitchArmsFull_text hrest
              simp [switchArmsFull?, hbodyEmitted, hrestEmitted, Surface.Statement.renderArms,
                Surface.Statement.renderAll, String.append_assoc]

  termination_by
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- If `Direct.emitCaseAlternatives context tag alternatives` succeeds with `statement`, then
  `caseAlternativesFull?` at the rendered `tag` is `statement.render`. -/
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
      lowering_cases hswitch with arms
      subst hswitch
      rw [emitSwitchArmsFull_text harms]
      simp [Surface.Statement.render, String.append_assoc]
    match alternatives with
    | []
    | [.ctorAlt _ _]
    | [.default _]
    | .default _ :: _ :: []
    | _ :: _ :: _ :: _ =>
        simpa only [caseAlternativesFull?] using
          switchCase
            (by
              simpa only [Direct.emitCaseAlternatives] using
                hemitted)
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: []
    | .ctorAlt info thenCode :: .default elseCode :: [] =>
        lowering_cases hemitted [Direct.emitCaseAlternatives] with thenBranch elseBranch literal
        subst hemitted
        have hthenEmitted :=
          emitCodeFull_text hthenBranch
        have helseEmitted :=
          emitCodeFull_text helseBranch
        have hliteralRender :=
          Correspondence.integerLiteral_render hliteral
        simp [caseAlternativesFull?,
          hthenEmitted, helseEmitted, resultValue?,
          hliteral, hliteralRender,
          Surface.Statement.render, Surface.Expr.render,
          Surface.BinaryOperation.render,
          Surface.IntegerSuffix.render,
          String.append_assoc]

  termination_by
    6 * sizeOf alternatives + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- If `Direct.emitCases context cases` succeeds with `statement`, then `casesFull? context cases` is
  `statement.render`. -/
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
      lowering_cases hemitted [Direct.emitCases] with tag
      have htagSteps := htag
      lowering_cases htagSteps [Direct.emitTag] with value type
      all_goals
        simpa [casesFull?, resultValue?, hvalue, htype, emitTag_render hvalue htype htag] using
          emitCaseAlternativesFull_text hemitted

  termination_by
    6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- If `Direct.emitBasicBlock context code` succeeds with `statements`, then `basicBlockFull? context code` is
  their rendering. -/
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
            lowering_cases hemitted [Direct.emitBasicBlock, htail] with _ nextStatements
            simp [basicBlockFull?, basicBlock?, htail, emitBasicBlockFull_text hnextStatements,
              emitBasicBlock_text hnextStatements]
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
        lowering_cases hemitted [Direct.emitBasicBlock] with caseStatement
        simp [basicBlockFull?, basicBlock?, emitCasesFull_text hcaseStatement,
          emitCases_render hcaseStatement, resultValue?]
    | .return _
    | .unreach _ =>
        simp [basicBlockFull?, basicBlock?]
    | .oset _ _ _ _ _
    | .uset _ _ _ _ _ =>
        lowering_cases hemitted [Direct.emitBasicBlock] with _ _ _ nextStatements
        simp [basicBlockFull?, basicBlock?, emitBasicBlockFull_text hnextStatements,
          emitBasicBlock_text hnextStatements]
    | .sset _ _ _ _ _ _ _
    | .del _ _ _ =>
        lowering_cases hemitted [Direct.emitBasicBlock] with _ nextStatements
        simp [basicBlockFull?, basicBlock?, emitBasicBlockFull_text hnextStatements,
          emitBasicBlock_text hnextStatements]
    | .setTag fvarId tag next purity =>
        lowering_cases hemitted [Direct.emitBasicBlock] with _ _ nextStatements
        simp [basicBlockFull?, basicBlock?, emitBasicBlockFull_text hnextStatements,
          emitBasicBlock_text hnextStatements]
    | .inc _ _ _ persistent next _
    | .dec _ _ _ persistent _ next _ =>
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
            lowering_cases hemitted [Direct.emitBasicBlock] with _ nextStatements
            simp [basicBlockFull?, basicBlock?, emitBasicBlockFull_text hnextStatements,
              emitBasicBlock_text hnextStatements]

  termination_by
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- If `Direct.emitJoinPoints context code` succeeds with `statements`, then `joinPointsFull? context code` is
  their rendering. -/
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
        lowering_cases hemitted [Direct.emitJoinPoints] with body rest
        subst hemitted
        simp [joinPointsFull?, emitCodeFull_text hbody, emitJoinPointsFull_text hrest,
          Surface.Statement.renderAll, Surface.Statement.render, String.append_assoc]
    | .let _ next
    | .oset _ _ _ next _
    | .uset _ _ _ next _
    | .sset _ _ _ _ _ next _
    | .setTag _ _ next _
    | .inc _ _ _ _ next _
    | .dec _ _ _ _ _ next _
    | .del _ next _ =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa [joinPointsFull?] using
          emitJoinPointsFull_text hnext
    | .fun declaration next purity =>
        cases purity
    | .jmp _ _
    | .cases _
    | .return _
    | .unreach _ =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [joinPointsFull?,
          Surface.Statement.renderAll]

  termination_by
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- If `Direct.emitCode context code` succeeds with `statement`, then `codeFull? context code` is
  `statement.render`. -/
  theorem emitCodeFull_text
      {context : Direct.Context}
      {code : Code .impure}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCode context code = .ok statement) :
      codeFull? context code =
        some statement.render := by
    lowering_cases hemitted [Direct.emitCode] with declarationStatements basicStatements joinStatements
    subst hemitted
    obtain ⟨declarations, hdeclarationsEmitted, hdeclarationsRender⟩ :=
      declareVariables_text hdeclarationStatements
    have hbodyPrefix : Surface.Statement.noCodeDeclarationPrefix (basicStatements ++ joinStatements) :=
      noCodeDeclarationPrefix_append_of_left (emitBasicBlock_noCodeDeclarationPrefix hbasicStatements)
        (emitBasicBlock_nonempty hbasicStatements)
    rw [hdeclarationsRender, List.append_assoc,
      Surface.Statement.codeBlock_codeDeclarations_render declarations (basicStatements ++ joinStatements)
        hbodyPrefix,
      statement_renderAll_append]
    simp [codeFull?, hdeclarationsEmitted, emitBasicBlockFull_text hbasicStatements,
      emitJoinPointsFull_text hjoinStatements, String.append_assoc]

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

end CertiLean.EmitC.ConstructorCorrespondence
