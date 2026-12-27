/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Direct.SwitchArms
public import CertiLean.EmitC.TailCall
public import CertiLean.EmitC.Text.Let

import all CertiLean.EmitC.Surface
import all Lean.Compiler.LCNF.Basic

/-!
# Rendered text of basic blocks

The C text the emitter writes for basic blocks, stated directly as strings, with
theorems that the Surface C produced by `Direct` renders to it. The module first gives
the text of deletion, tag, object-field and machine-word updates, jump assignments
followed by `goto`, tag reads, and the `switch` arms and case alternatives of `cases`,
with render theorems for tags, switch arms, case alternatives, `emitCases`, parameter
expressions and jump assignments. It then covers self tail calls: the direct
assignments, the temporary declarations and copies of the buffered form, and
`emitTailCall_text`.

`basicBlock?` assembles the text of a complete block, passing over join
declarations and persistent reference-count operations as the emitter does.
Per-constructor render theorems for lets, tail calls, increments, decrements, deletion,
the in-place updates, cases, jumps, `return` and `unreachable` combine into
`emitBasicBlock_text`: a successful `Direct.emitBasicBlock` renders exactly to
`basicBlock?`.
-/

@[expose] public section

namespace CertiLean.EmitC.ConstructorCorrespondence

open Lean

open Lean.Compiler.LCNF

/-- The C text `lean_del_object(value);` of an object deletion. -/
def delete (value : String) : String :=
  Correspondence.call "lean_del_object" [value] ++ ";\n"

/-- The C text `lean_ctor_set_tag(value, tag);` of a constructor tag update. -/
def setTag (value : String) (tag : Nat) : String :=
  Correspondence.call
    "lean_ctor_set_tag" [value, toString tag] ++ ";\n"

/-- The C text `lean_ctor_set(object, index, value);` of an object-field update. -/
def objectSet
    (object : String) (index : Nat) (value : String) : String :=
  Correspondence.call
    "lean_ctor_set" [object, toString index, value] ++ ";\n"

/-- The C text `lean_ctor_set_usize(object, index, value);` of a machine-word field update. -/
def uSizeSet
    (object : String) (index : Nat) (value : String) : String :=
  Correspondence.call
    "lean_ctor_set_usize" [object, toString index, value] ++ ";\n"

/-- The C text of one assignment `name = value;` per pair of a join-point parameter and its value, in list order. -/
def jumpAssignments :
    List (Param .impure × Surface.Expr) → String
  | [] =>
      ""
  | (parameter, value) :: assignments =>
      Direct.binderName parameter.binderName ++ " = " ++
        value.render ++ ";\n" ++
        jumpAssignments assignments

/-- The C text of a jump to the join point `join`: the `jumpAssignments` of `values` to its parameters followed by
`goto` to its label. -/
def emittedJump
    (join : FunDecl .impure) (values : List Surface.Expr) : String :=
  jumpAssignments (join.params.toList.zip values) ++
    "goto " ++ Direct.binderName join.binderName ++ ";\n"

/-- The C text of the tag of the discriminant `value` of type `type`: `lean_obj_tag(value)` for an object type, else the
value itself. -/
def emittedTag (value : Surface.Expr) (type : Expr) : String :=
  if Direct.isObjectType type then
    Correspondence.call "lean_obj_tag" [value.render]
  else
    value.render

/-- The C text of the `switch` arms for the alternatives: `case cidx:` or `default: ` followed by the rendered body from
`Direct.emitCode` for each one, where the final constructor alternative becomes `default: ` when `replaceFinal`; fails
when a body fails to emit. -/
def switchArms (context : Direct.Context) :
    Bool → List (Alt .impure) → Except Direct.Error String
  | _, [] =>
      .ok ""
  | replaceFinal, [.ctorAlt info code] => do
      let body ← Direct.emitCode context code
      if replaceFinal then
        return "default: \n" ++ body.render
      else
        return "case " ++ toString info.cidx ++ ":\n" ++ body.render
  | _, [.default code] => do
      let body ← Direct.emitCode context code
      return "default: \n" ++ body.render
  | replaceFinal,
      .ctorAlt info code :: next :: alternatives => do
      let body ← Direct.emitCode context code
      let rest ←
        switchArms context replaceFinal
          (next :: alternatives)
      return "case " ++ toString info.cidx ++ ":\n" ++
        body.render ++ rest
  | replaceFinal,
      .default code :: next :: alternatives => do
      let body ← Direct.emitCode context code
      let rest ←
        switchArms context replaceFinal
          (next :: alternatives)
      return "default: \n" ++ body.render ++ rest

termination_by _ alternatives => sizeOf alternatives
decreasing_by all_goals decreasing_tactic

/-- The C text of a `cases` on `tag`: for a constructor alternative followed by one constructor or `default`
alternative, `if (tag == cidx)` with the then and else branches; for any other list, `switch(tag)` around `switchArms`
with `Direct.switchReplacesFinal`. -/
def caseAlternatives
    (context : Direct.Context) (tag : Surface.Expr) :
    List (Alt .impure) → Except Direct.Error String
  | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] => do
      let thenBranch ← Direct.emitCode context thenCode
      let elseBranch ← Direct.emitCode context elseCode
      let literal ← Direct.natLiteral context info.cidx
      return "if (" ++ tag.render ++ " == " ++ literal.render ++
        ")\n" ++ thenBranch.render ++ "else\n" ++ elseBranch.render
  | .ctorAlt info thenCode :: .default elseCode :: [] => do
      let thenBranch ← Direct.emitCode context thenCode
      let elseBranch ← Direct.emitCode context elseCode
      let literal ← Direct.natLiteral context info.cidx
      return "if (" ++ tag.render ++ " == " ++ literal.render ++
        ")\n" ++ thenBranch.render ++ "else\n" ++ elseBranch.render
  | alternatives => do
      let arms ←
        switchArms context
          (Direct.switchReplacesFinal alternatives) alternatives
      return "switch(" ++ tag.render ++ ")\n{\n" ++ arms ++ "}\n"

/-- The C text of a `cases` instruction: `caseAlternatives` on the tag that `Direct.emitTag` emits for its
discriminant. -/
def emittedCases
    (context : Direct.Context) : Cases .impure → Except Direct.Error String
  | .mk _ _ discriminant ⟨alternatives⟩ => do
      let tag ← Direct.emitTag context discriminant
      caseAlternatives context tag alternatives

/-- If `fvarId` is the local `value` of type `type`, the tag expression emitted by `Direct.emitTag` renders as
`emittedTag value type`. -/
theorem emitTag_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {value tag : Surface.Expr}
    {type : Expr}
    (hlocal : context.local fvarId = .ok value)
    (htype : context.localType fvarId = some type)
    (hemitted : Direct.emitTag context fvarId = .ok tag) :
    tag.render = emittedTag value type := by
  by_cases hobject : Direct.isObjectType type <;>
    simp only [Direct.emitTag, hlocal, htype, hobject, ↓reduceIte,
      Bool.false_eq_true] at hemitted <;>
    injection hemitted with hequal <;>
    rw [← hequal] <;>
    simp [emittedTag, hobject]

/-- If `Direct.emitSwitchArms` succeeds with `arms`, `switchArms` on the same arguments succeeds with
`Surface.Statement.renderArms arms`. -/
theorem emitSwitchArms_render
    {context : Direct.Context}
    {replaceFinal : Bool}
    {alternatives : List (Alt .impure)}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context replaceFinal alternatives =
        .ok arms) :
    switchArms context replaceFinal alternatives =
      .ok (Surface.Statement.renderArms arms) := by
  induction alternatives generalizing replaceFinal arms with
  | nil =>
      simp only [Direct.emitSwitchArms] at hemitted
      injection hemitted with hequal
      rw [← hequal]
      simp [switchArms, Surface.Statement.renderArms]
  | cons alternative alternatives inductionHypothesis =>
      obtain ⟨body, rest, hbody, hrest, rfl⟩ := Direct.emitSwitchArms_cons_ok hemitted
      rcases alternative with ⟨_, _, _, himpure⟩ | ⟨info, code⟩ | code
      · cases himpure
      all_goals
        simp only [Alt.getCode] at hbody
        cases alternatives with
        | nil =>
            simp only [Direct.emitSwitchArms] at hrest
            injection hrest with hrest
            subst hrest
            cases replaceFinal <;>
              simp [switchArms, hbody, Surface.Statement.renderArms,
                Surface.Statement.renderAll, String.append_assoc, Bind.bind,
                Pure.pure, Except.bind, Except.pure]
        | cons next alternatives =>
            simp only [switchArms, hbody]
            rw [inductionHypothesis hrest]
            simp [Surface.Statement.renderArms, Surface.Statement.renderAll,
              String.append_assoc, Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- If `Direct.emitSwitchArms` succeeds with `arms`, the text of `switchArms` wrapped as `switch(tag)` with braces is
the rendering of `Surface.Statement.switch tag arms`. -/
theorem switch_render
    {context : Direct.Context}
    {tag : Surface.Expr}
    {replaceFinal : Bool}
    {alternatives : List (Alt .impure)}
    {arms : List (Option Nat × List Surface.Statement)}
    (hemitted :
      Direct.emitSwitchArms context replaceFinal alternatives =
        .ok arms) :
    (do
      let rendered ←
        switchArms context replaceFinal alternatives
      return "switch(" ++ tag.render ++ ")\n{\n" ++
        rendered ++ "}\n") =
      .ok (Surface.Statement.switch tag arms).render := by
  rw [emitSwitchArms_render hemitted]
  simp [Surface.Statement.render, Bind.bind,
    Pure.pure, Except.bind, Except.pure]

/-- If `Direct.emitCaseAlternatives` succeeds with `statement`, `caseAlternatives` on the same arguments succeeds with
the rendering of `statement`. -/
theorem emitCaseAlternatives_render
    {context : Direct.Context}
    {tag : Surface.Expr}
    {alternatives : List (Alt .impure)}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitCaseAlternatives context tag alternatives =
        .ok statement) :
    caseAlternatives context tag alternatives =
      .ok statement.render := by
  rcases alternatives with
    _ | ⟨⟨_, _, _, himpure⟩ | ⟨_, _⟩ | _, _ | ⟨⟨_, _, _, himpure⟩ | ⟨_, _⟩ | _, _ | ⟨_, _⟩⟩⟩
  all_goals first
    | cases himpure
    | (lowering_cases hemitted [Direct.emitCaseAlternatives] with thenBranch elseBranch literal
       subst hemitted
       simp [caseAlternatives, hthenBranch, helseBranch, hliteral, Surface.Statement.render,
         Surface.Expr.render, Surface.BinaryOperation.render, Bind.bind, Pure.pure, Except.bind,
         Except.pure, String.append_assoc])
    | (lowering_cases hemitted [Direct.emitCaseAlternatives] with arms
       subst hemitted
       simpa [caseAlternatives] using switch_render (tag := tag) harms)

/-- If `Direct.emitCases` succeeds with `statement`, `emittedCases` succeeds with the rendering of `statement`. -/
theorem emitCases_render
    {context : Direct.Context}
    {cases : Cases .impure}
    {statement : Surface.Statement}
    (hemitted : Direct.emitCases context cases = .ok statement) :
    emittedCases context cases = .ok statement.render := by
  cases cases with
  | mk typeName resultType discriminant alternatives =>
      rcases alternatives with ⟨alternatives⟩
      lowering_cases hemitted [Direct.emitCases] with tag
      simpa [emittedCases, htag, Bind.bind, Except.bind] using emitCaseAlternatives_render hemitted

/-- The expression of a successful `Direct.parameterExpression parameter` renders as the C name of the parameter's
binder. -/
theorem parameterExpression_render
    {parameter : Param .impure}
    {expression : Surface.Expr}
    (hemitted :
      Direct.parameterExpression parameter = .ok expression) :
    expression.render =
      Direct.binderName parameter.binderName := by
  lowering_cases hemitted [Direct.parameterExpression] with type
  subst hemitted
  simp [Surface.Expr.render]

/-- If emitting `Surface.Statement.assign` of each value to its parameter's expression succeeds, the statements render
as `jumpAssignments assignments`. -/
theorem jumpAssignments_render
    {assignments : List (Param .impure × Surface.Expr)}
    {statements : List Surface.Statement}
    (hemitted :
      assignments.mapM (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      jumpAssignments assignments :=
  (Option.some.inj (mapM_renderAll_some (text := fun assignments => some (jumpAssignments assignments))
    (piece := fun assignment =>
      some (Direct.binderName assignment.1.binderName ++ " = " ++ assignment.2.render ++ ";\n"))
    (by rw [jumpAssignments])
    (fun ⟨parameter, value⟩ rest _ _ hrest hpiece => by
      injection hrest with hrest
      injection hpiece with hpiece
      subst hrest hpiece
      rw [jumpAssignments])
    (fun ⟨parameter, value⟩ statement h => by
      lowering_cases h with expression
      subst h
      simp [Surface.Statement.render, parameterExpression_render hexpression])
    hemitted)).symm

/-- The C text of the direct form of a self tail call: one assignment `name = argument;` per triple, skipping each
parameter whose argument is the parameter itself (`Direct.parameterEqualsArgument`). -/
def tailAssignments : List TailCallTriple → String
  | [] =>
      ""
  | ((parameter, argument), surfaceArgument) :: triples =>
      if Direct.parameterEqualsArgument parameter argument then
        tailAssignments triples
      else
        Direct.binderName parameter.binderName ++ " = " ++
          surfaceArgument.render ++ ";\n" ++
          tailAssignments triples

/-- The C text of the temporaries of the buffered tail-call form: one declaration `_tmp_i = argument;` with the
parameter's C type per indexed triple, skipping parameters passed unchanged; `none` when `Direct.ofImpureType` fails on
a kept parameter's type. -/
def tailDeclarations :
    List IndexedTailCallTriple → Option String
  | [] =>
      some ""
  | (((parameter, argument), surfaceArgument), index) :: triples =>
      if Direct.parameterEqualsArgument parameter argument then
        tailDeclarations triples
      else do
        let type ← resultValue?
          (Direct.ofImpureType parameter.type)
        let rest ← tailDeclarations triples
        return type.renderDeclaration
            ("_tmp_" ++ toString index) ++
          " = " ++ surfaceArgument.render ++ ";\n" ++ rest

/-- The C text of the copies of the buffered tail-call form: one assignment `name = _tmp_i;` per indexed triple,
skipping parameters passed unchanged. -/
def tailCopies : List IndexedTailCallTriple → String
  | [] =>
      ""
  | (((parameter, argument), _), index) :: triples =>
      if Direct.parameterEqualsArgument parameter argument then
        tailCopies triples
      else
        Direct.binderName parameter.binderName ++ " = " ++
          "_tmp_" ++ toString index ++ ";\n" ++
          tailCopies triples

/-- The C text of the tail call `declaration`, an `fap` with one argument per parameter in `context.currentParameters`:
after dropping `void` parameters, the buffered form in braces when `Direct.overwritesLaterParameter` holds, else
`tailAssignments`, then `goto _start;`. It is `none` for any other value, a different argument count, or a failed
emission. -/
def tailCall?
    (context : Direct.Context)
    (declaration : LetDecl .impure) : Option String := do
  let .fap _ argumentArray := declaration.value
    | none
  let originalParameters := context.currentParameters.toList
  let originalArguments := argumentArray.toList
  if originalParameters.length != originalArguments.length then
    none
  else
    let pairs :=
      (originalParameters.zip originalArguments).filter
        fun (parameter, _) => !parameter.type.isVoid
    let parameters := pairs.map Prod.fst
    let arguments := pairs.map Prod.snd
    let surfaceArguments ← resultValue?
      (arguments.mapM (Direct.emitArg context))
    let triples := (parameters.zip arguments).zip surfaceArguments
    if Direct.overwritesLaterParameter parameters arguments then
      let declarations ←
        tailDeclarations triples.zipIdx
      return "{\n" ++ declarations ++
        tailCopies triples.zipIdx ++ "}\n" ++
        "goto _start;\n"
    else
      return tailAssignments triples ++
        "goto _start;\n"

/-- Rendering what a `filterMapM` emitter returns, for a partial text: if `text` of a list is `some` of the piece
of its head followed by `text` of its tail, a skipped element has the empty piece and an emitted statement's piece is
its rendering, the rendered statements are the text of the list. -/
theorem filterMapM_renderAll_some {α : Type} {emit : α → Except Direct.Error (Option Surface.Statement)}
    {piece : α → Option String} {text : List α → Option String}
    (nil : text [] = some "")
    (cons : ∀ a rest r p, text rest = some r → piece a = some p → text (a :: rest) = some (p ++ r))
    (skipped : ∀ a, emit a = .ok none → piece a = some "")
    (emitted : ∀ a statement, emit a = .ok (some statement) → piece a = some statement.render) :
    ∀ {xs : List α} {statements : List Surface.Statement},
      xs.filterMapM emit = .ok statements → text xs = some (Surface.Statement.renderAll statements) :=
  Readiness.filterMapM_ok_induction
    (motive := fun xs statements => text xs = some (Surface.Statement.renderAll statements))
    (by simp [Surface.Statement.renderAll, nil])
    (fun a rest _ ha ih => by rw [cons a rest _ _ ih (skipped a ha), String.empty_append])
    (fun a statement rest _ ha ih => by
      rw [cons a rest _ _ ih (emitted a statement ha), Surface.Statement.renderAll])

/-- Rendering what a `filterMapM` emitter returns: if `text` takes one `piece` per element, a skipped element has an
empty piece and an emitted statement renders as its element's piece, the rendered statements are `text` of the list. -/
theorem filterMapM_renderAll {α : Type} {emit : α → Except Direct.Error (Option Surface.Statement)}
    {piece : α → String} {text : List α → String}
    (nil : text [] = "") (cons : ∀ a rest, text (a :: rest) = piece a ++ text rest)
    (skipped : ∀ a, emit a = .ok none → piece a = "")
    (emitted : ∀ a statement, emit a = .ok (some statement) → statement.render = piece a)
    {xs : List α} {statements : List Surface.Statement}
    (hemitted : xs.filterMapM emit = .ok statements) :
    Surface.Statement.renderAll statements = text xs :=
  (Option.some.inj (filterMapM_renderAll_some (text := fun xs => some (text xs)) (piece := fun a => some (piece a))
    (by simp [nil]) (fun _ _ _ _ _ _ => by simp_all)
    (fun a h => by simp [skipped a h]) (fun a statement h => by simp [emitted a statement h]) hemitted)).symm

/-- If `triples.filterMapM emitTailAssignment` succeeds, the resulting statements render as
`tailAssignments triples`. -/
theorem tailAssignments_render
    {triples : List TailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailAssignment = .ok statements) :
    Surface.Statement.renderAll statements =
      tailAssignments triples :=
  filterMapM_renderAll (emit := emitTailAssignment)
    (piece := fun triple => if Direct.parameterEqualsArgument triple.1.1 triple.1.2 then "" else
      Direct.binderName triple.1.1.binderName ++ " = " ++ triple.2.render ++ ";\n")
    (by simp [tailAssignments])
    (fun ⟨⟨_, _⟩, _⟩ _ => by simp only [tailAssignments]; split <;> simp [String.append_assoc])
    (fun ⟨⟨parameter, argument⟩, _⟩ h => by
      cases hsame : Direct.parameterEqualsArgument parameter argument
      · cases hparameter : Direct.parameterExpression parameter <;>
          simp [emitTailAssignment, hsame, hparameter, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      · simp)
    (fun _ _ h => by
      obtain ⟨hsame, _, hparameter, rfl⟩ := emitTailAssignment_some h
      simp [hsame, Surface.Statement.render, parameterExpression_render hparameter, String.append_assoc])
    hemitted

/-- If `triples.filterMapM emitTailDeclaration` succeeds, `tailDeclarations triples` is `some` of the rendered
statements. -/
theorem tailDeclarations_render
    {triples : List IndexedTailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailDeclaration = .ok statements) :
    tailDeclarations triples =
      some (Surface.Statement.renderAll statements) :=
  filterMapM_renderAll_some (emit := emitTailDeclaration)
    (piece := fun entry => if Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 then some "" else
      (resultValue? (Direct.ofImpureType entry.1.1.1.type)).map fun type =>
        type.renderDeclaration ("_tmp_" ++ toString entry.2) ++ " = " ++ entry.1.2.render ++ ";\n")
    (by simp [tailDeclarations])
    (fun ⟨⟨⟨parameter, argument⟩, _⟩, _⟩ _ _ _ hrest hpiece => by
      simp only [tailDeclarations]
      split
      · simp_all
      · simp only at hpiece
        split at hpiece
        · simp_all
        · cases htype : resultValue? (Direct.ofImpureType parameter.type) <;> simp_all [Bind.bind, Option.bind])
    (fun ⟨⟨⟨parameter, argument⟩, _⟩, _⟩ h => by
      cases hsame : Direct.parameterEqualsArgument parameter argument
      · cases htype : Direct.ofImpureType parameter.type <;>
          simp [emitTailDeclaration, hsame, htype, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      · simp)
    (fun _ _ h => by
      obtain ⟨hsame, _, htype, rfl⟩ := emitTailDeclaration_some h
      simp [hsame, htype, resultValue?, Surface.Statement.declare_render, Surface.StorageClass.render,
        Surface.Initializer.render, String.append_assoc])
    hemitted

/-- If `triples.filterMapM emitTailCopy` succeeds, the resulting statements render as `tailCopies triples`. -/
theorem tailCopies_render
    {triples : List IndexedTailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailCopy = .ok statements) :
    Surface.Statement.renderAll statements =
      tailCopies triples :=
  filterMapM_renderAll (emit := emitTailCopy)
    (piece := fun entry => if Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 then "" else
      Direct.binderName entry.1.1.1.binderName ++ " = " ++ "_tmp_" ++ toString entry.2 ++ ";\n")
    (by simp [tailCopies])
    (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ => by simp only [tailCopies]; split <;> simp [String.append_assoc])
    (fun ⟨⟨⟨parameter, argument⟩, _⟩, _⟩ h => by
      cases hsame : Direct.parameterEqualsArgument parameter argument
      · cases htype : Direct.ofImpureType parameter.type <;>
          cases hparameter : Direct.parameterExpression parameter <;>
          simp [emitTailCopy, hsame, htype, hparameter, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      · simp)
    (fun _ _ h => by
      obtain ⟨hsame, _, _, _, hparameter, rfl⟩ := emitTailCopy_some h
      simp [hsame, Surface.Statement.render, Surface.Expr.render, parameterExpression_render hparameter,
        String.append_assoc]
      rfl)
    hemitted

/-- If `Direct.emitTailCall` succeeds, `tailCall?` is `some` of the rendered statements. -/
theorem emitTailCall_text
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitTailCall context declaration = .ok statements) :
    tailCall? context declaration =
      some (Surface.Statement.renderAll statements) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, value_eq, arity, rfl, rfl, rfl, surfaceEmission, rfl,
    assignmentsEmission, prefixEmission, rfl⟩ := SemanticBridge.emitTailCall_decompose hemitted
  cases prefixEmission with
  | direct overwrite =>
      simp [tailCall?, value_eq, arity, resultValue?, surfaceEmission, overwrite,
        Surface.Statement.renderAll, Surface.Statement.render, statement_renderAll_append,
        tailAssignments_render assignmentsEmission]
  | buffered declarations copies overwrite declarationsEmission copiesEmission =>
      simp [tailCall?, value_eq, arity, resultValue?, surfaceEmission, overwrite,
        tailDeclarations_render declarationsEmission, Surface.Statement.renderAll,
        Surface.Statement.render, statement_renderAll_append,
        tailCopies_render copiesEmission, String.append_assoc]

/-- The C text of the basic block `code`: join declarations and persistent `inc` and `dec` are skipped, a tail-call
`let` gives `tailCall?`, `cases`, `jmp`, `return` and `unreach` end the block, and every other instruction gives its
text before the rest; `none` when a lookup or emission step fails. -/
def basicBlock?
    (context : Direct.Context) :
    Code .impure → Option String
  | .jp (k := next) .. =>
      basicBlock? context next
  | code@(.let declaration next) =>
      if Direct.isTailCall context code then
        tailCall? context declaration
      else do
        let declarationText ←
          let? context declaration
        let nextText ← basicBlock? context next
        return declarationText ++ nextText
  | .inc fvarId count check persistent next =>
      if persistent then
        basicBlock? context next
      else do
        let value ← resultValue? (context.local fvarId)
        let _ ← resultValue?
          (Direct.emitIncrement context fvarId count check)
        let nextText ← basicBlock? context next
        return emittedIncrement value.render count check ++
          nextText
  | .dec fvarId count check persistent objects next =>
      if persistent then
        basicBlock? context next
      else do
        let value ← resultValue? (context.local fvarId)
        let _ ← resultValue?
          (Direct.emitDecrement
            context fvarId count check objects)
        let nextText ← basicBlock? context next
        return emittedDecrement value.render check objects ++
          nextText
  | .del fvarId next => do
      let value ← resultValue? (context.local fvarId)
      let nextText ← basicBlock? context next
      return delete value.render ++ nextText
  | .setTag fvarId tag next => do
      let value ← resultValue? (context.local fvarId)
      let _ ← resultValue? (Direct.natLiteral context tag)
      let nextText ← basicBlock? context next
      return setTag value.render tag ++ nextText
  | .oset objectId index argument next => do
      let object ← resultValue? (context.local objectId)
      let value ← resultValue? (Direct.emitArg context argument)
      let _ ← resultValue? (Direct.natLiteral context index)
      let nextText ← basicBlock? context next
      return objectSet
          object.render index value.render ++ nextText
  | .uset objectId index valueId next => do
      let object ← resultValue? (context.local objectId)
      let value ← resultValue? (context.local valueId)
      let _ ← resultValue? (Direct.natLiteral context index)
      let nextText ← basicBlock? context next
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
      let nextText ← basicBlock? context next
      return scalarUpdate operation object.render
          (Correspondence.emittedOffsetExpression
            wordIndex offset)
          value.render ++ nextText
  | .cases cases =>
      resultValue? (emittedCases context cases)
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

termination_by code => 6 * sizeOf code + 4
decreasing_by all_goals decreasing_tactic

/-- If `code` and `next` emit the same basic block and both emissions succeed, the two statement lists render to the
same text. -/
theorem emitBasicBlock_render_of_eq
    {context : Direct.Context}
    {code next : Code .impure}
    {nextStatements statements : List Surface.Statement}
    (same : Direct.emitBasicBlock context code = Direct.emitBasicBlock context next)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context code = .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll nextStatements := by
  rw [same, hnext] at hemitted
  cases hemitted
  rfl

/-- If `Direct.emitBasicBlock` succeeds on `.jp declaration next` and on `next`, the two statement lists render to the
same text. -/
theorem emitBasicBlock_joinPoint_render
    {context : Direct.Context}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {nextStatements statements : List Surface.Statement}
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context (.jp declaration next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll nextStatements :=
  emitBasicBlock_render_of_eq (by simp only [Direct.emitBasicBlock]) hnext hemitted

/-- If `Direct.emitBasicBlock` succeeds on a `let` that is not a tail call, and the let and `next` emit, the block
renders as the let's statements followed by those of `next`. -/
theorem emitBasicBlock_let_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {letStatements nextStatements statements :
      List Surface.Statement}
    (hnotTail :
      Direct.isTailCall context (.let declaration next) = false)
    (hlet :
      Direct.emitLet context declaration = .ok letStatements)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context (.let declaration next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll letStatements ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hnotTail, Bool.false_eq_true,
    ↓reduceIte, hlet, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  exact statement_renderAll_append letStatements nextStatements

/-- If `Direct.emitBasicBlock` succeeds on a `let` that is a tail call and `Direct.emitTailCall` succeeds, the block
renders as the tail call's statements. -/
theorem emitBasicBlock_tailCall_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {tailStatements statements : List Surface.Statement}
    (htail :
      Direct.isTailCall context (.let declaration next) = true)
    (htailEmission :
      Direct.emitTailCall context declaration = .ok tailStatements)
    (hemitted :
      Direct.emitBasicBlock context (.let declaration next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll tailStatements := by
  simp only [Direct.emitBasicBlock, htail, ite_true, htailEmission]
    at hemitted
  injection hemitted with hequal
  rw [← hequal]

/-- If `Direct.emitBasicBlock` succeeds on a persistent `inc` and on its continuation `next`, the two render to the same
text. -/
theorem emitBasicBlock_increment_persistent_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {nextStatements statements : List Surface.Statement}
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context
          (.inc fvarId count check true next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll nextStatements :=
  emitBasicBlock_render_of_eq (by simp only [Direct.emitBasicBlock, ite_true]) hnext hemitted

/-- If `Direct.emitBasicBlock` succeeds on a non-persistent `inc` of the local `value` whose increment and continuation
emit, the block renders as `emittedIncrement` of `value` with `count` and `check`, followed by the continuation. -/
theorem emitBasicBlock_increment_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {value : Surface.Expr}
    {increment : Surface.Statement}
    {nextStatements statements : List Surface.Statement}
    (hlocal : context.local fvarId = .ok value)
    (hincrement :
      Direct.emitIncrement context fvarId count check =
        .ok increment)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context
          (.inc fvarId count check false next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      emittedIncrement value.render count check ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hincrement, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have whole := hincrement
  lowering_cases hincrement [Direct.emitIncrement] with objectValue one literal
  all_goals
    obtain rfl : objectValue = value :=
      Except.ok.inj ((Direct.Context.objectLocal_certificate hobjectValue).1.symm.trans hlocal)
    simp [Surface.Statement.renderAll, emitIncrement_render hobjectValue whole]

/-- If `Direct.emitBasicBlock` succeeds on a persistent `dec` and on its continuation `next`, the two render to the same
text. -/
theorem emitBasicBlock_decrement_persistent_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    {nextStatements statements : List Surface.Statement}
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context
          (.dec fvarId count check true objects next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll nextStatements :=
  emitBasicBlock_render_of_eq (by simp only [Direct.emitBasicBlock, ite_true]) hnext hemitted

/-- If `Direct.emitBasicBlock` succeeds on a non-persistent `dec` of the local `value` whose decrement and continuation
emit, the block renders as `emittedDecrement` of `value` with `check` and `objects`, followed by the continuation. -/
theorem emitBasicBlock_decrement_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    {value : Surface.Expr}
    {decrement : Surface.Statement}
    {nextStatements statements : List Surface.Statement}
    (hlocal : context.local fvarId = .ok value)
    (hdecrement :
      Direct.emitDecrement context fvarId count check objects =
        .ok decrement)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context
          (.dec fvarId count check false objects next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      emittedDecrement value.render check objects ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hdecrement, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hdecrementRender :=
    emitDecrement_render hlocal hdecrement
  simp [Surface.Statement.renderAll, hdecrementRender]

/-- If `Direct.emitBasicBlock` succeeds on a `del` of the local `value` whose continuation emits, the block renders as
`delete` of `value` followed by the continuation. -/
theorem emitBasicBlock_delete_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {next : Code .impure}
    {value : Surface.Expr}
    {nextStatements statements : List Surface.Statement}
    (hlocal : context.local fvarId = .ok value)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context (.del fvarId next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      delete value.render ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hlocal, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  simp [Surface.Statement.renderAll, delete]

/-- If `Direct.emitBasicBlock` succeeds on a `setTag` of the local `value` whose tag literal and continuation emit, the
block renders as `setTag` of `value` and `tag` followed by the continuation. -/
theorem emitBasicBlock_setTag_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {tag : Nat}
    {next : Code .impure}
    {value tagExpression : Surface.Expr}
    {nextStatements statements : List Surface.Statement}
    (hlocal : context.local fvarId = .ok value)
    (htag :
      Direct.natLiteral context tag = .ok tagExpression)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context (.setTag fvarId tag next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      setTag value.render tag ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hlocal, htag, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have htagRender :=
    Correspondence.integerLiteral_render htag
  simp [Surface.Statement.renderAll, setTag, htagRender,
    Surface.IntegerSuffix.render]

/-- If `Direct.emitBasicBlock` succeeds on an `oset` of the local `object` whose index literal, argument `value` and
continuation emit, the block renders as `objectSet` of `object`, `index` and `value` followed by the continuation. -/
theorem emitBasicBlock_objectSet_render
    {context : Direct.Context}
    {objectId : FVarId}
    {index : Nat}
    {argument : Arg .impure}
    {next : Code .impure}
    {object indexExpression value : Surface.Expr}
    {nextStatements statements : List Surface.Statement}
    (hobject : context.local objectId = .ok object)
    (hindex :
      Direct.natLiteral context index = .ok indexExpression)
    (hvalue : Direct.emitArg context argument = .ok value)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context
          (.oset objectId index argument next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      objectSet object.render index value.render ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hobject, hindex, hvalue, hnext]
    at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hindexRender :=
    Correspondence.integerLiteral_render hindex
  simp [Surface.Statement.renderAll, objectSet,
    hindexRender, Surface.IntegerSuffix.render]

/-- If `Direct.emitBasicBlock` succeeds on a `uset` of the locals `object` and `value` whose index literal and
continuation emit, the block renders as `uSizeSet` of `object`, `index` and `value` followed by the continuation. -/
theorem emitBasicBlock_usizeSet_render
    {context : Direct.Context}
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    {object indexExpression value : Surface.Expr}
    {nextStatements statements : List Surface.Statement}
    (hobject : context.local objectId = .ok object)
    (hindex :
      Direct.natLiteral context index = .ok indexExpression)
    (hvalue : context.local valueId = .ok value)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context
          (.uset objectId index valueId next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      uSizeSet object.render index value.render ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hobject, hindex, hvalue, hnext]
    at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hindexRender :=
    Correspondence.integerLiteral_render hindex
  simp [Surface.Statement.renderAll, uSizeSet,
    hindexRender, Surface.IntegerSuffix.render]

/-- If `Direct.emitBasicBlock` succeeds on an `sset` of the locals `object` and `value`, with setter `operation`
selected by `type` and emitting offset, update and continuation, the block renders as `scalarUpdate` with the pinned
offset text `emittedOffsetExpression wordIndex offset`, followed by the continuation. -/
theorem emitBasicBlock_scalarSet_render
    {context : Direct.Context}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    {object value offsetExpression : Surface.Expr}
    {operation : String}
    {update : Surface.Statement}
    {nextStatements statements : List Surface.Statement}
    (hobject : context.local objectId = .ok object)
    (hvalue : context.local valueId = .ok value)
    (hoperation : Direct.scalarUpdateName? type = some operation)
    (hoffset :
      Direct.offsetExpression context wordIndex offset =
        .ok offsetExpression)
    (hupdate :
      Direct.emitScalarUpdate
          context objectId wordIndex offset valueId type =
        .ok update)
    (hnext :
      Direct.emitBasicBlock context next = .ok nextStatements)
    (hemitted :
      Direct.emitBasicBlock context
          (.sset objectId wordIndex offset valueId type next) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      scalarUpdate
          operation object.render
            (Correspondence.emittedOffsetExpression
              wordIndex offset)
            value.render ++
        Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hupdate, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hupdateRender :=
    emitScalarUpdate_render
      hobject hvalue hoperation hoffset hupdate
  simp [Surface.Statement.renderAll, hupdateRender]

/-- If `Direct.emitCases` succeeds with `caseStatement` and `Direct.emitBasicBlock` succeeds on the `cases`, the block
renders as `caseStatement`, and `emittedCases` succeeds with that rendering. -/
theorem emitBasicBlock_cases_render
    {context : Direct.Context}
    {cases : Cases .impure}
    {caseStatement : Surface.Statement}
    {statements : List Surface.Statement}
    (hcases : Direct.emitCases context cases = .ok caseStatement)
    (hemitted :
      Direct.emitBasicBlock context (.cases cases) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      caseStatement.render ∧
        emittedCases context cases = .ok caseStatement.render := by
  simp only [Direct.emitBasicBlock, hcases] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  constructor
  · simp [Surface.Statement.renderAll]
  · exact emitCases_render hcases

/-- If `Direct.emitBasicBlock` succeeds on a `jmp` to the join point `join`, whose arguments emit as `values` and whose
parameter assignments emit, the block renders as `emittedJump join values`. -/
theorem emitBasicBlock_jump_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {values : List Surface.Expr}
    {assignments statements : List Surface.Statement}
    (hjoin : context.joinInfo fvarId = some join)
    (hvalues :
      Direct.emitArgs context arguments = .ok values)
    (hassignments :
      (join.params.toList.zip values).mapM
          (fun assignment => do
            return Surface.Statement.assign
              (← Direct.parameterExpression assignment.1)
              assignment.2) =
        .ok assignments)
    (hemitted :
      Direct.emitBasicBlock context (.jmp fvarId arguments) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      emittedJump join values := by
  obtain ⟨join', values', assignments', hjoin', -, hvalues', hassignments', rfl⟩ :=
    Direct.emitBasicBlock_jmp_ok hemitted
  rw [hjoin] at hjoin'
  cases hjoin'
  rw [hvalues] at hvalues'
  cases hvalues'
  rw [hassignments] at hassignments'
  cases hassignments'
  rw [statement_renderAll_append]
  simp [Surface.Statement.renderAll, Surface.Statement.render, emittedJump,
    jumpAssignments_render hassignments, String.append_assoc]

/-- If `Direct.emitBasicBlock` succeeds on a `return` of the local `value`, the block renders as `return value;`. -/
theorem emitBasicBlock_return_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {value : Surface.Expr}
    {statements : List Surface.Statement}
    (hlocal : context.local fvarId = .ok value)
    (hemitted :
      Direct.emitBasicBlock context (.return fvarId) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      "return " ++ value.render ++ ";\n" := by
  simp only [Direct.emitBasicBlock, hlocal] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  simp [Surface.Statement.renderAll, Surface.Statement.render]

/-- If `Direct.emitBasicBlock` succeeds on an `unreach`, the block renders as `lean_internal_panic_unreachable();`. -/
theorem emitBasicBlock_unreachable_render
    {context : Direct.Context}
    {type : Expr}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitBasicBlock context (.unreach type) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      "lean_internal_panic_unreachable();\n" := by
  simp only [Direct.emitBasicBlock] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  simp [Surface.Statement.renderAll,
    Correspondence.call]

/-- If `Direct.emitBasicBlock` succeeds on `code`, `basicBlock? context code` is `some` of the rendered statements. -/
theorem emitBasicBlock_text
    {context : Direct.Context}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitBasicBlock context code = .ok statements) :
    basicBlock? context code =
      some (Surface.Statement.renderAll statements) := by
  match code with
  | .let declaration next =>
      cases htail :
          Direct.isTailCall context (.let declaration next) with
      | true =>
          have whole := hemitted
          lowering_cases hemitted [Direct.emitBasicBlock, htail]
          rw [emitBasicBlock_tailCall_render htail hemitted whole]
          simpa [basicBlock?, htail] using emitTailCall_text hemitted
      | false =>
          have whole := hemitted
          lowering_cases hemitted [Direct.emitBasicBlock, htail] with letStatements nextStatements
          rw [emitBasicBlock_let_render htail hletStatements hnextStatements whole]
          simp [basicBlock?, htail, emitLet_text hletStatements, emitBasicBlock_text hnextStatements]
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      have hnext : Direct.emitBasicBlock context next = .ok statements := by
        simpa only [Direct.emitBasicBlock] using hemitted
      rw [emitBasicBlock_joinPoint_render hnext hemitted]
      simpa [basicBlock?] using emitBasicBlock_text hnext
  | .jmp fvarId arguments =>
      obtain ⟨join, values, assignments, hjoin, harity, hvalues, hassignments, -⟩ :=
        Direct.emitBasicBlock_jmp_ok hemitted
      rw [emitBasicBlock_jump_render hjoin hvalues hassignments hemitted]
      simp [basicBlock?, hjoin, harity, resultValue?, hvalues]
      erw [hassignments]
      rfl
  | .cases caseData =>
      have whole := hemitted
      lowering_cases hemitted [Direct.emitBasicBlock] with caseStatement
      have hrender := emitBasicBlock_cases_render hcaseStatement whole
      rw [hrender.1]
      simp [basicBlock?, resultValue?, hrender.2]
  | .return fvarId =>
      have whole := hemitted
      lowering_cases hemitted [Direct.emitBasicBlock] with value
      rw [emitBasicBlock_return_render hvalue whole]
      simp [basicBlock?, resultValue?, hvalue]
  | .unreach type =>
      have hrender :=
        emitBasicBlock_unreachable_render hemitted
      rw [hrender]
      simp [basicBlock?]
  | .oset objectId index argument next purity =>
      have whole := hemitted
      lowering_cases hemitted [Direct.emitBasicBlock] with object value indexExpression nextStatements
      subst hemitted
      rw [emitBasicBlock_objectSet_render hobject hindexExpression hvalue hnextStatements whole]
      simp [basicBlock?, resultValue?, hobject, hvalue, hindexExpression,
        emitBasicBlock_text hnextStatements]
  | .uset objectId index valueId next purity =>
      have whole := hemitted
      lowering_cases hemitted [Direct.emitBasicBlock] with object value indexExpression nextStatements
      subst hemitted
      rw [emitBasicBlock_usizeSet_render hobject hindexExpression hvalue hnextStatements whole]
      simp [basicBlock?, resultValue?, hobject, hvalue, hindexExpression,
        emitBasicBlock_text hnextStatements]
  | .sset objectId wordIndex offset valueId type next purity =>
      have whole := hemitted
      lowering_cases hemitted [Direct.emitBasicBlock] with update nextStatements
      subst hemitted
      have hupdateWhole := hupdate
      lowering_cases hupdate [Direct.emitScalarUpdate] with object value operation offsetExpression
      subst hupdate
      rw [emitBasicBlock_scalarSet_render hobject hvalue hoperation hoffsetExpression hupdateWhole
        hnextStatements whole]
      simp [basicBlock?, resultValue?, hobject, hvalue, hoperation, hoffsetExpression, hupdateWhole,
        emitBasicBlock_text hnextStatements]
  | .setTag fvarId tag next purity =>
      have whole := hemitted
      lowering_cases hemitted [Direct.emitBasicBlock] with value tagExpression nextStatements
      subst hemitted
      rw [emitBasicBlock_setTag_render hvalue htagExpression hnextStatements whole]
      simp [basicBlock?, resultValue?, hvalue, htagExpression, emitBasicBlock_text hnextStatements]
  | .inc fvarId count check persistent next purity =>
      have whole := hemitted
      cases persistent with
      | true =>
          lowering_cases hemitted [Direct.emitBasicBlock]
          rw [emitBasicBlock_increment_persistent_render hemitted whole]
          simpa [basicBlock?] using emitBasicBlock_text hemitted
      | false =>
          lowering_cases hemitted [Direct.emitBasicBlock] with increment nextStatements
          subst hemitted
          have hcopy := hincrement
          lowering_cases hcopy [Direct.emitIncrement] with value one literal
          all_goals
            have hlocal := (Direct.Context.objectLocal_certificate hvalue).1
            rw [emitBasicBlock_increment_render hlocal hincrement hnextStatements whole]
            simp [basicBlock?, resultValue?, hlocal, hincrement, emitBasicBlock_text hnextStatements]
  | .dec fvarId count check persistent objects next purity =>
      have whole := hemitted
      cases persistent with
      | true =>
          lowering_cases hemitted [Direct.emitBasicBlock]
          rw [emitBasicBlock_decrement_persistent_render hemitted whole]
          simpa [basicBlock?] using emitBasicBlock_text hemitted
      | false =>
          lowering_cases hemitted [Direct.emitBasicBlock] with decrement nextStatements
          subst hemitted
          obtain ⟨value, hvalue⟩ : ∃ value, context.local fvarId = .ok value := by
            lowering_cases hdecrement [Direct.emitDecrement] with one value objectCount literal
            all_goals exact ⟨value, hvalue⟩
          rw [emitBasicBlock_decrement_render hvalue hdecrement hnextStatements whole]
          simp [basicBlock?, resultValue?, hvalue, hdecrement, emitBasicBlock_text hnextStatements]
  | .del fvarId next purity =>
      have whole := hemitted
      lowering_cases hemitted [Direct.emitBasicBlock] with value nextStatements
      subst hemitted
      rw [emitBasicBlock_delete_render hvalue hnextStatements whole]
      simp [basicBlock?, resultValue?, hvalue, emitBasicBlock_text hnextStatements]

termination_by 6 * sizeOf code + 4
decreasing_by all_goals decreasing_tactic

end CertiLean.EmitC.ConstructorCorrespondence
