/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Text.Let
import LeanCodegen.EmitC.TailCall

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

namespace LeanCodegen.EmitC.ConstructorCorrespondence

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
    Bool → List (Alt .impure) → Direct.EmitResult String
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
    List (Alt .impure) → Direct.EmitResult String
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
    (context : Direct.Context) : Cases .impure → Direct.EmitResult String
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
  by_cases hobject : Direct.isObjectType type
  · simp only [Direct.emitTag, hlocal, htype, hobject, ite_eq_left]
      at hemitted
    injection hemitted with hequal
    rw [← hequal]
    simp [emittedTag, hobject]
  · simp only [Direct.emitTag, hlocal, htype, hobject]
      at hemitted
    injection hemitted with hequal
    rw [← hequal]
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
      cases alternative with
      | alt _ _ _ himpure =>
          cases himpure
      | ctorAlt info code =>
          cases alternatives with
          | nil =>
              cases hbody : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hbody]
                    at hemitted
                  change Except.error error = Except.ok arms at hemitted
                  cases hemitted
              | ok body =>
                  cases replaceFinal <;>
                    simp only [Direct.emitSwitchArms, hbody]
                      at hemitted <;>
                    injection hemitted with hequal <;>
                    rw [← hequal] <;>
                    simp [switchArms,
                      hbody, Surface.Statement.renderArms,
                      Surface.Statement.renderAll,
                      String.append_assoc, Bind.bind,
                      Pure.pure, Except.bind,
                      Except.pure]
          | cons next rest =>
              cases hbody : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hbody]
                    at hemitted
                  change Except.error error = Except.ok arms at hemitted
                  cases hemitted
              | ok body =>
                  cases hrest :
                      Direct.emitSwitchArms context replaceFinal
                        (next :: rest) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hbody, hrest]
                        at hemitted
                      change Except.error error = Except.ok arms
                        at hemitted
                      cases hemitted
                  | ok restArms =>
                      simp only [Direct.emitSwitchArms, hbody, hrest]
                        at hemitted
                      change
                        Except.ok
                            ((some info.cidx, [body]) :: restArms) =
                          Except.ok arms at hemitted
                      injection hemitted with hequal
                      rw [← hequal]
                      have hrestRender :=
                        inductionHypothesis hrest
                      simp only [switchArms, hbody]
                      rw [hrestRender]
                      simp [Surface.Statement.renderArms,
                        Surface.Statement.renderAll,
                        Bind.bind, Pure.pure, Except.bind, Except.pure]
      | default code =>
          cases alternatives with
          | nil =>
              cases hbody : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hbody]
                    at hemitted
                  change Except.error error = Except.ok arms at hemitted
                  cases hemitted
              | ok body =>
                  simp only [Direct.emitSwitchArms, hbody]
                    at hemitted
                  injection hemitted with hequal
                  rw [← hequal]
                  simp [switchArms,
                    hbody, Surface.Statement.renderArms,
                    Surface.Statement.renderAll,
                    Bind.bind,
                    Pure.pure, Except.bind,
                    Except.pure]
          | cons next rest =>
              cases hbody : Direct.emitCode context code with
              | error error =>
                  simp only [Direct.emitSwitchArms, hbody]
                    at hemitted
                  change Except.error error = Except.ok arms at hemitted
                  cases hemitted
              | ok body =>
                  cases hrest :
                      Direct.emitSwitchArms context replaceFinal
                        (next :: rest) with
                  | error error =>
                      simp only [Direct.emitSwitchArms, hbody, hrest]
                        at hemitted
                      change Except.error error = Except.ok arms
                        at hemitted
                      cases hemitted
                  | ok restArms =>
                      simp only [Direct.emitSwitchArms, hbody, hrest]
                        at hemitted
                      change
                        Except.ok ((none, [body]) :: restArms) =
                          Except.ok arms at hemitted
                      injection hemitted with hequal
                      rw [← hequal]
                      have hrestRender :=
                        inductionHypothesis hrest
                      simp only [switchArms, hbody]
                      rw [hrestRender]
                      simp [Surface.Statement.renderArms,
                        Surface.Statement.renderAll,
                        String.append_assoc, Bind.bind, Pure.pure,
                        Except.bind, Except.pure]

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
  cases alternatives with
  | nil =>
      cases harms :
          Direct.emitSwitchArms context
            (Direct.switchReplacesFinal []) [] with
      | error error =>
          simp only [Direct.emitCaseAlternatives, harms] at hemitted
          change Except.error error = Except.ok statement at hemitted
          cases hemitted
      | ok arms =>
          simp only [Direct.emitCaseAlternatives, harms] at hemitted
          change
            Except.ok (Surface.Statement.switch tag arms) =
              Except.ok statement at hemitted
          injection hemitted with hequal
          rw [← hequal]
          simpa [caseAlternatives] using
            (switch_render
              (tag := tag) harms)
  | cons first rest =>
      cases first with
      | alt _ _ _ himpure =>
          cases himpure
      | default code =>
          cases harms :
              Direct.emitSwitchArms context
                (Direct.switchReplacesFinal
                  (.default code :: rest))
                (.default code :: rest) with
          | error error =>
              simp only [Direct.emitCaseAlternatives, harms]
                at hemitted
              change Except.error error = Except.ok statement
                at hemitted
              cases hemitted
          | ok arms =>
              simp only [Direct.emitCaseAlternatives, harms]
                at hemitted
              change
                Except.ok (Surface.Statement.switch tag arms) =
                  Except.ok statement at hemitted
              injection hemitted with hequal
              rw [← hequal]
              simpa [caseAlternatives] using
                (switch_render
                  (tag := tag) harms)
      | ctorAlt info thenCode =>
          cases rest with
          | nil =>
              cases harms :
                  Direct.emitSwitchArms context
                    (Direct.switchReplacesFinal
                      [.ctorAlt info thenCode])
                    [.ctorAlt info thenCode] with
              | error error =>
                  simp only [Direct.emitCaseAlternatives, harms]
                    at hemitted
                  change Except.error error = Except.ok statement
                    at hemitted
                  cases hemitted
              | ok arms =>
                  simp only [Direct.emitCaseAlternatives, harms]
                    at hemitted
                  change
                    Except.ok (Surface.Statement.switch tag arms) =
                      Except.ok statement at hemitted
                  injection hemitted with hequal
                  rw [← hequal]
                  simpa [caseAlternatives] using
                    (switch_render
                      (tag := tag) harms)
          | cons second tail =>
              cases tail with
              | nil =>
                  cases second with
                  | alt _ _ _ himpure =>
                      cases himpure
                  | ctorAlt elseInfo elseCode =>
                      cases hthen :
                          Direct.emitCode context thenCode with
                      | error error =>
                          simp only [Direct.emitCaseAlternatives, hthen]
                            at hemitted
                          change
                            Except.error error = Except.ok statement
                            at hemitted
                          cases hemitted
                      | ok thenBranch =>
                          cases helse :
                              Direct.emitCode context elseCode with
                          | error error =>
                              simp only
                                [Direct.emitCaseAlternatives,
                                  hthen, helse]
                                at hemitted
                              change
                                Except.error error =
                                  Except.ok statement
                                at hemitted
                              cases hemitted
                          | ok elseBranch =>
                              cases hliteral :
                                  Direct.natLiteral context info.cidx with
                              | error error =>
                                  simp only
                                    [Direct.emitCaseAlternatives,
                                      hthen, helse, hliteral]
                                    at hemitted
                                  change
                                    Except.error error =
                                      Except.ok statement
                                    at hemitted
                                  cases hemitted
                              | ok literal =>
                                  simp only
                                    [Direct.emitCaseAlternatives,
                                      hthen, helse, hliteral]
                                    at hemitted
                                  change
                                    Except.ok
                                        (Surface.Statement.ifThenElse
                                          .code
                                          (.binary .equal tag literal
                                            (.int .signed))
                                          thenBranch elseBranch) =
                                      Except.ok statement at hemitted
                                  injection hemitted with hequal
                                  rw [← hequal]
                                  simp [caseAlternatives,
                                    hthen, helse, hliteral,
                                    Surface.Statement.render,
                                    Surface.Expr.render,
                                    Surface.BinaryOperation.render,
                                    Bind.bind, Pure.pure,
                                    Except.bind,
                                    Except.pure, String.append_assoc]
                  | default elseCode =>
                      cases hthen :
                          Direct.emitCode context thenCode with
                      | error error =>
                          simp only [Direct.emitCaseAlternatives, hthen]
                            at hemitted
                          change
                            Except.error error = Except.ok statement
                            at hemitted
                          cases hemitted
                      | ok thenBranch =>
                          cases helse :
                              Direct.emitCode context elseCode with
                          | error error =>
                              simp only
                                [Direct.emitCaseAlternatives,
                                  hthen, helse]
                                at hemitted
                              change
                                Except.error error =
                                  Except.ok statement
                                at hemitted
                              cases hemitted
                          | ok elseBranch =>
                              cases hliteral :
                                  Direct.natLiteral context info.cidx with
                              | error error =>
                                  simp only
                                    [Direct.emitCaseAlternatives,
                                      hthen, helse, hliteral]
                                    at hemitted
                                  change
                                    Except.error error =
                                      Except.ok statement
                                    at hemitted
                                  cases hemitted
                              | ok literal =>
                                  simp only
                                    [Direct.emitCaseAlternatives,
                                      hthen, helse, hliteral]
                                    at hemitted
                                  change
                                    Except.ok
                                        (Surface.Statement.ifThenElse
                                          .code
                                          (.binary .equal tag literal
                                            (.int .signed))
                                          thenBranch elseBranch) =
                                      Except.ok statement at hemitted
                                  injection hemitted with hequal
                                  rw [← hequal]
                                  simp [caseAlternatives,
                                    hthen, helse, hliteral,
                                    Surface.Statement.render,
                                    Surface.Expr.render,
                                    Surface.BinaryOperation.render,
                                    Bind.bind, Pure.pure,
                                    Except.bind,
                                    Except.pure, String.append_assoc]
              | cons third remaining =>
                  let replaceFinal :=
                    Direct.switchReplacesFinal
                      (Alt.ctorAlt info thenCode ::
                        second :: third :: remaining)
                  cases harms :
                      Direct.emitSwitchArms context replaceFinal
                        (Alt.ctorAlt info thenCode ::
                          second :: third :: remaining) with
                  | error error =>
                      simp only [Direct.emitCaseAlternatives]
                        at hemitted
                      change
                        (do
                          let arms ←
                            Direct.emitSwitchArms context replaceFinal
                              (Alt.ctorAlt info thenCode ::
                                second :: third :: remaining)
                          return Surface.Statement.switch tag arms) =
                          Except.ok statement at hemitted
                      rw [harms] at hemitted
                      change
                        Except.error error = Except.ok statement
                        at hemitted
                      cases hemitted
                  | ok arms =>
                      simp only [Direct.emitCaseAlternatives]
                        at hemitted
                      change
                        (do
                          let arms ←
                            Direct.emitSwitchArms context replaceFinal
                              (Alt.ctorAlt info thenCode ::
                                second :: third :: remaining)
                          return Surface.Statement.switch tag arms) =
                          Except.ok statement at hemitted
                      rw [harms] at hemitted
                      change
                        Except.ok
                            (Surface.Statement.switch tag arms) =
                          Except.ok statement at hemitted
                      injection hemitted with hequal
                      rw [← hequal]
                      simpa [caseAlternatives] using
                        (switch_render
                          (tag := tag) harms)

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
      cases htag : Direct.emitTag context discriminant with
      | error error =>
          simp only [Direct.emitCases, htag] at hemitted
          change Except.error error = Except.ok statement at hemitted
          cases hemitted
      | ok tag =>
          simp only [Direct.emitCases, htag] at hemitted
          have halternatives :=
            emitCaseAlternatives_render hemitted
          simpa [emittedCases, htag, Bind.bind, Except.bind] using
            halternatives

/-- The expression of a successful `Direct.parameterExpression parameter` renders as the C name of the parameter's
binder. -/
theorem parameterExpression_render
    {parameter : Param .impure}
    {expression : Surface.Expr}
    (hemitted :
      Direct.parameterExpression parameter = .ok expression) :
    expression.render =
      Direct.binderName parameter.binderName := by
  cases htype : Direct.ofImpureType parameter.type with
  | error error =>
      simp only [Direct.parameterExpression, htype] at hemitted
      change Except.error error = Except.ok expression at hemitted
      cases hemitted
  | ok type =>
      simp only [Direct.parameterExpression, htype] at hemitted
      change
        Except.ok
            (Surface.Expr.local
              (Direct.binderName parameter.binderName) type) =
          Except.ok expression at hemitted
      injection hemitted with hequal
      rw [← hequal]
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
      jumpAssignments assignments := by
  induction assignments generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      rw [← hequal]
      simp [Surface.Statement.renderAll,
        jumpAssignments]
  | cons assignment assignments inductionHypothesis =>
      rcases assignment with ⟨parameter, value⟩
      cases hparameter :
        Direct.parameterExpression parameter with
      | error error =>
          simp only [List.mapM_cons, hparameter] at hemitted
          change Except.error error = Except.ok statements at hemitted
          cases hemitted
      | ok expression =>
          cases hrest :
              assignments.mapM (fun assignment => do
                return Surface.Statement.assign
                  (← Direct.parameterExpression assignment.1)
                  assignment.2) with
          | error error =>
              simp only [List.mapM_cons, hparameter, hrest] at hemitted
              change Except.error error = Except.ok statements at hemitted
              cases hemitted
          | ok rest =>
              simp only [List.mapM_cons, hparameter, hrest] at hemitted
              change
                Except.ok
                    (Surface.Statement.assign expression value :: rest) =
                  Except.ok statements at hemitted
              injection hemitted with hequal
              rw [← hequal]
              have hparameterRender :=
                parameterExpression_render hparameter
              have hrestRender :=
                inductionHypothesis hrest
              simp [Surface.Statement.renderAll,
                Surface.Statement.render,
                jumpAssignments,
                hparameterRender, hrestRender]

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

/-- If `triples.filterMapM emitTailAssignment` succeeds, the resulting statements render as
`tailAssignments triples`. -/
theorem tailAssignments_render
    {triples : List TailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailAssignment = .ok statements) :
    Surface.Statement.renderAll statements =
      tailAssignments triples := by
  induction triples generalizing statements with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure]
        at hemitted
      injection hemitted with hequal
      rw [← hequal]
      simp [Surface.Statement.renderAll,
        tailAssignments]
  | cons triple triples inductionHypothesis =>
      rcases triple with ⟨⟨parameter, argument⟩, surfaceArgument⟩
      cases hsame :
          Direct.parameterEqualsArgument parameter argument with
      | true =>
          simp only [List.filterMapM_cons, emitTailAssignment,
            hsame, ite_true, pure, Bind.bind, Pure.pure,
            Except.bind, Except.pure] at hemitted
          have hrest := inductionHypothesis hemitted
          simpa [tailAssignments, hsame] using hrest
      | false =>
          cases hparameter :
              Direct.parameterExpression parameter with
          | error error =>
              simp only [List.filterMapM_cons, emitTailAssignment,
                hsame, hparameter, Bind.bind, Except.bind]
                at hemitted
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
                  rw [← hequal]
                  have hparameterRender :=
                    parameterExpression_render hparameter
                  have hrestRender := inductionHypothesis hrest
                  simp [Surface.Statement.renderAll,
                    Surface.Statement.render,
                    tailAssignments, hsame,
                    hparameterRender, hrestRender,
                    String.append_assoc]

/-- If `triples.filterMapM emitTailDeclaration` succeeds, `tailDeclarations triples` is `some` of the rendered
statements. -/
theorem tailDeclarations_render
    {triples : List IndexedTailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailDeclaration = .ok statements) :
    tailDeclarations triples =
      some (Surface.Statement.renderAll statements) := by
  induction triples generalizing statements with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure]
        at hemitted
      injection hemitted with hequal
      rw [← hequal]
      simp [tailDeclarations,
        Surface.Statement.renderAll]
  | cons triple triples inductionHypothesis =>
      rcases triple with
        ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
      cases hsame :
          Direct.parameterEqualsArgument parameter argument with
      | true =>
          simp only [List.filterMapM_cons, emitTailDeclaration,
            hsame, ite_true, pure, Bind.bind, Pure.pure,
            Except.bind, Except.pure] at hemitted
          have hrest := inductionHypothesis hemitted
          simpa [tailDeclarations, hsame] using hrest
      | false =>
          cases htype :
              Direct.ofImpureType parameter.type with
          | error error =>
              simp only [List.filterMapM_cons,
                emitTailDeclaration, hsame, htype,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok type =>
              cases hrest :
                  triples.filterMapM emitTailDeclaration with
              | error error =>
                  simp only [List.filterMapM_cons,
                    emitTailDeclaration, hsame, htype,
                    hrest, Bind.bind, Pure.pure, Except.bind,
                    Except.pure] at hemitted
                  cases hemitted
              | ok rest =>
                  simp only [List.filterMapM_cons,
                    emitTailDeclaration, hsame, htype,
                    hrest, Bind.bind, Pure.pure, Except.bind,
                    Except.pure] at hemitted
                  injection hemitted with hequal
                  rw [← hequal]
                  have hrestRender :=
                    inductionHypothesis hrest
                  simp [tailDeclarations, hsame,
                    resultValue?, htype, hrestRender,
                    Surface.Statement.renderAll,
                    Surface.Statement.declare_render,
                    Surface.StorageClass.render,
                    Surface.Initializer.render,
                    String.append_assoc]

/-- If `triples.filterMapM emitTailCopy` succeeds, the resulting statements render as `tailCopies triples`. -/
theorem tailCopies_render
    {triples : List IndexedTailCallTriple}
    {statements : List Surface.Statement}
    (hemitted :
      triples.filterMapM emitTailCopy = .ok statements) :
    Surface.Statement.renderAll statements =
      tailCopies triples := by
  induction triples generalizing statements with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure]
        at hemitted
      injection hemitted with hequal
      rw [← hequal]
      simp [Surface.Statement.renderAll, tailCopies]
  | cons triple triples inductionHypothesis =>
      rcases triple with
        ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
      cases hsame :
          Direct.parameterEqualsArgument parameter argument with
      | true =>
          simp only [List.filterMapM_cons, emitTailCopy, hsame,
            ite_true, pure, Bind.bind, Pure.pure, Except.bind,
            Except.pure] at hemitted
          have hrest := inductionHypothesis hemitted
          simpa [tailCopies, hsame] using hrest
      | false =>
          cases htype :
              Direct.ofImpureType parameter.type with
          | error error =>
              simp only [List.filterMapM_cons, emitTailCopy, hsame,
                htype, Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok type =>
              cases hparameter :
                  Direct.parameterExpression parameter with
              | error error =>
                  simp only [List.filterMapM_cons, emitTailCopy,
                    hsame, htype, hparameter, Bind.bind,
                    Except.bind] at hemitted
                  cases hemitted
              | ok expression =>
                  cases hrest :
                      triples.filterMapM emitTailCopy with
                  | error error =>
                      simp only [List.filterMapM_cons, emitTailCopy,
                        hsame, htype, hparameter, hrest,
                        Bind.bind, Pure.pure, Except.bind,
                        Except.pure] at hemitted
                      cases hemitted
                  | ok rest =>
                      simp only [List.filterMapM_cons, emitTailCopy,
                        hsame, htype, hparameter, hrest,
                        Bind.bind, Pure.pure, Except.bind,
                        Except.pure] at hemitted
                      injection hemitted with hequal
                      rw [← hequal]
                      have hparameterRender :=
                        parameterExpression_render hparameter
                      have hrestRender :=
                        inductionHypothesis hrest
                      simp [Surface.Statement.renderAll,
                        Surface.Statement.render,
                        Surface.Expr.render, tailCopies,
                        hsame, hparameterRender, hrestRender,
                        String.append_assoc]
                      rfl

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
      Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]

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
      Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]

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
  cases hobjectLocal : context.objectLocal fvarId with
  | error error =>
      simp only [Direct.emitIncrement, hobjectLocal, Bind.bind,
        Except.bind] at hincrement
      cases hincrement
  | ok objectValue =>
      have objectCertificate :=
        Direct.Context.objectLocal_certificate hobjectLocal
      have objectValue_eq : objectValue = value :=
        Except.ok.inj (objectCertificate.1.symm.trans hlocal)
      subst objectValue
      have hincrementRender :=
        emitIncrement_render hobjectLocal hincrement
      simp [Surface.Statement.renderAll, hincrementRender]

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
      Surface.Statement.renderAll nextStatements := by
  simp only [Direct.emitBasicBlock, hnext] at hemitted
  injection hemitted with hequal
  rw [← hequal]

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

/-- If `Direct.emitBasicBlock` succeeds on a `jmp` to the join point `join` with as many arguments as parameters, whose
arguments emit as `values` and whose parameter assignments emit, the block renders as `emittedJump join values`. -/
theorem emitBasicBlock_jump_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {values : List Surface.Expr}
    {assignments statements : List Surface.Statement}
    (hjoin : context.joinInfo fvarId = some join)
    (harity : arguments.size = join.params.size)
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
  simp only [Direct.emitBasicBlock, hjoin, harity,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvalues]
    at hemitted
  change
    (do
      let assignments ←
        (join.params.toList.zip values).mapM
          (fun assignment => do
            return Surface.Statement.assign
              (← Direct.parameterExpression assignment.1)
              assignment.2)
      return assignments ++
        [Surface.Statement.goto
          (Direct.binderName join.binderName)]) =
      Except.ok statements
    at hemitted
  rw [hassignments] at hemitted
  change
    Except.ok
        (assignments ++
          [Surface.Statement.goto
            (Direct.binderName join.binderName)]) =
      Except.ok statements at hemitted
  injection hemitted with hequal
  rw [← hequal]
  rw [statement_renderAll_append]
  have hassignmentsRender :=
    jumpAssignments_render hassignments
  simp [Surface.Statement.renderAll, Surface.Statement.render,
    emittedJump, hassignmentsRender, String.append_assoc]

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
          cases htailEmission :
              Direct.emitTailCall context declaration with
          | error error =>
              simp only [Direct.emitBasicBlock, htail, ite_true,
                htailEmission] at hemitted
              cases hemitted
          | ok tailStatements =>
              have htailEmitted :=
                emitTailCall_text htailEmission
              have hrender :=
                emitBasicBlock_tailCall_render
                  htail htailEmission hemitted
              rw [hrender]
              simpa [basicBlock?, htail] using
                htailEmitted
      | false =>
          cases hlet :
              Direct.emitLet context declaration with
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
                  have hletEmitted :=
                    emitLet_text hlet
                  have hnextEmitted :=
                    emitBasicBlock_text hnext
                  have hrender :=
                    emitBasicBlock_let_render
                      htail hlet hnext hemitted
                  rw [hrender]
                  simp [basicBlock?, htail,
                    hletEmitted, hnextEmitted]
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      cases hnext :
          Direct.emitBasicBlock context next with
      | error error =>
          simp only [Direct.emitBasicBlock, hnext] at hemitted
          cases hemitted
      | ok nextStatements =>
          have hnextEmitted :=
            emitBasicBlock_text hnext
          have hrender :=
            emitBasicBlock_joinPoint_render hnext hemitted
          rw [hrender]
          simpa [basicBlock?] using hnextEmitted
  | .jmp fvarId arguments =>
      cases hjoin : context.joinInfo fvarId with
      | none =>
          simp only [Direct.emitBasicBlock, hjoin] at hemitted
          cases hemitted
      | some join =>
          by_cases harity :
              arguments.size = join.params.size
          · cases hvalues :
                Direct.emitArgs context arguments with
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
                          (← Direct.parameterExpression
                            assignment.1)
                          assignment.2) with
                | error error =>
                    simp only [Direct.emitBasicBlock, hjoin, harity,
                      bne_self_eq_false, Bool.false_eq_true,
                      ↓reduceIte, hvalues, Bind.bind, Except.bind]
                      at hemitted
                    erw [hassignments] at hemitted
                    cases hemitted
                | ok assignments =>
                    have hrender :=
                      emitBasicBlock_jump_render
                        hjoin harity hvalues hassignments hemitted
                    rw [hrender]
                    simp [basicBlock?, hjoin, harity,
                      resultValue?, hvalues]
                    erw [hassignments]
                    rfl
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
          have hrender :=
            emitBasicBlock_cases_render hcases hemitted
          rw [hrender.1]
          simp [basicBlock?, resultValue?, hrender.2]
  | .return fvarId =>
      cases hlocal : context.local fvarId with
      | error error =>
          simp only [Direct.emitBasicBlock, hlocal] at hemitted
          cases hemitted
      | ok value =>
          have hrender :=
            emitBasicBlock_return_render hlocal hemitted
          rw [hrender]
          simp [basicBlock?, resultValue?, hlocal]
  | .unreach type =>
      have hrender :=
        emitBasicBlock_unreachable_render hemitted
      rw [hrender]
      simp [basicBlock?]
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
                        hvalue, hindex, hnext, Bind.bind, Except.bind]
                        at hemitted
                      cases hemitted
                  | ok nextStatements =>
                      have hnextEmitted :=
                        emitBasicBlock_text hnext
                      have hrender :=
                        emitBasicBlock_objectSet_render
                          hobject hindex hvalue hnext hemitted
                      rw [hrender]
                      simp [basicBlock?, resultValue?,
                        hobject, hvalue, hindex, hnextEmitted]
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
                        hvalue, hindex, hnext, Bind.bind, Except.bind]
                        at hemitted
                      cases hemitted
                  | ok nextStatements =>
                      have hnextEmitted :=
                        emitBasicBlock_text hnext
                      have hrender :=
                        emitBasicBlock_usizeSet_render
                          hobject hindex hvalue hnext hemitted
                      rw [hrender]
                      simp [basicBlock?, resultValue?,
                        hobject, hvalue, hindex, hnextEmitted]
  | .sset objectId wordIndex offset valueId type next purity =>
      cases hupdate :
          Direct.emitScalarUpdate
            context objectId wordIndex offset valueId type with
      | error error =>
          simp only [Direct.emitBasicBlock, hupdate,
            Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok update =>
          cases hobject : context.local objectId with
          | error error =>
              simp only [Direct.emitScalarUpdate, hobject]
                at hupdate
              cases hupdate
          | ok object =>
              cases hvalue : context.local valueId with
              | error error =>
                  simp only [Direct.emitScalarUpdate, hobject,
                    hvalue] at hupdate
                  cases hupdate
              | ok value =>
                  cases hoperation :
                      Direct.scalarUpdateName? type with
                  | none =>
                      simp only [Direct.emitScalarUpdate, hobject,
                        hvalue, hoperation] at hupdate
                      cases hupdate
                  | some operation =>
                      cases hoffset :
                          Direct.offsetExpression
                            context wordIndex offset with
                      | error error =>
                          simp only [Direct.emitScalarUpdate, hobject,
                            hvalue, hoperation] at hupdate
                          rw [hoffset] at hupdate
                          cases hupdate
                      | ok offsetExpression =>
                          cases hnext :
                              Direct.emitBasicBlock context next with
                          | error error =>
                              simp only [Direct.emitBasicBlock,
                                hupdate, hnext, Bind.bind,
                                Except.bind] at hemitted
                              cases hemitted
                          | ok nextStatements =>
                              have hnextEmitted :=
                                emitBasicBlock_text hnext
                              have hrender :=
                                emitBasicBlock_scalarSet_render
                                  hobject hvalue hoperation hoffset
                                  hupdate hnext hemitted
                              rw [hrender]
                              simp [basicBlock?,
                                resultValue?, hobject, hvalue,
                                hoperation, hoffset, hupdate,
                                hnextEmitted]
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
                  have hnextEmitted :=
                    emitBasicBlock_text hnext
                  have hrender :=
                    emitBasicBlock_setTag_render
                      hlocal htag hnext hemitted
                  rw [hrender]
                  simp [basicBlock?, resultValue?, hlocal,
                    htag, hnextEmitted]
  | .inc fvarId count check persistent next purity =>
      cases persistent with
      | true =>
          cases hnext :
              Direct.emitBasicBlock context next with
          | error error =>
              simp only [Direct.emitBasicBlock, hnext] at hemitted
              cases hemitted
          | ok nextStatements =>
              have hnextEmitted :=
                emitBasicBlock_text hnext
              have hrender :=
                emitBasicBlock_increment_persistent_render
                  hnext hemitted
              rw [hrender]
              simpa [basicBlock?] using hnextEmitted
      | false =>
          cases hincrement :
              Direct.emitIncrement context fvarId count check with
          | error error =>
              simp only [Direct.emitBasicBlock, hincrement,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok increment =>
              cases hobjectLocal : context.objectLocal fvarId with
              | error error =>
                  simp only [Direct.emitIncrement, hobjectLocal]
                    at hincrement
                  cases hincrement
              | ok value =>
                  have hlocal :=
                    (Direct.Context.objectLocal_certificate
                      hobjectLocal).1
                  cases hnext :
                      Direct.emitBasicBlock context next with
                  | error error =>
                      simp only [Direct.emitBasicBlock, hincrement,
                        hnext, Bind.bind, Except.bind] at hemitted
                      cases hemitted
                  | ok nextStatements =>
                      have hnextEmitted :=
                        emitBasicBlock_text hnext
                      have hrender :=
                        emitBasicBlock_increment_render
                          hlocal hincrement hnext hemitted
                      rw [hrender]
                      simp [basicBlock?, resultValue?,
                        hlocal, hincrement, hnextEmitted]
  | .dec fvarId count check persistent objects next purity =>
      cases persistent with
      | true =>
          cases hnext :
              Direct.emitBasicBlock context next with
          | error error =>
              simp only [Direct.emitBasicBlock, hnext] at hemitted
              cases hemitted
          | ok nextStatements =>
              have hnextEmitted :=
                emitBasicBlock_text hnext
              have hrender :=
                emitBasicBlock_decrement_persistent_render
                  hnext hemitted
              rw [hrender]
              simpa [basicBlock?] using hnextEmitted
      | false =>
          cases hdecrement :
              Direct.emitDecrement
                context fvarId count check objects with
          | error error =>
              simp only [Direct.emitBasicBlock, hdecrement,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok decrement =>
              by_cases hcount : count = 1
              · cases hlocal : context.local fvarId with
                | error error =>
                    simp only [Direct.emitDecrement, hcount,
                      bne_self_eq_false, Bool.false_eq_true,
                      ↓reduceIte, hlocal] at hdecrement
                    cases hdecrement
                | ok value =>
                    cases hnext :
                        Direct.emitBasicBlock context next with
                    | error error =>
                        simp only [Direct.emitBasicBlock, hdecrement,
                          hnext, Bind.bind, Except.bind] at hemitted
                        cases hemitted
                    | ok nextStatements =>
                        have hnextEmitted :=
                          emitBasicBlock_text hnext
                        have hrender :=
                          emitBasicBlock_decrement_render
                            hlocal hdecrement hnext hemitted
                        rw [hrender]
                        simp [basicBlock?, resultValue?,
                          hlocal, hdecrement, hnextEmitted]
              · have hcountBoolean :
                    (count != 1) = true := by
                  simpa using hcount
                simp only [Direct.emitDecrement, hcountBoolean,
                  ite_true] at hdecrement
                cases hdecrement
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
              have hnextEmitted :=
                emitBasicBlock_text hnext
              have hrender :=
                emitBasicBlock_delete_render
                  hlocal hnext hemitted
              rw [hrender]
              simp [basicBlock?, resultValue?, hlocal,
                hnextEmitted]

termination_by 6 * sizeOf code + 4
decreasing_by all_goals decreasing_tactic

end LeanCodegen.EmitC.ConstructorCorrespondence
