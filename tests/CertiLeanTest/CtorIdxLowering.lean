/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Compiler.LCNF.EmitC
import CertiLean.EmitC.Resolve
import CertiLean.EndToEnd.ByteTagReturns
import CertiLean.Program.Unit
import CertiLean.Tactic.Certify.CodeName
import CertiLean.Tactic.Quote.LCNF
import CertiLean.Tactic.Quote.Surface
import CertiLean.ToClight.Declaration
import CertiLean.ToClight.FunctionBody

/-! Check the byte caller against the live compiler output. A recursive inductive also has
`ctorIdx`, but its implementation takes an object and must not match the byte caller. -/

namespace CertiLeanTest.CtorIdxLowering

open Lean CertiLean.EmitC CertiLean.CompCert.V318

inductive Tone where | low | mid | high
inductive Tree where | leaf | node (left right : Tree)

private abbrev context := LP64ClightContext.context

run_cmd Elab.Command.liftCoreM do
  let boundary : Resolve.RuntimeBoundary := {
    closureMaxArgs := Lean.closureMaxArgs, target := context.target, targetValid := context.targetValid,
    inlineExpansion := fun _ _ _ => none }
  let record (name : Name) (type value : Expr) := addAndCompile <| .defnDecl {
    name := `CertiLeanTest.CtorIdxLowering ++ name, levelParams := []
    type, value, hints := .regular 0, safety := .safe }
  for (spec, constant) in [(``Tone.ctorIdx, `toneBody), (``Tree.ctorIdx, `treeBody)] do
    let name := CertiLean.Tactic.Certify.codeName (← getEnv) spec
    let .ok resolved ← Resolve.prepareFunctionSection #[name] | throwError "could not resolve {name}"
    let some decl := resolved.internalized.declarations.find? (·.name == name)
      | throwError "missing compiled declaration {name}"
    let .ok (some definition) := Direct.emitFunctionDefinition (resolved.context boundary) decl
      | throwError "could not emit {name}"
    record constant (mkConst ``Surface.FunctionDefinition) (toExpr definition)
    if spec == ``Tone.ctorIdx then
      let #[parameter] := decl.params | throwError "expected one argument to {name}"
      let .code code := decl.value | throwError "missing impure body for {name}"
      let .ok paramExpr := CertiLean.Tactic.Quote.quoteParam parameter | throwError "could not quote parameter"
      let .ok codeExpr := CertiLean.Tactic.Quote.quoteCode code | throwError "could not quote code"
      record `toneParameter (CertiLean.Tactic.Quote.atImpure ``Compiler.LCNF.Param) paramExpr
      record `toneCode (CertiLean.Tactic.Quote.atImpure ``Compiler.LCNF.Code) codeExpr
      let .ok sectionUnit := resolved.emit boundary | throwError "could not emit the section of {name}"
      record `toneSection (mkConst ``Surface.TranslationUnit) (toExpr sectionUnit)
      let moduleName ← getMainModule
      let .ok sections := CertiLean.EmitC.Clight.build moduleName resolved.environment resolved.localDeclarations
        | throwError "could not build the initialization and entry-point sections of {name}"
      let file := sections.withFunctionSection sectionUnit context.target.charSignedness
      let rendered := Envelope.fileHeaderText moduleName resolved.environment.imports ++
        sectionUnit.render ++ sections.render ++ Envelope.fileFooterText
      let output ← Compiler.LCNF.emitCForDecls moduleName #[name]
      unless output == rendered do throwError "complete rendered C differs from the public emitter for {name}"
      record `toneFile (mkConst ``Surface.TranslationUnit) (toExpr file)
      record `toneInitializers (mkApp (mkConst ``List [.zero]) (mkConst ``String))
        (toExpr sections.initialization.importedDeclarations)

private def isTagPrototype : Surface.ExternalItem → Bool
  | .functionDeclaration declaration => declaration.name == Surface.HeaderFunction.objectTagNat.symbol
  | _ => false

private def tagPrototype? : Option Surface.FunctionDeclaration := do
  let .functionDeclaration declaration ← toneSection.items.find? isTagPrototype | none
  return declaration

def toneWrapper : Surface.FunctionDeclaration := tagPrototype?.get (by decide +kernel)

theorem enum_wrapper_mem : .functionDeclaration toneWrapper ∈ toneSection.items :=
  List.mem_of_find?_eq_some (p := isTagPrototype) (by with_unfolding_all rfl)

theorem enum_body_mem : .functionDefinition toneBody ∈ toneSection.items :=
  List.mem_of_find?_eq_some (p := fun item => match item with
    | .functionDefinition body => body.name == toneBody.name
    | _ => false) (by with_unfolding_all rfl)

set_option maxRecDepth 8192 in
theorem enum_wrapper_lowering : ToClight.lowerFunctionDeclaration context toneWrapper =
    .ok (ByteTagCaller.lp64Ids.wrapper,
      .function (.internal (OriginalImmediateHeader.wrapperFunction ByteTagCaller.lp64Ids))) := by
  with_unfolding_all rfl

private def lowered? (definition : Surface.FunctionDefinition) : Option Clight.Function :=
  (ToClight.lowerFunction context definition).toOption.map (·.function)

private def layout? (definition : Surface.FunctionDefinition) : Option ByteTagCaller.Layout :=
  (lowered? definition).bind ByteTagCaller.lp64Layout?

private def expected? (definition : Surface.FunctionDefinition) : Option Clight.Function :=
  (layout? definition).map ByteTagCaller.function

example : (expected? toneBody).isSome = true := by decide +kernel
set_option maxRecDepth 8192 in
/-- The whole lowered function, including its local types, temps and calls, matches the model. -/
theorem enum_lowering : lowered? toneBody = expected? toneBody := by with_unfolding_all rfl

def toneFunction : Clight.Function := (lowered? toneBody).get (by decide +kernel)

set_option maxRecDepth 8192 in
theorem enum_returns {program : Concrete.CheckedProgram}
    (unique : (program.input.definitions.map Prod.fst).Nodup)
    (present : ∀ entry ∈ ByteTagCaller.required context ByteTagCaller.lp64Ids,
      entry ∈ program.input.definitions) (value : Tone) :
    CertiLean.EndToEnd.Returns program toneFunction [.uint8 value.ctorIdx.toUInt8]
      (.uint64 (Concrete.Runtime.taggedWord value.ctorIdx)) := by
  let caller := (layout? toneBody).get (by decide +kernel)
  refine CertiLean.EndToEnd.returns_byteTag (caller := caller)
    (encode := fun input : Tone => input.ctorIdx.toUInt8) (index := Tone.ctorIdx) ?_ ?_ unique present ?_ value
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · intro input; cases input <;> rfl

example : (lowered? treeBody).isSome = true := by decide +kernel
example : (expected? treeBody).isNone = true := by decide +kernel

example : ((layout? toneBody).bind fun layout =>
    ByteTagCaller.lp64Layout? (ByteTagCaller.function { layout with saved := layout.parameter })).isNone = true := by
  decide +kernel

end CertiLeanTest.CtorIdxLowering
