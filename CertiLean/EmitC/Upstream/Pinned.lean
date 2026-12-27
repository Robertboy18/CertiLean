/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Term

public import Lean.Compiler.LCNF.EmitC

import all Lean.Compiler.LCNF.EmitC

/-!
# Lean 4.37's C emitter stages

The emitter's context, state, output class and actions are private. Package them together so
the public interface never has to name a private type. The implementation of `pinned` below
contains only the original declarations. A renamed stage or changed type fails elaboration.
-/

namespace CertiLean.EmitC.UpstreamBridge

open Lean Lean.Compiler.LCNF

open Elab Term in
/-- Name a private declaration of the pinned emitter. -/
local elab:max "pinned% " id:ident : term => do
  let src := mkPrivateNameCore `Lean.Compiler.LCNF.EmitC (`Lean.Compiler.LCNF ++ id.getId)
  unless (← getEnv).contains src do
    throwError "pinned EmitC declaration is unavailable: {id}"
  return Lean.mkConst src

public section

/-- The emitter reads a context and updates the output buffer and name caches. -/
abbrev Action (Context State : Type) := ReaderT Context (StateRefT State CompilerM)

/-- The types of the stages used by `emitCForDecls` and their auxiliary actions. -/
structure Stages where
  Context : Type
  State : Type
  Text : Type → Type
  context : (localDecls : Array (Decl .impure)) → (otherModuleDecls : Array (Signature .impure)) →
    (modName currFn : Name) → (currParams : Array (Param .impure)) → Context
  state : (buf : String) → (varMangleCache funMangleCache funInitMangleCache : Std.HashMap Name String) →
    State
  buf : (self : State) → String
  text : {α : Type} → ToString α → Text α
  nameText : Text Name
  fvarText : Text FVarId
  argText : Text (Arg .impure)
  leanMainFn : String
  getModName : Action Context State Name
  getModInitFn : (phases : IRPhases) → Action Context State String
  getLocalDecls : Action Context State (Array (Decl .impure))
  emit : {α : Type} → Text α → α → Action Context State Unit
  emitLn : {α : Type} → Text α → α → Action Context State Unit
  emitLns : {α : Type} → Text α → List α → Action Context State Unit
  emitCApp1 : {α : Type} → Text α → String → α → Action Context State Unit
  toCName : (n : Name) → Action Context State String
  emitCName : (n : Name) → Action Context State Unit
  emitCInitName : (n : Name) → Action Context State Unit
  unboxOpName : (t : Expr) → String
  withErrRet : (emitIORes : Action Context State Unit) → Action Context State Unit
  emitMarkPersistent : (decl : Decl .impure) → Action Context State Unit
  emitDeclInit : (decl : Decl .impure) → (isBuiltin : Bool) → Action Context State Unit
  emitFileHeader : Action Context State Unit
  emitFnDecls : Action Context State Unit
  emitFns : Action Context State Unit
  emitInitFn : (phases : IRPhases) → Action Context State Unit
  emitLegacyInitFn : Action Context State Unit
  emitMainFnIfNeeded : Action Context State Unit
  emitFileFooter : Action Context State Unit
  main : Action Context State Unit

/-- The exact stages of `Lean.Compiler.LCNF.EmitC`. Only the proofs need to unfold this value. -/
def pinned : Stages where
  Context := pinned% Context
  State := pinned% State
  Text := pinned% EmitToString
  context := pinned% Context.mk
  state := pinned% State.mk
  buf := pinned% State.buf
  text := @pinned% instEmitToStringOfToString
  nameText := pinned% instEmitToStringName
  fvarText := pinned% instEmitToStringFVarId
  argText := pinned% instEmitToStringArgImpure
  leanMainFn := pinned% leanMainFn
  getModName := pinned% getModName
  getModInitFn := pinned% getModInitFn
  getLocalDecls := pinned% getLocalDecls
  emit := @pinned% emit
  emitLn := @pinned% emitLn
  emitLns := @pinned% emitLns
  emitCApp1 := @pinned% emitCApp1
  toCName := pinned% toCName
  emitCName := pinned% emitCName
  emitCInitName := pinned% emitCInitName
  unboxOpName := pinned% ImpureType.Lean.Expr.unboxOpName
  withErrRet := pinned% withErrRet
  emitMarkPersistent := pinned% emitMarkPersistent
  emitDeclInit := pinned% emitDeclInit
  emitFileHeader := pinned% emitFileHeader
  emitFnDecls := pinned% emitFnDecls
  emitFns := pinned% emitFns
  emitInitFn := pinned% emitInitFn
  emitLegacyInitFn := pinned% emitLegacyInitFn
  emitMainFnIfNeeded := pinned% emitMainFnIfNeeded
  emitFileFooter := pinned% emitFileFooter
  main := pinned% main

end

end CertiLean.EmitC.UpstreamBridge
