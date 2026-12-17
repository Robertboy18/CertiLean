/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Impure.Layout
import CertiLean.Passes.Boxing.Checker

/-!
# Tests for the explicit-boxing and constructor-layout validators

Each validator is run by the kernel on one input it accepts and one it rejects:
`validateExplicitBoxingInput` accepts `fun input => input` and rejects a body with a `box`
let value, which `DeclReady` accepts; `validateCtorLayout` accepts the layout of
`Option.some` (one `tobj` field at index 0) and rejects the same layout with the field at
index 1. A further accepted layout has an object, a `usize` and two scalar fields.
-/

namespace CertiLean.ValidatorTests

open Lean
open Lean.Compiler.LCNF

private def inputId : FVarId := ⟨`input⟩

private def resultId : FVarId := ⟨`result⟩

private def inputParam : Param .impure where
  fvarId := inputId
  binderName := `input
  type := default
  borrow := false

private def globals : GlobalInfo where
  functionArity := fun name =>
    if name == `CertiLean.ValidatorTests.identity then some 1 else none
  constructorTags := fun _ => []

private def mkDecl (code : Code .impure) : Decl .impure where
  name := `CertiLean.ValidatorTests.identity
  levelParams := []
  type := default
  params := #[inputParam]
  value := .code code
  inlineAttr? := none

private def identityDecl : Decl .impure :=
  mkDecl (.return inputId)

private def boxDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := ImpureType.object
      value := .box ImpureType.uint32 inputId
    } (.return resultId)

example :
    validateExplicitBoxingInput globals RuntimeLimits.lean64 identityDecl = true := by
  rfl

example : validateDecl globals RuntimeLimits.lean64 boxDecl = true := by
  rfl

example :
    validateExplicitBoxingInput globals RuntimeLimits.lean64 boxDecl = false := by
  rfl

private def someLayout : CtorLayout where
  ctorInfo := someInfo
  fieldInfo := #[.object 0 ImpureType.tobject]

private def misnumberedLayout : CtorLayout where
  ctorInfo := someInfo
  fieldInfo := #[.object 1 ImpureType.tobject]

private def mixedLayout : CtorLayout where
  ctorInfo := {
    name := `CertiLean.ValidatorTests.mixed
    cidx := 0
    size := 1
    usize := 1
    ssize := 12
  }
  fieldInfo := #[
    .object 0 ImpureType.object,
    .erased,
    .usize 1,
    .scalar 8 0 ImpureType.uint64,
    .scalar 4 8 ImpureType.uint32]

example : validateCtorLayout someLayout = true := by
  rfl

example : validateCtorLayout misnumberedLayout = false := by
  rfl

example : validateCtorLayout { someLayout with fieldInfo := #[.spilled 1 0 ImpureType.tobject] } = false := by
  rfl

example (info : CtorInfo) (depth slot : Nat) (type : Expr) :
    checkCtorField info (.spilled depth slot type) = .error .unsupportedSpilledField := rfl

example : validateCtorLayout mixedLayout = true := by
  rfl

end CertiLean.ValidatorTests
