/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Impure.Check

/-!
# Tests of the impure-LCNF checker

`validateDecl` (LeanCodegen.Impure.Check) on small hand-built declarations: it accepts a valid declaration and
scalar projections, boxes and unboxes of the right types, and rejects an out-of-scope variable, a closure call
without arguments or beyond the closure argument limit, an invalid decrement, and projections, sets, boxes and
unboxes of the wrong type.
-/

namespace LeanCodegen.CheckerTests

open Lean
open Lean.Compiler.LCNF

private def inputId : FVarId := ⟨`input⟩

private def resultId : FVarId := ⟨`result⟩

private def missingId : FVarId := ⟨`missing⟩

private def inputParam : Param .impure where
  fvarId := inputId
  binderName := `input
  type := default
  borrow := false

private def globals : GlobalInfo where
  functionArity := fun name =>
    if name == `LeanCodegen.CheckerTests.identity then some 1 else none
  constructorTags := fun _ => []

private def mkDecl (code : Code .impure) : Decl .impure where
  name := `LeanCodegen.CheckerTests.identity
  levelParams := []
  type := default
  params := #[inputParam]
  value := .code code
  inlineAttr? := none

private def validDecl : Decl .impure :=
  mkDecl (.return inputId)

private def outOfScopeDecl : Decl .impure :=
  mkDecl (.return missingId)

private def emptyClosureCallDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := default
      value := .fvar inputId #[]
    } (.return resultId)

private def oneClosureArgumentLimits : RuntimeLimits where
  wordBytes := 8
  maxClosureArguments := 1

private def tooManyClosureArgumentsDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := default
      value := .fvar inputId #[.fvar inputId, .fvar inputId]
    } (.return resultId)

private def invalidDecrementDecl : Decl .impure :=
  mkDecl <| .dec inputId 2 false false none (.return inputId)

private def validScalarProjectionDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := ImpureType.uint32
      value := .sproj 1 0 inputId
    } (.return resultId)

private def invalidScalarProjectionTypeDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := ImpureType.object
      value := .sproj 1 0 inputId
    } (.return resultId)

private def invalidScalarSetTypeDecl : Decl .impure :=
  mkDecl <|
    .sset inputId 1 0 inputId ImpureType.object
      (.return inputId)

private def validBoxDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := ImpureType.object
      value := .box ImpureType.uint32 inputId
    } (.return resultId)

private def invalidBoxTypeDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := ImpureType.object
      value := .box ImpureType.object inputId
    } (.return resultId)

private def validUnboxDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := ImpureType.uint64
      value := .unbox inputId
    } (.return resultId)

private def invalidUnboxTypeDecl : Decl .impure :=
  mkDecl <|
    .let {
      fvarId := resultId
      binderName := `result
      type := ImpureType.object
      value := .unbox inputId
    } (.return resultId)

example : validateDecl globals RuntimeLimits.lean64 validDecl = true := by
  rfl

example : validateDecl globals RuntimeLimits.lean64 outOfScopeDecl = false := by
  rfl

example : validateDecl globals RuntimeLimits.lean64 emptyClosureCallDecl = false := by
  rfl

example :
    validateDecl globals oneClosureArgumentLimits
      tooManyClosureArgumentsDecl = false := by
  rfl

example : validateDecl globals RuntimeLimits.lean64 invalidDecrementDecl = false := by
  rfl

#guard validateDecl globals RuntimeLimits.lean64 validScalarProjectionDecl

example :
    validateDecl globals RuntimeLimits.lean64
      invalidScalarProjectionTypeDecl = false := by
  rfl

example :
    validateDecl globals RuntimeLimits.lean64 invalidScalarSetTypeDecl =
      false := by
  rfl

#guard validateDecl globals RuntimeLimits.lean64 validBoxDecl

example :
    validateDecl globals RuntimeLimits.lean64 invalidBoxTypeDecl = false := by
  rfl

#guard validateDecl globals RuntimeLimits.lean64 validUnboxDecl

example :
    validateDecl globals RuntimeLimits.lean64 invalidUnboxTypeDecl = false := by
  rfl

end LeanCodegen.CheckerTests
