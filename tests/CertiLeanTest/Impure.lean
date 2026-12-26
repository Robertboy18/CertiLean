/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Impure.Check

section

/-!
# Tests of the impure-LCNF checker

`validateDecl` (CertiLean.Impure.Check) on small hand-built declarations: it accepts a valid declaration and
scalar projections, boxes and unboxes of the right types, and rejects an out-of-scope variable, a closure call
without arguments or beyond the closure argument limit, an invalid decrement, and projections, sets, boxes and
unboxes of the wrong type.
-/

namespace CertiLean.CheckerTests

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
    if name == `CertiLean.CheckerTests.identity then some 1 else none
  constructorTags := fun _ => []

private def mkDecl (code : Code .impure) : Decl .impure where
  name := `CertiLean.CheckerTests.identity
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

end CertiLean.CheckerTests

end

section

/-!
# Readiness of bodies that case on several types with one representation

Impure LCNF names a `cases` on `Bool` and a `cases` on a three-constructor
enumeration by the same representation type `UInt8`. `CasesReady` takes the tags
of each `cases` from the constructors its alternatives name, so one body may case
on both. The tests run `validateDecl` in the kernel (`rfl`): a body that cases on
`Color` and, in one arm, on `Bool` is accepted; a `cases` on `Color` without a
default that misses `blue` is rejected, and so are a `cases` on `Bool` without a
default that misses `false` and a `cases` whose alternatives name constructors of
two types. A `cases` on `Color` with `red` and a default is accepted.
-/

namespace CertiLean.CheckerTests.MixedCases

open Lean
open Lean.Compiler.LCNF

private def colorId : FVarId := ⟨`color⟩

private def flagId : FVarId := ⟨`flag⟩

private def parameter (fvarId : FVarId) (binderName : Name) : Param .impure where
  fvarId := fvarId
  binderName := binderName
  type := ImpureType.uint8
  borrow := false

/-- The tags of `Bool`'s and of a three-constructor `Color`'s constructors. -/
private def globals : GlobalInfo where
  functionArity name := if name = `mixed then some 2 else none
  constructorTags name :=
    if name = `Bool.false ∨ name = `Bool.true then [0, 1]
    else if name = `Color.red ∨ name = `Color.green ∨ name = `Color.blue then
      [0, 1, 2]
    else []

/-- A field-free constructor. -/
private def constructor (name : Name) (index : Nat) : CtorInfo where
  name := name
  cidx := index
  size := 0
  usize := 0
  ssize := 0

private def mkDecl (code : Code .impure) : Decl .impure where
  name := `mixed
  levelParams := []
  type := ImpureType.uint8
  params := #[parameter colorId `color, parameter flagId `flag]
  value := .code code
  inlineAttr? := none

private def casesOn (discriminant : FVarId) (alts : List (Alt .impure)) :
    Code .impure :=
  .cases (.mk ``UInt8 ImpureType.uint8 discriminant alts.toArray)

/-- A `cases` on `Color` whose `red` arm is a `cases` on `Bool`. -/
private def mixedDecl : Decl .impure :=
  mkDecl <| casesOn colorId [
    .ctorAlt (constructor `Color.red 0) (casesOn flagId [
      .ctorAlt (constructor `Bool.false 0) (.return colorId),
      .ctorAlt (constructor `Bool.true 1) (.return flagId)]),
    .ctorAlt (constructor `Color.green 1) (.return colorId),
    .ctorAlt (constructor `Color.blue 2) (.return flagId)]

/-- A `cases` on `Color` without a default and without `blue`. -/
private def incompleteColorDecl : Decl .impure :=
  mkDecl <| casesOn colorId [
    .ctorAlt (constructor `Color.red 0) (.return colorId),
    .ctorAlt (constructor `Color.green 1) (.return flagId)]

/-- A `cases` on `Color` with `red` and a default. -/
private def defaultColorDecl : Decl .impure :=
  mkDecl <| casesOn colorId [
    .ctorAlt (constructor `Color.red 0) (.return colorId),
    .default (.return flagId)]

/-- A `cases` on `Bool` without a default and without `false`. -/
private def incompleteBoolDecl : Decl .impure :=
  mkDecl <| casesOn flagId [
    .ctorAlt (constructor `Bool.true 1) (.return flagId)]

/-- A `cases` whose alternatives name constructors of `Bool` and of `Color`. -/
private def twoTypesDecl : Decl .impure :=
  mkDecl <| casesOn flagId [
    .ctorAlt (constructor `Bool.false 0) (.return colorId),
    .ctorAlt (constructor `Color.green 1) (.return flagId)]

example : validateDecl globals RuntimeLimits.lean64 mixedDecl = true := by
  rfl

example :
    validateDecl globals RuntimeLimits.lean64 incompleteColorDecl = false := by
  rfl

example : validateDecl globals RuntimeLimits.lean64 defaultColorDecl = true := by
  rfl

example :
    validateDecl globals RuntimeLimits.lean64 incompleteBoolDecl = false := by
  rfl

example : validateDecl globals RuntimeLimits.lean64 twoTypesDecl = false := by
  rfl

end CertiLean.CheckerTests.MixedCases

end
