/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Ready.Basic
import LeanCodegen.EmitC.Resolve

/-!
# Return-representation readiness for generated C

An impure-LCNF return names one local. C emission casts that local
to the enclosing function's generated result type. This module checks that the
local and declaration result emit to the same surface-C representation.

The certificate follows every continuation, join body, and case alternative.
It therefore supplies the exact local fact selected by recursive execution,
including returns nested below join declarations.
-/

namespace LeanCodegen.EmitC.ReturnTypeReadiness

open Lean
open Lean.Compiler.LCNF

/--
One returned local is present in the emitter context and has the
same generated-C representation as the enclosing declaration result.
-/
def ReturnReady
    (context : Direct.Context)
    (resultType : Expr)
    (localId : FVarId) : Prop :=
  ∃ localType surfaceType,
    context.localType localId = some localType ∧
      Direct.ofImpureType localType = .ok surfaceType ∧
      Direct.ofImpureType resultType = .ok surfaceType

mutual

  /-- Every return in one code tree has the enclosing result representation. -/
  inductive CodeReady
      (context : Direct.Context)
      (resultType : Expr) : Code .impure → Prop where
    | letDecl
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType (.let declaration next)
    | joinPoint
        (hbody : CodeReady context resultType declaration.value)
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType (.jp declaration next)
    | jump :
        CodeReady context resultType (.jmp fvarId arguments)
    | cases
        (halternatives :
          ∀ alternative ∈ cases.alts.toList,
            AltReady context resultType alternative) :
        CodeReady context resultType (.cases cases)
    | return
        (hreturn : ReturnReady context resultType localId) :
        CodeReady context resultType (.return localId)
    | unreachable :
        CodeReady context resultType (.unreach type)
    | objectSet
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType (.oset objectId index value next)
    | usizeSet
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType (.uset objectId index valueId next)
    | scalarSet
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType (.setTag objectId tag next)
    | increment
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType
          (.inc fvarId count check persistent next)
    | decrement
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType
          (.dec fvarId count check persistent objects next)
    | delete
        (hnext : CodeReady context resultType next) :
        CodeReady context resultType (.del fvarId next)

  /-- Return readiness for one case-alternative body. -/
  inductive AltReady
      (context : Direct.Context)
      (resultType : Expr) : Alt .impure → Prop where
    | constructor
        (hcode : CodeReady context resultType code) :
        AltReady context resultType (.ctorAlt info code)
    | default
        (hcode : CodeReady context resultType code) :
        AltReady context resultType (.default code)

end

namespace CodeReady

/-- Select readiness after a leading let declaration. -/
theorem letDecl_next
    (ready :
      CodeReady context resultType (.let declaration next)) :
    CodeReady context resultType next := by
  cases ready
  assumption

/-- Select readiness of a leading join body. -/
theorem joinPoint_body
    (ready :
      CodeReady context resultType (.jp declaration next)) :
    CodeReady context resultType declaration.value := by
  cases ready
  assumption

/-- Select readiness after a leading join declaration. -/
theorem joinPoint_next
    (ready :
      CodeReady context resultType (.jp declaration next)) :
    CodeReady context resultType next := by
  cases ready
  assumption

/-- Select the representation contract of one exact return. -/
theorem returned
    (ready : CodeReady context resultType (.return localId)) :
    ReturnReady context resultType localId := by
  cases ready
  assumption

/-- Select readiness after a machine-word field update. -/
theorem usizeSet_next
    (ready :
      CodeReady context resultType
        (.uset objectId index valueId next)) :
    CodeReady context resultType next := by
  cases ready
  assumption

/-- Select readiness after a scalar field update. -/
theorem scalarSet_next
    (ready :
      CodeReady context resultType
        (.sset objectId wordIndex offset valueId type next)) :
    CodeReady context resultType next := by
  cases ready
  assumption

/-- Select readiness after an increment operation. -/
theorem increment_next
    (ready :
      CodeReady context resultType
        (.inc localId count check persistent next)) :
    CodeReady context resultType next := by
  cases ready
  assumption

/-- Select readiness after a decrement operation. -/
theorem decrement_next
    (ready :
      CodeReady context resultType
        (.dec localId count check persistent objects next)) :
    CodeReady context resultType next := by
  cases ready
  assumption

/-- Select readiness for the exact case body chosen by a constructor tag. -/
theorem cases_selected
    (ready :
      CodeReady context resultType (.cases caseInfo))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeReady context resultType body := by
  cases ready with
  | cases alternativesReady =>
      exact selectAlt?_of_forall (fun _ _ ready => by cases ready; assumption)
        (fun _ ready => by cases ready; assumption) alternativesReady selection

end CodeReady

/-- Return readiness for a declaration value. -/
def DeclValueReady
    (context : Direct.Context)
    (resultType : Expr) : DeclValue .impure → Prop
  | .code code =>
      CodeReady context resultType code
  | .extern _ =>
      True

/-- Return readiness under the exact declaration-local emitter context. -/
def DeclReady
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Prop :=
  DeclValueReady
    (FunctionContext.forDeclaration baseContext declaration)
    declaration.type
    declaration.value

/-- Finite checker rejection reasons. -/
inductive CheckError where
  | outOfFuel
  | missingReturnLocal (localId : FVarId)
  | unsupportedReturnLocal (localId : FVarId)
  | unsupportedFunctionResult
  | returnRepresentationMismatch (localId : FVarId)

/-- Check one exact returned local against the enclosing result type. -/
def checkReturn
    (context : Direct.Context)
    (resultType : Expr)
    (localId : FVarId) :
    Except CheckError
      (PLift (ReturnReady context resultType localId)) :=
  match localTypeLookup : context.localType localId with
  | none =>
      .error (.missingReturnLocal localId)
  | some localType =>
      match localEmission : Direct.ofImpureType localType with
      | .error _ =>
          .error (.unsupportedReturnLocal localId)
      | .ok localSurfaceType =>
          match resultEmission : Direct.ofImpureType resultType with
          | .error _ =>
              .error .unsupportedFunctionResult
          | .ok resultSurfaceType =>
              if sameType : localSurfaceType = resultSurfaceType then
                .ok ⟨by
                  subst resultSurfaceType
                  exact
                    ⟨localType, localSurfaceType, localTypeLookup,
                      localEmission, resultEmission⟩⟩
              else
                .error (.returnRepresentationMismatch localId)

private def checkAltWithFuel
    (context : Direct.Context)
    (resultType : Expr)
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (PLift (CodeReady context resultType code))) :
    Except CheckError
      (PLift (AltReady context resultType alternative)) := do
  match alternativeShape : alternative with
  | .ctorAlt _ code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨alternativeShape.symm ▸ .constructor ready⟩
  | .default code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨alternativeShape.symm ▸ .default ready⟩

private def checkAltsWithFuel
    (context : Direct.Context)
    (resultType : Expr)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (PLift (CodeReady context resultType code))) :
    (alternatives : List (Alt .impure)) →
      Except CheckError
        (PLift
          (∀ alternative ∈ alternatives,
            AltReady context resultType alternative))
  | [] =>
      .ok ⟨fun _ membership => nomatch membership⟩
  | alternative :: alternatives => do
      let ⟨headReady⟩ ←
        checkAltWithFuel context resultType alternative checkCode
      let ⟨tailReady⟩ ←
        checkAltsWithFuel context resultType checkCode alternatives
      return ⟨fun candidate membership =>
        match List.mem_cons.mp membership with
        | .inl equality =>
            equality ▸ headReady
        | .inr tailMembership =>
            tailReady candidate tailMembership⟩

/--
Total proof-producing checker for return representation over every
impure-LCNF code constructor.
-/
def checkCodeWithFuel :
    (fuel : Nat) →
    (context : Direct.Context) →
    (resultType : Expr) →
    (code : Code .impure) →
    Except CheckError
      (PLift (CodeReady context resultType code))
  | 0, _, _, _ =>
      .error .outOfFuel
  | fuel + 1, context, resultType, code => do
      match codeShape : code with
      | .let _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .letDecl nextReady⟩
      | .jp declaration next =>
          let ⟨bodyReady⟩ ←
            checkCodeWithFuel fuel context resultType declaration.value
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸
            .joinPoint bodyReady nextReady⟩
      | .jmp _ _ =>
          return ⟨codeShape.symm ▸ .jump⟩
      | .cases cases =>
          let recurse := fun nested =>
            checkCodeWithFuel fuel context resultType nested
          let ⟨alternativesReady⟩ ←
            checkAltsWithFuel
              context resultType recurse cases.alts.toList
          return ⟨codeShape.symm ▸
            .cases alternativesReady⟩
      | .return localId =>
          let ⟨returnReady⟩ ←
            checkReturn context resultType localId
          return ⟨codeShape.symm ▸ .return returnReady⟩
      | .unreach _ =>
          return ⟨codeShape.symm ▸ .unreachable⟩
      | .oset _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .objectSet nextReady⟩
      | .uset _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .usizeSet nextReady⟩
      | .sset _ _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .scalarSet nextReady⟩
      | .setTag _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .setTag nextReady⟩
      | .inc _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .increment nextReady⟩
      | .dec _ _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .decrement nextReady⟩
      | .del _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context resultType next
          return ⟨codeShape.symm ▸ .delete nextReady⟩

/-- Check one exact internalized declaration. -/
def checkDecl
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Except CheckError
      (PLift (DeclReady baseContext declaration)) := do
  match valueShape : declaration.value with
  | .extern _ =>
      return ⟨by
        simp [DeclReady, DeclValueReady, valueShape]⟩
  | .code code =>
      let ⟨ready⟩ ←
        checkCodeWithFuel (codeFuel code + 1)
          (FunctionContext.forDeclaration baseContext declaration)
          declaration.type
          code
      return ⟨by
        simpa [DeclReady, DeclValueReady, valueShape] using ready⟩

/-- Return readiness for a declaration list. -/
def DeclarationsReady
    (context : Direct.Context)
    (declarations : List (Decl .impure)) : Prop :=
  LeanCodegen.Every (DeclReady context) declarations

/-- Check all exact internalized declarations. -/
def checkDeclarations
    (context : Direct.Context) :
    (declarations : List (Decl .impure)) →
      Except CheckError
        (PLift (DeclarationsReady context declarations)) :=
  Readiness.checkEvery (checkDecl context)

/-- Readiness for the declarations passed to C emission. -/
def FunctionSectionReady
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Prop :=
  DeclarationsReady
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Produce the complete function-section return-representation certificate. -/
def checkFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except CheckError
      (PLift (FunctionSectionReady resolved runtime)) :=
  checkDeclarations
    (resolved.context runtime)
    resolved.internalized.declarations.toList

end LeanCodegen.EmitC.ReturnTypeReadiness
