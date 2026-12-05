/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Ready.Basic
import LeanCodegen.EmitC.Resolve

/-!
# Object-representation readiness

Closure helpers and reference constructors produce `lean_object *`, scalar
constructors their immediate scalar, and scalar boxing calls a helper returning
`lean_object *`. These checkers verify that each generated destination uses the
representation its producer returns.
-/

/-!
## Object-representation readiness for generated C

Closure application helpers consume and return Lean object pointers. Reference
constructors likewise return a Lean object pointer, while scalar constructors
return the immediate scalar representation selected by their layout. This
module checks those exact representation conditions over every internalized
impure-LCNF declaration before C emission.

The resulting proof is structural: it follows every continuation, join body,
and case alternative, so recursive execution can select the local fact for the
exact `let` currently being simulated.
-/

namespace LeanCodegen.EmitC.ObjectRepresentationReadiness

open Lean
open Lean.Compiler.LCNF

/--
One local consumed through a `lean_object *` runtime boundary has an exact
source-type lookup and that type is object represented.
-/
def ObjectLocalReady
    (context : Direct.Context)
    (localId : FVarId) : Prop :=
  ∃ type,
    context.localType localId = some type ∧
      Direct.isObjectType type = true

/-- One object-valued field argument accepted by `lean_object_set`. -/
inductive ObjectArgumentReady
    (context : Direct.Context) :
    Arg .impure → Prop where
  | erased :
      ObjectArgumentReady context .erased
  | fvar
      (ready : ObjectLocalReady context argumentId) :
      ObjectArgumentReady context (.fvar argumentId)

/-- Every argument emitted through an object-pointer boundary is ready. -/
inductive ObjectArgumentsReady
    (context : Direct.Context) :
    List (Arg .impure) → Type where
  | nil :
      ObjectArgumentsReady context []
  | erased
      (tail : ObjectArgumentsReady context arguments) :
      ObjectArgumentsReady context (.erased :: arguments)
  | fvar
      {argumentId : FVarId}
      {type : Expr}
      {arguments : List (Arg .impure)}
      (typeLookup : context.localType argumentId = some type)
      (objectType : Direct.isObjectType type = true)
      (tail : ObjectArgumentsReady context arguments) :
      ObjectArgumentsReady context (.fvar argumentId :: arguments)

/-- Readiness of the unconsumed suffix after one object argument. -/
def ObjectArgumentsReady.tail
    {context : Direct.Context}
    {argument : Arg .impure}
    {arguments : List (Arg .impure)} :
    ObjectArgumentsReady context (argument :: arguments) →
      ObjectArgumentsReady context arguments
  | .erased tail => tail
  | .fvar _ _ tail => tail

/-- Select the object representation of a captured head argument. -/
theorem ObjectArgumentsReady.fvarHead
    {context : Direct.Context}
    {argumentId : FVarId}
    {arguments : List (Arg .impure)}
    (ready :
      ObjectArgumentsReady context (.fvar argumentId :: arguments)) :
    ObjectLocalReady context argumentId := by
  cases ready with
  | fvar typeLookup objectType _ =>
      exact ⟨_, typeLookup, objectType⟩

/--
The result, closure operand, and captured arguments of one closure application
all use the Lean-object-pointer representation expected by the runtime helper.
-/
structure ClosureCallReady
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (functionId : FVarId)
    (arguments : Array (Arg .impure)) : Type where
  resultObjectType :
    Direct.isObjectType declaration.type = true
  functionType : Expr
  functionTypeLookup :
    context.localType functionId = some functionType
  functionObjectType :
    Direct.isObjectType functionType = true
  argumentObjectTypes :
    ObjectArgumentsReady context arguments.toList

/--
Object-representation conditions introduced by one impure `let`.

Other let-value forms either select their representation directly from their
type or carry a more specific readiness certificate elsewhere.
-/
def LetReady
    (context : Direct.Context)
    (declaration : LetDecl .impure) : Prop :=
  match declaration.value with
  | .fvar functionId arguments =>
      Nonempty
        (ClosureCallReady context declaration functionId arguments)
  | .ctor info arguments =>
      Nonempty (ObjectArgumentsReady context arguments.toList) ∧
        (¬(info.size = 0 && info.usize = 0 && info.ssize = 0) →
          Direct.isObjectType declaration.type = true)
  | .oproj _ objectId
  | .uproj _ objectId
  | .sproj _ _ objectId =>
      ObjectLocalReady context objectId
  | .pap _ arguments =>
      Nonempty (ObjectArgumentsReady context arguments.toList)
  | .reuse objectId _ _ arguments =>
      Direct.isObjectType declaration.type = true ∧
        ObjectLocalReady context objectId ∧
        Nonempty (ObjectArgumentsReady context arguments.toList)
  | .isShared objectId =>
      ObjectLocalReady context objectId
  | _ =>
      True

mutual

  /-- Every object-sensitive `let` in one code tree is representation ready. -/
  inductive CodeReady
      (context : Direct.Context) : Code .impure → Prop where
    | letDecl
        (hvalue : LetReady context declaration)
        (hnext : CodeReady context next) :
        CodeReady context (.let declaration next)
    | joinPoint
        (hbody : CodeReady context declaration.value)
        (hnext : CodeReady context next) :
        CodeReady context (.jp declaration next)
    | jump :
        CodeReady context (.jmp fvarId arguments)
    | cases
        (halternatives :
          ∀ alternative ∈ cases.alts.toList,
            AltReady context alternative) :
        CodeReady context (.cases cases)
    | return :
        CodeReady context (.return fvarId)
    | unreachable :
        CodeReady context (.unreach type)
    | objectSet
        (object : ObjectLocalReady context objectId)
        (argument : ObjectArgumentReady context value)
        (hnext : CodeReady context next) :
        CodeReady context (.oset objectId index value next)
    | usizeSet
        (object : ObjectLocalReady context objectId)
        (hnext : CodeReady context next) :
        CodeReady context (.uset objectId index valueId next)
    | scalarSet
        (object : ObjectLocalReady context objectId)
        (hnext : CodeReady context next) :
        CodeReady context
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (object : ObjectLocalReady context objectId)
        (hnext : CodeReady context next) :
        CodeReady context (.setTag objectId tag next)
    | increment
        (object : ObjectLocalReady context fvarId)
        (hnext : CodeReady context next) :
        CodeReady context
          (.inc fvarId count check persistent next)
    | decrement
        (object : ObjectLocalReady context fvarId)
        (hnext : CodeReady context next) :
        CodeReady context
          (.dec fvarId count check persistent objects next)
    | delete
        (object : ObjectLocalReady context fvarId)
        (hnext : CodeReady context next) :
        CodeReady context (.del fvarId next)

  /-- Object-representation readiness for one case alternative body. -/
  inductive AltReady
      (context : Direct.Context) : Alt .impure → Prop where
    | constructor
        (hcode : CodeReady context code) :
        AltReady context (.ctorAlt info code)
    | default
        (hcode : CodeReady context code) :
        AltReady context (.default code)

end

/-- Select the reference-constructor result representation from one let. -/
theorem LetReady.referenceConstructorResult
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (ready : LetReady context declaration)
    (valueShape : declaration.value = .ctor info arguments)
    (reference :
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) :
    Direct.isObjectType declaration.type = true := by
  unfold LetReady at ready
  rw [valueShape] at ready
  have implication :
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) →
        Direct.isObjectType declaration.type = true := by
    simpa [LetReady] using ready.2
  exact implication reference

/-- Select the field-argument representations of one constructor let. -/
theorem LetReady.constructorArguments
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (ready : LetReady context declaration)
    (valueShape : declaration.value = .ctor info arguments) :
    Nonempty (ObjectArgumentsReady context arguments.toList) := by
  unfold LetReady at ready
  rw [valueShape] at ready
  simpa [LetReady] using ready.1

/-- Select the receiver representation of an object-field projection. -/
theorem LetReady.objectProjectionObject
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {index : Nat}
    {objectId : FVarId}
    (ready : LetReady context declaration)
    (valueShape : declaration.value = .oproj index objectId) :
    ObjectLocalReady context objectId := by
  simpa [LetReady, valueShape] using ready

namespace CodeReady

/-- Select the object-representation contract of a leading let value. -/
theorem letDecl_value
    (ready : CodeReady context (.let declaration next)) :
    LetReady context declaration := by
  cases ready
  assumption

/-- Select readiness of the continuation following a leading let. -/
theorem letDecl_next
    (ready : CodeReady context (.let declaration next)) :
    CodeReady context next := by
  cases ready
  assumption

/-- Select readiness of a leading join body. -/
theorem joinPoint_body
    (ready : CodeReady context (.jp declaration next)) :
    CodeReady context declaration.value := by
  cases ready
  assumption

/-- Select readiness after a leading join declaration. -/
theorem joinPoint_next
    (ready : CodeReady context (.jp declaration next)) :
    CodeReady context next := by
  cases ready
  assumption

/-- Select readiness after a `usize` field update. -/
theorem usizeSet_next
    (ready :
      CodeReady context (.uset objectId index valueId next)) :
    CodeReady context next := by
  cases ready
  assumption

/-- Select the receiver representation of a leading `usize` field update. -/
theorem usizeSet_object
    (ready :
      CodeReady context (.uset objectId index valueId next)) :
    ObjectLocalReady context objectId := by
  cases ready
  assumption

/-- Select readiness after a scalar field update. -/
theorem scalarSet_next
    (ready :
      CodeReady context
        (.sset objectId index offset valueId type next)) :
    CodeReady context next := by
  cases ready
  assumption

/-- Select the receiver representation of a leading scalar field update. -/
theorem scalarSet_object
    (ready :
      CodeReady context
        (.sset objectId index offset valueId type next)) :
    ObjectLocalReady context objectId := by
  cases ready
  assumption

/-- Select readiness after an increment operation. -/
theorem increment_next
    (ready :
      CodeReady context
        (.inc objectId count check persistent next)) :
    CodeReady context next := by
  cases ready
  assumption

/-- Select readiness after a decrement operation. -/
theorem decrement_next
    (ready :
      CodeReady context
        (.dec objectId count check persistent knownObjects next)) :
    CodeReady context next := by
  cases ready
  assumption

/-- Select readiness for the exact case body chosen by a constructor tag. -/
theorem cases_selected
    (ready : CodeReady context (.cases caseInfo))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeReady context body := by
  cases ready with
  | cases alternativesReady =>
      exact selectAlt?_of_forall (fun _ _ ready => by cases ready; assumption)
        (fun _ ready => by cases ready; assumption) alternativesReady selection

end CodeReady

/-- Object-representation readiness for a declaration value. -/
def DeclValueReady
    (context : Direct.Context) : DeclValue .impure → Prop
  | .code code =>
      CodeReady context code
  | .extern _ =>
      True

/-- Object-representation readiness under the declaration-local context. -/
def DeclReady
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Prop :=
  DeclValueReady
    (FunctionContext.forDeclaration baseContext declaration)
    declaration.value

/-- Finite checker rejection reasons. -/
inductive CheckError where
  | outOfFuel
  | closureResultNotObject
  | missingClosureLocal (functionId : FVarId)
  | closureLocalNotObject (functionId : FVarId)
  | missingClosureArgument (argumentId : FVarId)
  | closureArgumentNotObject (argumentId : FVarId)
  | constructorResultNotObject
  | reuseResultNotObject
  | missingObjectLocal (localId : FVarId)
  | objectLocalNotObject (localId : FVarId)

/-- Check one exact local consumed through an object-pointer boundary. -/
def checkObjectLocal
    (context : Direct.Context)
    (localId : FVarId) :
    Except CheckError (PLift (ObjectLocalReady context localId)) :=
  match typeLookup : context.localType localId with
  | none =>
      .error (.missingObjectLocal localId)
  | some type =>
      match objectType : Direct.isObjectType type with
      | false =>
          .error (.objectLocalNotObject localId)
      | true =>
          .ok ⟨⟨type, typeLookup, objectType⟩⟩

/-- Check one exact object-valued field argument. -/
def checkObjectArgument
    (context : Direct.Context) :
    (argument : Arg .impure) →
      Except CheckError (PLift (ObjectArgumentReady context argument))
  | .erased =>
      .ok ⟨.erased⟩
  | .fvar argumentId => do
      let ⟨ready⟩ ← checkObjectLocal context argumentId
      return ⟨.fvar ready⟩

/-- Check all captured closure arguments and retain their lookup equations. -/
def checkClosureArguments
    (context : Direct.Context) :
    (arguments : List (Arg .impure)) →
      Except CheckError (ObjectArgumentsReady context arguments)
  | [] =>
      .ok .nil
  | .erased :: arguments => do
      let tail ← checkClosureArguments context arguments
      return .erased tail
  | .fvar argumentId :: arguments =>
      match typeLookup : context.localType argumentId with
      | none =>
          .error (.missingClosureArgument argumentId)
      | some type =>
          match objectType : Direct.isObjectType type with
          | false =>
              .error (.closureArgumentNotObject argumentId)
          | true => do
              let tail ← checkClosureArguments context arguments
              return .fvar typeLookup objectType tail

/-- Check the complete object contract of one closure application. -/
def checkClosureCall
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (functionId : FVarId)
    (arguments : Array (Arg .impure)) :
    Except CheckError
      (ClosureCallReady context declaration functionId arguments) :=
  match resultObjectType : Direct.isObjectType declaration.type with
  | false =>
      .error .closureResultNotObject
  | true =>
      match functionTypeLookup : context.localType functionId with
      | none =>
          .error (.missingClosureLocal functionId)
      | some functionType =>
          match functionObjectType : Direct.isObjectType functionType with
          | false =>
              .error (.closureLocalNotObject functionId)
          | true => do
              let argumentObjectTypes ←
                checkClosureArguments context arguments.toList
              return {
                resultObjectType
                functionType
                functionTypeLookup
                functionObjectType
                argumentObjectTypes
              }

/-- Check the object-sensitive representation conditions of one `let`. -/
def checkLet
    (context : Direct.Context)
    (declaration : LetDecl .impure) :
    Except CheckError (PLift (LetReady context declaration)) := do
  match valueShape : declaration.value with
  | .fvar functionId arguments =>
      let ready ←
        checkClosureCall context declaration functionId arguments
      return ⟨by
        simpa [LetReady, valueShape] using (Nonempty.intro ready)⟩
  | .ctor info arguments =>
      let argumentObjectTypes ←
        checkClosureArguments context arguments.toList
      if reference :
          ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) then
        match objectResult : Direct.isObjectType declaration.type with
        | false =>
            throw .constructorResultNotObject
        | true =>
            return ⟨by
              simpa [LetReady, valueShape] using
                (And.intro (Nonempty.intro argumentObjectTypes)
                  (fun _ => objectResult))⟩
      else
        return ⟨by
          simp only [LetReady, valueShape]
          refine ⟨Nonempty.intro argumentObjectTypes, ?_⟩
          intro allegedReference
          exact False.elim (reference allegedReference)⟩
  | .reset _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .reuse objectId _ _ arguments =>
      match resultObject : Direct.isObjectType declaration.type with
      | false =>
          throw .reuseResultNotObject
      | true => do
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let argumentsReady ←
            checkClosureArguments context arguments.toList
          return ⟨by
            simpa [LetReady, valueShape] using
              (And.intro resultObject
                (And.intro objectReady (Nonempty.intro argumentsReady)))⟩
  | .oproj _ objectId => do
      let ⟨ready⟩ ← checkObjectLocal context objectId
      return ⟨by simpa [LetReady, valueShape] using ready⟩
  | .uproj _ objectId => do
      let ⟨ready⟩ ← checkObjectLocal context objectId
      return ⟨by simpa [LetReady, valueShape] using ready⟩
  | .sproj _ _ objectId => do
      let ⟨ready⟩ ← checkObjectLocal context objectId
      return ⟨by simpa [LetReady, valueShape] using ready⟩
  | .fap _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .pap _ arguments => do
      let ready ← checkClosureArguments context arguments.toList
      return ⟨by
        simpa [LetReady, valueShape] using (Nonempty.intro ready)⟩
  | .box _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .unbox _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .isShared objectId => do
      let ⟨ready⟩ ← checkObjectLocal context objectId
      return ⟨by simpa [LetReady, valueShape] using ready⟩
  | .lit _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .erased =>
      return ⟨by simp [LetReady, valueShape]⟩

private def checkAltWithFuel
    (context : Direct.Context)
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (PLift (CodeReady context code))) :
    Except CheckError (PLift (AltReady context alternative)) := do
  match alternativeShape : alternative with
  | .ctorAlt _ code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨alternativeShape.symm ▸ .constructor ready⟩
  | .default code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨alternativeShape.symm ▸ .default ready⟩

private def checkAltsWithFuel
    (context : Direct.Context)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (PLift (CodeReady context code))) :
    (alternatives : List (Alt .impure)) →
      Except CheckError
        (PLift
          (∀ alternative ∈ alternatives,
            AltReady context alternative))
  | [] =>
      .ok ⟨fun _ membership => nomatch membership⟩
  | alternative :: alternatives => do
      let ⟨headReady⟩ ←
        checkAltWithFuel context alternative checkCode
      let ⟨tailReady⟩ ←
        checkAltsWithFuel context checkCode alternatives
      return ⟨fun candidate membership =>
        match List.mem_cons.mp membership with
        | .inl equality =>
            equality ▸ headReady
        | .inr tailMembership =>
            tailReady candidate tailMembership⟩

/--
Total proof-producing checker for object representation over every impure-LCNF
code constructor.
-/
def checkCodeWithFuel :
    (fuel : Nat) →
    (context : Direct.Context) →
    (code : Code .impure) →
    Except CheckError (PLift (CodeReady context code))
  | 0, _, _ =>
      .error .outOfFuel
  | fuel + 1, context, code => do
      match codeShape : code with
      | .let declaration next =>
          let ⟨valueReady⟩ ← checkLet context declaration
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .letDecl valueReady nextReady⟩
      | .jp declaration next =>
          let ⟨bodyReady⟩ ←
            checkCodeWithFuel fuel context declaration.value
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .joinPoint bodyReady nextReady⟩
      | .jmp _ _ =>
          return ⟨codeShape.symm ▸ .jump⟩
      | .cases cases =>
          let recurse := fun nested =>
            checkCodeWithFuel fuel context nested
          let ⟨alternativesReady⟩ ←
            checkAltsWithFuel context recurse cases.alts.toList
          return ⟨codeShape.symm ▸ .cases alternativesReady⟩
      | .return _ =>
          return ⟨codeShape.symm ▸ .return⟩
      | .unreach _ =>
          return ⟨codeShape.symm ▸ .unreachable⟩
      | .oset objectId _ argument next =>
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let ⟨argumentReady⟩ ← checkObjectArgument context argument
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸
            .objectSet objectReady argumentReady nextReady⟩
      | .uset objectId _ _ next =>
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .usizeSet objectReady nextReady⟩
      | .sset objectId _ _ _ _ next =>
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .scalarSet objectReady nextReady⟩
      | .setTag objectId _ next =>
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .setTag objectReady nextReady⟩
      | .inc objectId _ _ _ next =>
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .increment objectReady nextReady⟩
      | .dec objectId _ _ _ _ next =>
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .decrement objectReady nextReady⟩
      | .del objectId next =>
          let ⟨objectReady⟩ ← checkObjectLocal context objectId
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel context next
          return ⟨codeShape.symm ▸ .delete objectReady nextReady⟩

/-- Check one exact internalized declaration. -/
def checkDecl
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Except CheckError (PLift (DeclReady baseContext declaration)) := do
  match valueShape : declaration.value with
  | .extern _ =>
      return ⟨by
        simp [DeclReady, DeclValueReady, valueShape]⟩
  | .code code =>
      let ⟨ready⟩ ←
        checkCodeWithFuel (codeFuel code + 1)
          (FunctionContext.forDeclaration baseContext declaration) code
      return ⟨by
        simpa [DeclReady, DeclValueReady, valueShape] using ready⟩

/-- Object-representation readiness for a declaration list. -/
def DeclarationsReady
    (context : Direct.Context)
    (declarations : List (Decl .impure)) : Prop :=
  Every (DeclReady context) declarations

/-- Check all exact internalized declarations. -/
def checkDeclarations
    (context : Direct.Context) :
    (declarations : List (Decl .impure)) →
      Except CheckError
        (PLift (DeclarationsReady context declarations)) :=
  Readiness.checkEvery (checkDecl context)

/-- Readiness for the exact declarations passed to C emission. -/
def FunctionSectionReady
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Prop :=
  DeclarationsReady
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Produce the complete function-section object-representation certificate. -/
def checkFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except CheckError (PLift (FunctionSectionReady resolved runtime)) :=
  checkDeclarations
    (resolved.context runtime)
    resolved.internalized.declarations.toList

end LeanCodegen.EmitC.ObjectRepresentationReadiness

/-!
## Scalar-boxing readiness for generated C

Scalar boxing calls a runtime helper returning `lean_object *`.
The generated let destination must therefore use an object representation.
This module checks that exact condition over every retained impure-LCNF
declaration and preserves it structurally through recursive execution.

The certificate is intentionally separate from broader object-operation
readiness: it records only the result representation required by `.box`.
-/

namespace LeanCodegen.EmitC.ScalarBoxingReadiness

open Lean.Compiler.LCNF

/-- Static generated-C condition introduced by one impure let. -/
def LetReady (declaration : LetDecl .impure) : Prop :=
  match declaration.value with
  | .box _ _ =>
      Direct.isObjectType declaration.type = true
  | _ =>
      True

mutual

  /-- Every scalar-boxing destination in one code tree is object represented. -/
  inductive CodeReady : Code .impure → Prop where
    | letDecl
        (hvalue : LetReady declaration)
        (hnext : CodeReady next) :
        CodeReady (.let declaration next)
    | joinPoint
        (hbody : CodeReady declaration.value)
        (hnext : CodeReady next) :
        CodeReady (.jp declaration next)
    | jump :
        CodeReady (.jmp fvarId arguments)
    | cases
        (halternatives :
          ∀ alternative ∈ cases.alts.toList,
            AltReady alternative) :
        CodeReady (.cases cases)
    | return :
        CodeReady (.return fvarId)
    | unreachable :
        CodeReady (.unreach type)
    | objectSet
        (hnext : CodeReady next) :
        CodeReady (.oset objectId index value next)
    | usizeSet
        (hnext : CodeReady next) :
        CodeReady (.uset objectId index valueId next)
    | scalarSet
        (hnext : CodeReady next) :
        CodeReady
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (hnext : CodeReady next) :
        CodeReady (.setTag objectId tag next)
    | increment
        (hnext : CodeReady next) :
        CodeReady
          (.inc fvarId count check persistent next)
    | decrement
        (hnext : CodeReady next) :
        CodeReady
          (.dec fvarId count check persistent objects next)
    | delete
        (hnext : CodeReady next) :
        CodeReady (.del fvarId next)

  /-- Scalar-boxing readiness for one case alternative body. -/
  inductive AltReady : Alt .impure → Prop where
    | constructor
        (hcode : CodeReady code) :
        AltReady (.ctorAlt info code)
    | default
        (hcode : CodeReady code) :
        AltReady (.default code)

end

/-- Select the object representation of one exact scalar-boxing result. -/
theorem LetReady.boxResult
    {declaration : LetDecl .impure}
    {sourceType : Lean.Expr}
    {valueId : Lean.FVarId}
    (ready : LetReady declaration)
    (valueShape : declaration.value = .box sourceType valueId) :
    Direct.isObjectType declaration.type = true := by
  simpa [LetReady, valueShape] using ready

namespace CodeReady

/-- Select readiness of the leading let value. -/
theorem letDecl_value
    (ready : CodeReady (.let declaration next)) :
    LetReady declaration := by
  cases ready
  assumption

/-- Select readiness of the continuation following a leading let. -/
theorem letDecl_next
    (ready : CodeReady (.let declaration next)) :
    CodeReady next := by
  cases ready
  assumption

/-- Select readiness of a leading join body. -/
theorem joinPoint_body
    (ready : CodeReady (.jp declaration next)) :
    CodeReady declaration.value := by
  cases ready
  assumption

/-- Select readiness after a leading join declaration. -/
theorem joinPoint_next
    (ready : CodeReady (.jp declaration next)) :
    CodeReady next := by
  cases ready
  assumption

/-- Select readiness after a machine-word field update. -/
theorem usizeSet_next
    (ready : CodeReady (.uset objectId index valueId next)) :
    CodeReady next := by
  cases ready
  assumption

/-- Select readiness after a scalar field update. -/
theorem scalarSet_next
    (ready :
      CodeReady
        (.sset objectId wordIndex offset valueId type next)) :
    CodeReady next := by
  cases ready
  assumption

/-- Select readiness after an increment operation. -/
theorem increment_next
    (ready :
      CodeReady (.inc fvarId count check persistent next)) :
    CodeReady next := by
  cases ready
  assumption

/-- Select readiness after a decrement operation. -/
theorem decrement_next
    (ready :
      CodeReady
        (.dec fvarId count check persistent objects next)) :
    CodeReady next := by
  cases ready
  assumption

/-- Select readiness for the exact case body chosen by a constructor tag. -/
theorem cases_selected
    (ready : CodeReady (.cases caseInfo))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeReady body := by
  cases ready with
  | cases alternativesReady =>
      exact selectAlt?_of_forall (fun _ _ ready => by cases ready; assumption)
        (fun _ ready => by cases ready; assumption) alternativesReady selection

end CodeReady

/-- Scalar-boxing readiness for a declaration value. -/
def DeclValueReady : DeclValue .impure → Prop
  | .code code =>
      CodeReady code
  | .extern _ =>
      True

/-- Scalar-boxing readiness for one impure declaration. -/
def DeclReady (declaration : Decl .impure) : Prop :=
  DeclValueReady declaration.value

/-- Finite checker rejection reasons. -/
inductive CheckError where
  | outOfFuel
  | boxResultNotObject

/-- Check the result representation of one exact let declaration. -/
def checkLet
    (declaration : LetDecl .impure) :
    Except CheckError (PLift (LetReady declaration)) := do
  match valueShape : declaration.value with
  | .box _ _ =>
      match objectType : Direct.isObjectType declaration.type with
      | false =>
          throw .boxResultNotObject
      | true =>
          return ⟨by
            simpa [LetReady, valueShape] using objectType⟩
  | .lit _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .erased =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .fvar _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .ctor _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .oproj _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .uproj _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .sproj _ _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .fap _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .pap _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .reset _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .reuse _ _ _ _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .unbox _ =>
      return ⟨by simp [LetReady, valueShape]⟩
  | .isShared _ =>
      return ⟨by simp [LetReady, valueShape]⟩

private def checkAltWithFuel
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (PLift (CodeReady code))) :
    Except CheckError (PLift (AltReady alternative)) := do
  match alternativeShape : alternative with
  | .ctorAlt _ code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨alternativeShape.symm ▸ .constructor ready⟩
  | .default code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨alternativeShape.symm ▸ .default ready⟩

private def checkAltsWithFuel
    (checkCode :
      (code : Code .impure) →
        Except CheckError (PLift (CodeReady code))) :
    (alternatives : List (Alt .impure)) →
      Except CheckError
        (PLift
          (∀ alternative ∈ alternatives,
            AltReady alternative))
  | [] =>
      .ok ⟨fun _ membership => nomatch membership⟩
  | alternative :: alternatives => do
      let ⟨headReady⟩ ←
        checkAltWithFuel alternative checkCode
      let ⟨tailReady⟩ ←
        checkAltsWithFuel checkCode alternatives
      return ⟨fun candidate membership =>
        match List.mem_cons.mp membership with
        | .inl equality =>
            equality ▸ headReady
        | .inr tailMembership =>
            tailReady candidate tailMembership⟩

/--
Total proof-producing checker for scalar-boxing result representation over
every impure-LCNF code constructor.
-/
def checkCodeWithFuel :
    (fuel : Nat) →
    (code : Code .impure) →
    Except CheckError (PLift (CodeReady code))
  | 0, _ =>
      .error .outOfFuel
  | fuel + 1, code => do
      match codeShape : code with
      | .let declaration next =>
          let ⟨valueReady⟩ ← checkLet declaration
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸
            .letDecl valueReady nextReady⟩
      | .jp declaration next =>
          let ⟨bodyReady⟩ ←
            checkCodeWithFuel fuel declaration.value
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸
            .joinPoint bodyReady nextReady⟩
      | .jmp _ _ =>
          return ⟨codeShape.symm ▸ .jump⟩
      | .cases cases =>
          let recurse := fun nested =>
            checkCodeWithFuel fuel nested
          let ⟨alternativesReady⟩ ←
            checkAltsWithFuel recurse cases.alts.toList
          return ⟨codeShape.symm ▸
            .cases alternativesReady⟩
      | .return _ =>
          return ⟨codeShape.symm ▸ .return⟩
      | .unreach _ =>
          return ⟨codeShape.symm ▸ .unreachable⟩
      | .oset _ _ _ next =>
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸ .objectSet nextReady⟩
      | .uset _ _ _ next =>
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸ .usizeSet nextReady⟩
      | .sset _ _ _ _ _ next =>
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸ .scalarSet nextReady⟩
      | .setTag _ _ next =>
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸ .setTag nextReady⟩
      | .inc _ _ _ _ next =>
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸ .increment nextReady⟩
      | .dec _ _ _ _ _ next =>
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸ .decrement nextReady⟩
      | .del _ next =>
          let ⟨nextReady⟩ ← checkCodeWithFuel fuel next
          return ⟨codeShape.symm ▸ .delete nextReady⟩

/-- Check one exact internalized declaration. -/
def checkDecl
    (declaration : Decl .impure) :
    Except CheckError (PLift (DeclReady declaration)) := do
  match valueShape : declaration.value with
  | .extern _ =>
      return ⟨by
        simp [DeclReady, DeclValueReady, valueShape]⟩
  | .code code =>
      let ⟨ready⟩ ←
        checkCodeWithFuel (codeFuel code + 1) code
      return ⟨by
        simpa [DeclReady, DeclValueReady, valueShape] using ready⟩

/-- Scalar-boxing readiness for a declaration list. -/
def DeclarationsReady
    (declarations : List (Decl .impure)) : Prop :=
  LeanCodegen.Every DeclReady declarations

/-- Check every declaration in one exact internalized section. -/
def checkDeclarations :
    (declarations : List (Decl .impure)) →
      Except CheckError (PLift (DeclarationsReady declarations)) :=
  Readiness.checkEvery checkDecl

/-- Readiness for the declarations passed to C emission. -/
def FunctionSectionReady
    (resolved : Resolve.FunctionSection) : Prop :=
  DeclarationsReady resolved.internalized.declarations.toList

/-- Produce the complete scalar-boxing readiness certificate. -/
def checkFunctionSection
    (resolved : Resolve.FunctionSection) :
    Except CheckError (PLift (FunctionSectionReady resolved)) :=
  checkDeclarations resolved.internalized.declarations.toList

end LeanCodegen.EmitC.ScalarBoxingReadiness
