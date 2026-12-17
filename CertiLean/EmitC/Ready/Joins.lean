/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Ready.Jumps
import CertiLean.EmitC.Ready.Names

/-!
# Join-resolution readiness

Jumps are emitted through `Direct.Context.joinInfo`, while join labels and bodies are
emitted from the lexically declared `FunDecl`. The proof needs only their observable C
interface to agree: `ParametersAgree` says two parameter lists emit the same destination
locals and C types in order, and `JoinAgreement` adds the lookup and an equal rendered
label, with consequences for arity and jump assignment emission.

`CodeReady` requires such an agreement at every join of an impure code tree. A fuelled
checker builds it as data, and `checkDecl`, `checkDeclarations` and
`checkFunctionSection` lift it to declarations, declaration lists and the function
section retained after internalization, with accessors for each declaration and its
code. The module then transports emitted-name stability and jump argument type readiness
across `ParametersAgree`, and closes with inversions that carry `CodeReady` to the
continuations of in-place updates and reference-count operations and to selected case
alternatives.
-/

/-!
### Join-resolution readiness for C emission

The basic-block emitter resolves a jump through
`Direct.Context.joinInfo`, while join labels and bodies are emitted from the
lexically declared `FunDecl`. Whole-declaration equality is not needed by the
semantic proof. It needs the observable C interface to agree:

* the resolved and declared labels have the same rendered identifier;
* corresponding parameters emit the same destination local and C type.

This module checks that exact interface at every declared join in an
internalized function section and retains kernel proofs of the result.
-/

namespace CertiLean.EmitC.JoinResolutionReadiness

open Lean.Compiler.LCNF

/--
Two parameter lists emit the same destination locals in the same order.

The shared `name` and `type` indices in the cons constructor retain exact
equality without requiring decidable equality for `Expr`, `Code`, or
`FunDecl`.
-/
inductive ParametersAgree :
    List (Param .impure) → List (Param .impure) → Prop where
  | nil :
      ParametersAgree [] []
  | cons
      (leftEmission :
        Direct.parameterExpression left =
          .ok (.local name type))
      (rightEmission :
        Direct.parameterExpression right =
          .ok (.local name type))
      (tail : ParametersAgree leftTail rightTail) :
      ParametersAgree
        (left :: leftTail) (right :: rightTail)

namespace ParametersAgree

/-- Agreement preserves parameter-list length. -/
theorem length_eq
    {left right : List (Param .impure)}
    (agreement : ParametersAgree left right) :
    left.length = right.length := by
  induction agreement with
  | nil =>
      rfl
  | cons _ _ _ induction =>
      simp only [List.length_cons, induction]

/--
Zipping either agreeing parameter list with the same emitted arguments
produces the same assignment computation.
-/
theorem assignmentEmission_eq
    {left right : List (Param .impure)}
    (agreement : ParametersAgree left right)
    (arguments : List Surface.Expr) :
    (left.zip arguments).mapM
        (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) =
      (right.zip arguments).mapM
        (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) := by
  induction agreement generalizing arguments with
  | nil =>
      rfl
  | @cons left right leftTail rightTail name type
      leftEmission rightEmission tail induction =>
      cases arguments with
      | nil =>
          rfl
      | cons argument arguments =>
          simp only [List.zip_cons_cons, List.mapM_cons]
          rw [leftEmission, rightEmission]
          congr 1
          funext emittedHead
          rw [induction arguments]

end ParametersAgree

/--
The declaration selected by jump resolution has exactly the
Surface-C label and parameter destinations emitted for the lexical target.
-/
structure JoinAgreement
    (context : Direct.Context)
    (target : FunDecl .impure) : Type where
  resolved : FunDecl .impure
  lookup :
    context.joinInfo target.fvarId = some resolved
  label :
    Direct.binderName resolved.binderName =
      Direct.binderName target.binderName
  parameters :
    ParametersAgree resolved.params.toList target.params.toList

namespace JoinAgreement

/-- Resolved and lexical joins have the same arity. -/
theorem paramsSize_eq
    {context : Direct.Context}
    {target : FunDecl .impure}
    (agreement : JoinAgreement context target) :
    agreement.resolved.params.size = target.params.size := by
  simpa only [Array.length_toList] using agreement.parameters.length_eq

/--
The assignments emitted through the resolved join are exactly the assignments
for the lexical target's parameter destinations.
-/
theorem assignmentEmission_eq
    {context : Direct.Context}
    {target : FunDecl .impure}
    (agreement : JoinAgreement context target)
    (arguments : List Surface.Expr) :
    (agreement.resolved.params.toList.zip arguments).mapM
        (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) =
      (target.params.toList.zip arguments).mapM
        (fun assignment => do
          return Surface.Statement.assign
            (← Direct.parameterExpression assignment.1)
            assignment.2) :=
  agreement.parameters.assignmentEmission_eq arguments

end JoinAgreement

mutual

  /-- Join-resolution agreement throughout one impure LCNF code tree. -/
  inductive CodeReady
      (context : Direct.Context) :
      Code .impure → Type where
    | letDecl
        (nextReady : CodeReady context next) :
        CodeReady context (.let declaration next)
    | joinPoint
        (agreement : JoinAgreement context declaration)
        (bodyReady : CodeReady context declaration.value)
        (nextReady : CodeReady context next) :
        CodeReady context (.jp declaration next)
    | jump :
        CodeReady context (.jmp fvarId arguments)
    | cases
        (alternatives : AltsReady context cases.alts.toList) :
        CodeReady context (.cases cases)
    | return :
        CodeReady context (.return fvarId)
    | unreachable :
        CodeReady context (.unreach type)
    | objectSet
        (nextReady : CodeReady context next) :
        CodeReady context (.oset objectId index value next)
    | usizeSet
        (nextReady : CodeReady context next) :
        CodeReady context (.uset objectId index valueId next)
    | scalarSet
        (nextReady : CodeReady context next) :
        CodeReady context
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (nextReady : CodeReady context next) :
        CodeReady context (.setTag objectId tag next)
    | increment
        (nextReady : CodeReady context next) :
        CodeReady context
          (.inc objectId count check persistent next)
    | decrement
        (nextReady : CodeReady context next) :
        CodeReady context
          (.dec objectId count check persistent objects next)
    | delete
        (nextReady : CodeReady context next) :
        CodeReady context (.del objectId next)

  /-- Join-resolution agreement throughout one impure case alternative. -/
  inductive AltReady
      (context : Direct.Context) :
      Alt .impure → Type where
    | constructor
        (codeReady : CodeReady context code) :
        AltReady context (.ctorAlt info code)
    | default
        (codeReady : CodeReady context code) :
        AltReady context (.default code)

  /-- Join-resolution agreement for a complete alternative list. -/
  inductive AltsReady
      (context : Direct.Context) :
      List (Alt .impure) → Type where
    | nil :
        AltsReady context []
    | cons
        (headReady : AltReady context head)
        (tailReady : AltsReady context tail) :
        AltsReady context (head :: tail)

end

/-- Finite join-resolution checker failures. -/
inductive CheckError where
  | outOfFuel
  | missingJoin (fvarId : Lean.FVarId)
  | labelMismatch (fvarId : Lean.FVarId)
  | parameterCountMismatch
  | parameterEmissionMismatch
      (resolved target : Lean.FVarId)

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The string comparisons of this check decide the C names by their UTF-8 bytes (`Utf8.decEq`, which is
`instDecidableEqString` by `Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide
`String.decEq`. -/
private def checkParameters :
    (left right : List (Param .impure)) →
      Except CheckError
        (PLift (ParametersAgree left right))
  | [], [] =>
      .ok ⟨.nil⟩
  | left :: leftTail, right :: rightTail =>
      match leftEmission :
          Direct.parameterExpression left,
        rightEmission :
          Direct.parameterExpression right with
      | .ok (.local leftName leftType),
          .ok (.local rightName rightType) =>
          if name_eq : leftName = rightName then
            if type_eq : leftType = rightType then
              match checkParameters leftTail rightTail with
              | .error error =>
                  .error error
              | .ok tail =>
                  .ok ⟨by
                    subst rightName
                    subst rightType
                    exact .cons leftEmission rightEmission tail.down⟩
            else
              .error
                (.parameterEmissionMismatch
                  left.fvarId right.fvarId)
          else
            .error
              (.parameterEmissionMismatch
                left.fvarId right.fvarId)
      | _, _ =>
          .error
            (.parameterEmissionMismatch
              left.fvarId right.fvarId)
  | left, right =>
      .error .parameterCountMismatch

private def checkJoin
    (context : Direct.Context)
    (target : FunDecl .impure) :
    Except CheckError (JoinAgreement context target) :=
  match lookup :
      context.joinInfo target.fvarId with
  | none =>
      .error (.missingJoin target.fvarId)
  | some resolved =>
      if label_eq :
          Direct.binderName resolved.binderName =
            Direct.binderName target.binderName then
        match checkParameters
            resolved.params.toList target.params.toList with
        | .error error =>
            .error error
        | .ok parameters =>
            .ok {
              resolved
              lookup
              label := label_eq
              parameters := parameters.down
            }
      else
        .error (.labelMismatch target.fvarId)

end ByteComparisons

private def checkAltWithFuel
    (_fuel : Nat)
    (context : Direct.Context)
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (CodeReady context code)) :
    Except CheckError (AltReady context alternative) := do
  match halternative : alternative with
  | .ctorAlt _ code =>
      let ready ← checkCode code
      return halternative.symm ▸ .constructor ready
  | .default code =>
      let ready ← checkCode code
      return halternative.symm ▸ .default ready

private def checkAltsWithFuel
    (fuel : Nat)
    (context : Direct.Context)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (CodeReady context code)) :
    (alternatives : List (Alt .impure)) →
      Except CheckError (AltsReady context alternatives)
  | [] =>
      .ok .nil
  | alternative :: alternatives => do
      let headReady ←
        checkAltWithFuel fuel context alternative checkCode
      let tailReady ←
        checkAltsWithFuel fuel context checkCode alternatives
      return .cons headReady tailReady

/--
Total proof-producing traversal of all impure LCNF code constructors. Fuel
exhaustion rejects and cannot manufacture a readiness certificate.
-/
def checkCodeWithFuel :
    (fuel : Nat) →
    (context : Direct.Context) →
    (code : Code .impure) →
    Except CheckError (CodeReady context code)
  | 0, _, _ =>
      .error .outOfFuel
  | fuel + 1, context, code => do
      match hcode : code with
      | .let _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .letDecl nextReady
      | .jp declaration next =>
          let agreement ←
            checkJoin context declaration
          let bodyReady ←
            checkCodeWithFuel fuel context declaration.value
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸
            .joinPoint agreement bodyReady nextReady
      | .jmp _ _ =>
          return hcode.symm ▸ .jump
      | .cases cases =>
          let recurse := fun nested =>
            checkCodeWithFuel fuel context nested
          let alternatives ←
            checkAltsWithFuel fuel context recurse
              cases.alts.toList
          return hcode.symm ▸ .cases alternatives
      | .return _ =>
          return hcode.symm ▸ .return
      | .unreach _ =>
          return hcode.symm ▸ .unreachable
      | .oset _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .objectSet nextReady
      | .uset _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .usizeSet nextReady
      | .sset _ _ _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .scalarSet nextReady
      | .setTag _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .setTag nextReady
      | .inc _ _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .increment nextReady
      | .dec _ _ _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .decrement nextReady
      | .del _ next =>
          let nextReady ←
            checkCodeWithFuel fuel context next
          return hcode.symm ▸ .delete nextReady

/-- Check one complete impure LCNF code tree. -/
def checkCode
    (context : Direct.Context)
    (code : Code .impure) :
    Except CheckError (CodeReady context code) :=
  checkCodeWithFuel (codeFuel code + 1) context code

/-- Join-resolution readiness of a declaration value: `CodeReady` for a code body, and trivial (`PUnit`) for an
extern. -/
def DeclValueReady
    (context : Direct.Context) :
    DeclValue .impure → Type
  | .code code =>
      CodeReady context code
  | .extern _ =>
      PUnit

/-- Join-resolution readiness of one declaration: its value is ready in the context
`FunctionContext.forDeclaration baseContext declaration`. -/
structure DeclReady
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Type where
  value :
    DeclValueReady
      (FunctionContext.forDeclaration baseContext declaration)
      declaration.value

/-- Check one declaration: an extern is trivially ready, and a code body is checked by `checkCode` in the declaration's
function context. -/
def checkDecl
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Except CheckError (DeclReady baseContext declaration) :=
  match hvalue : declaration.value with
  | .extern _ =>
      .ok {
        value := hvalue ▸ PUnit.unit
      }
  | .code code =>
      match
          checkCode
            (FunctionContext.forDeclaration baseContext declaration)
            code with
      | .error error =>
          .error error
      | .ok ready =>
          .ok {
            value := by
              simpa only [DeclValueReady, hvalue] using ready
          }

/-- Join-resolution readiness for a complete declaration list. -/
inductive DeclarationsReady
    (context : Direct.Context) :
    List (Decl .impure) → Type where
  | nil :
      DeclarationsReady context []
  | cons
      (headReady : DeclReady context head)
      (tailReady : DeclarationsReady context tail) :
      DeclarationsReady context (head :: tail)

/-- Check every declaration of a list in order, returning the first `CheckError` on failure. -/
def checkDeclarations
    (context : Direct.Context) :
    (declarations : List (Decl .impure)) →
      Except CheckError (DeclarationsReady context declarations)
  | [] =>
      .ok .nil
  | declaration :: declarations => do
      let headReady ←
        checkDecl context declaration
      let tailReady ←
        checkDeclarations context declarations
      return .cons headReady tailReady

/-- Join-resolution readiness for an exact retained function section. -/
def FunctionSectionReady
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Type :=
  DeclarationsReady
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Check every declaration retained by internalization. -/
def checkFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except CheckError (FunctionSectionReady resolved runtime) :=
  checkDeclarations
    (resolved.context runtime)
    resolved.internalized.declarations.toList

private theorem declaration_of_mem
    {baseContext : Direct.Context}
    {declaration : Decl .impure} :
    ∀ {declarations : List (Decl .impure)},
      DeclarationsReady baseContext declarations →
      declaration ∈ declarations →
      Nonempty (DeclReady baseContext declaration)
  | [], _, membership =>
      nomatch membership
  | _head :: _tail, .cons headReady tailReady, membership =>
      match List.mem_cons.mp membership with
      | .inl equality =>
          ⟨equality ▸ headReady⟩
      | .inr tailMembership =>
          declaration_of_mem tailReady tailMembership

/-- Select one declaration's exact join-resolution readiness. -/
theorem FunctionSectionReady.declaration
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    (ready : FunctionSectionReady resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList) :
    Nonempty (DeclReady (resolved.context runtime) declaration) :=
  declaration_of_mem ready member

/-- Select join-resolution readiness for one exact code declaration. -/
theorem FunctionSectionReady.code
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    {code : Code .impure}
    (ready : FunctionSectionReady resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    Nonempty
      (CodeReady
        (FunctionContext.forDeclaration
          (resolved.context runtime) declaration)
        code) := by
  rcases ready.declaration member with ⟨declarationReady⟩
  exact ⟨by
    simpa only [DeclReady, DeclValueReady, value] using
      declarationReady.value⟩

end CertiLean.EmitC.JoinResolutionReadiness

/-!
### Static-readiness transport across join resolution

Jump readiness is checked against the declaration returned by
`Direct.Context.joinInfo`. Recursive source execution enters the lexically
declared join. `JoinResolutionReadiness.ParametersAgree` records exactly the
observable parameter interface shared by those declarations.

This module transports the two parameter-indexed readiness properties needed
by jump execution across that interface agreement.
-/

namespace CertiLean.EmitC.JoinResolutionReadiness

open Lean.Compiler.LCNF
open CertiLean

namespace ParametersAgree

private theorem everyParameterSeparated_right
    {context : Direct.Context}
    {left right : Param .impure}
    (name_eq :
      Direct.binderName right.binderName =
        Direct.binderName left.binderName) :
    (arguments : List (Arg .impure)) →
      Every
          (NameReadiness.ParameterSeparatedFromArgument context left)
          arguments →
        Every
          (NameReadiness.ParameterSeparatedFromArgument context right)
          arguments
  | [], _ =>
      trivial
  | argument :: arguments, stable => by
      constructor
      ·
        cases argument with
        | erased =>
            trivial
        | fvar fvarId =>
            simpa [NameReadiness.ParameterSeparatedFromArgument, name_eq]
              using stable.1
        | type type impossible =>
            cases impossible
      · exact
          everyParameterSeparated_right name_eq arguments stable.2

/--
Emitted-name separation is invariant under replacement by parameters with the
same generated local names.
-/
theorem cNamesStable_right
    {context : Direct.Context}
    {left right : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (agreement : ParametersAgree left right)
    (stable :
      NameReadiness.JumpCNamesStable context left arguments) :
    NameReadiness.JumpCNamesStable context right arguments := by
  induction agreement generalizing arguments with
  | nil =>
      exact stable
  | @cons left name type right leftTail rightTail
      leftEmission rightEmission tail induction =>
      have name_eq :
          Direct.binderName right.binderName =
            Direct.binderName left.binderName :=
        (NameReadiness.parameterExpression_name rightEmission).symm.trans
          (NameReadiness.parameterExpression_name leftEmission)
      exact ⟨
        everyParameterSeparated_right name_eq arguments stable.1,
        induction stable.2⟩

/--
Pointwise jump representation readiness is invariant under replacement by
parameters with the same emitted local expressions and C types.
-/
theorem jumpArgumentTypesReady_right
    {context : Direct.Context}
    {left right : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (agreement : ParametersAgree left right)
    (ready :
      Readiness.JumpArgumentTypesReady context left arguments) :
    Readiness.JumpArgumentTypesReady context right arguments := by
  induction agreement generalizing arguments with
  | nil =>
      exact ready
  | @cons left name emittedType right leftTail rightTail
      leftEmission rightEmission tail induction =>
      cases ready with
      | fvar sourceType sourceSurfaceType sourceTypeLookup
          sourceTypeEmission leftTypeEmission readyTail =>
          have emittedType_eq :
              emittedType = sourceSurfaceType :=
            Except.ok.inj
              ((Direct.parameterExpression_type leftEmission).symm.trans
                leftTypeEmission)
          have rightTypeEmission :
              Direct.ofImpureType right.type =
                .ok sourceSurfaceType := by
            rw [← emittedType_eq]
            exact Direct.parameterExpression_type rightEmission
          exact
            .fvar sourceType sourceSurfaceType sourceTypeLookup
              sourceTypeEmission rightTypeEmission
              (induction readyTail)
      | erased leftTypeEmission readyTail =>
          have emittedType_eq :
              emittedType = Surface.CType.leanObjectPointer :=
            Except.ok.inj
              ((Direct.parameterExpression_type leftEmission).symm.trans
                leftTypeEmission)
          have rightTypeEmission :
              Direct.ofImpureType right.type =
                .ok .leanObjectPointer := by
            rw [← emittedType_eq]
            exact Direct.parameterExpression_type rightEmission
          exact
            .erased rightTypeEmission (induction readyTail)

end ParametersAgree

end CertiLean.EmitC.JoinResolutionReadiness

namespace CertiLean

open Lean.Compiler.LCNF

namespace EmitC.JoinResolutionReadiness.CodeReady

/-- If the machine-word field update `.uset objectId index valueId next` is join-ready, so is its continuation
`next`. -/
theorem usizeSet_next
    (ready :
      Nonempty
        (CodeReady context (.uset objectId index valueId next))) :
    Nonempty (CodeReady context next) := by
  rcases ready with ⟨ready⟩
  cases ready with
  | usizeSet nextReady =>
      exact ⟨nextReady⟩

/-- If the scalar field update `.sset objectId index offset valueId type next` is join-ready, so is its continuation
`next`. -/
theorem scalarSet_next
    (ready :
      Nonempty
        (CodeReady context
          (.sset objectId index offset valueId type next))) :
    Nonempty (CodeReady context next) := by
  rcases ready with ⟨ready⟩
  cases ready with
  | scalarSet nextReady =>
      exact ⟨nextReady⟩

/-- If the reference-count increment `.inc objectId count check persistent next` is join-ready, so is its continuation
`next`. -/
theorem increment_next
    (ready :
      Nonempty
        (CodeReady context
          (.inc objectId count check persistent next))) :
    Nonempty (CodeReady context next) := by
  rcases ready with ⟨ready⟩
  cases ready with
  | increment nextReady =>
      exact ⟨nextReady⟩

/-- If the reference-count decrement `.dec objectId count check persistent knownObjects next` is join-ready, so is its
continuation `next`. -/
theorem decrement_next
    (ready :
      Nonempty
        (CodeReady context
          (.dec objectId count check persistent knownObjects next))) :
    Nonempty (CodeReady context next) := by
  rcases ready with ⟨ready⟩
  cases ready with
  | decrement nextReady =>
      exact ⟨nextReady⟩

/-- Every member of a join-ready alternative list is join-ready. -/
private theorem nonempty_of_mem :
    {alternatives : List (Alt .impure)} →
    EmitC.JoinResolutionReadiness.AltsReady context alternatives →
    alternative ∈ alternatives →
    Nonempty (EmitC.JoinResolutionReadiness.AltReady context alternative)
  | _, .cons headReady _, .head _ => ⟨headReady⟩
  | _, .cons _ tailReady, .tail _ member => nonempty_of_mem tailReady member

/--
Join-resolution readiness transfers to the exact alternative selected by the
source case semantics.
-/
theorem cases_selected
    (ready :
      Nonempty
        (CodeReady context (.cases caseInfo)))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    Nonempty (CodeReady context body) := by
  rcases ready with ⟨ready⟩
  cases ready with
  | cases alternativesReady =>
      exact selectAlt?_of_forall
        (Q := fun alternative =>
          Nonempty (EmitC.JoinResolutionReadiness.AltReady context alternative))
        (P := fun code => Nonempty (CodeReady context code))
        (fun _ _ ⟨ready⟩ => by cases ready with | constructor ready => exact ⟨ready⟩)
        (fun _ ⟨ready⟩ => by cases ready with | default ready => exact ⟨ready⟩)
        (fun _ member => nonempty_of_mem alternativesReady member) selection

end EmitC.JoinResolutionReadiness.CodeReady

end CertiLean
