/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Ready.Basic
import LeanCodegen.EmitC.Resolve

/-!
# Representation readiness for jumps

Jump emission assigns each emitted argument expression directly to the matching
generated join-parameter local. Type readiness shows both sides are supported; the
assignment proof also needs them to lower to the same Surface C representation.
`JumpArgumentTypesReady` records this pointwise over the real impure-LCNF argument and
parameter lists, with an erased argument emitted as `lean_box(0)` into an object-pointer
destination. Its lemmas cover lengths, heads, tails and erased-argument emission, and
`sameImpureSurfaceType` decides equality on the finite range of `Direct.ofImpureType`,
giving a decision procedure for the predicate.

`CodeJumpTypesReady` lifts the invariant over every code constructor, including join
bodies, case alternatives and continuation-bearing operations. Fuelled checkers extend
it to declarations, declaration lists and the function section, and
`validateFunctionSection_sound` shows the Boolean validation retains the full
certificate. Closing inversions carry `CodeJumpTypesReady` to continuations, join bodies
and selected case alternatives.
-/

namespace LeanCodegen.EmitC.Readiness

open Lean
open Lean.Compiler.LCNF
open LeanCodegen

/--
The source local and destination parameter of every generated jump assignment
have one shared Surface C representation.

An erased argument is emitted as `lean_box(0)`, whose result has
`leanObjectPointer` representation.
-/
inductive JumpArgumentTypesReady
    (context : Direct.Context) :
    List (Param .impure) → List (Arg .impure) → Prop where
  | nil :
      JumpArgumentTypesReady context [] []
  | fvar
      (sourceType : Expr)
      (surfaceType : Surface.CType)
      (sourceTypeLookup :
        context.localType argumentId = some sourceType)
      (sourceTypeEmission :
        Direct.ofImpureType sourceType = .ok surfaceType)
      (parameterTypeEmission :
        Direct.ofImpureType parameter.type = .ok surfaceType)
      (tail :
        JumpArgumentTypesReady context parameters arguments) :
      JumpArgumentTypesReady context
        (parameter :: parameters) (.fvar argumentId :: arguments)
  | erased
      (parameterTypeEmission :
        Direct.ofImpureType parameter.type =
          .ok .leanObjectPointer)
      (tail :
        JumpArgumentTypesReady context parameters arguments) :
      JumpArgumentTypesReady context
        (parameter :: parameters) (.erased :: arguments)

/--
The exact source lookup and shared emitted representation carried by one
captured jump-argument head.
-/
inductive JumpCapturedTypeReadiness
    (context : Direct.Context)
    (parameter : Param .impure)
    (argumentId : FVarId) : Prop where
  | intro
      (sourceType : Expr)
      (surfaceType : Surface.CType)
      (sourceTypeLookup :
        context.localType argumentId = some sourceType)
      (sourceTypeEmission :
        Direct.ofImpureType sourceType = .ok surfaceType)
      (parameterTypeEmission :
        Direct.ofImpureType parameter.type = .ok surfaceType)

/-- Expose the exact representation facts for one captured head. -/
theorem JumpArgumentTypesReady.fvarHead
    {context : Direct.Context}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {argumentId : FVarId}
    {arguments : List (Arg .impure)}
    (ready :
      JumpArgumentTypesReady context
        (parameter :: parameters) (.fvar argumentId :: arguments)) :
    JumpCapturedTypeReadiness context parameter argumentId := by
  cases ready with
  | fvar sourceType surfaceType sourceTypeLookup sourceTypeEmission
      parameterTypeEmission _ =>
      exact .intro sourceType surfaceType sourceTypeLookup
        sourceTypeEmission parameterTypeEmission

/-- Removing one captured-variable head preserves representation readiness. -/
theorem JumpArgumentTypesReady.fvarTail
    {context : Direct.Context}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {argumentId : FVarId}
    {arguments : List (Arg .impure)}
    (ready :
      JumpArgumentTypesReady context
        (parameter :: parameters) (.fvar argumentId :: arguments)) :
    JumpArgumentTypesReady context parameters arguments := by
  cases ready with
  | fvar _ _ _ _ _ tail =>
      exact tail

/-- Removing one erased head preserves representation readiness. -/
theorem JumpArgumentTypesReady.erasedTail
    {context : Direct.Context}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (ready :
      JumpArgumentTypesReady context
        (parameter :: parameters) (.erased :: arguments)) :
    JumpArgumentTypesReady context parameters arguments := by
  cases ready with
  | erased _ tail =>
      exact tail

/-- Expose the emitted object-pointer representation for one erased head. -/
theorem JumpArgumentTypesReady.erasedHeadEmission
    {context : Direct.Context}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (ready :
      JumpArgumentTypesReady context
        (parameter :: parameters) (.erased :: arguments)) :
    Direct.ofImpureType parameter.type =
      .ok .leanObjectPointer := by
  cases ready with
  | erased parameterTypeEmission _ =>
      exact parameterTypeEmission

/--
The exact emitted captured-source local and join-parameter destination use the
same Surface C type.
-/
theorem JumpCapturedTypeReadiness.emittedTypes_eq
    {context : Direct.Context}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceName destinationName : String}
    {sourceSurfaceType destinationSurfaceType : Surface.CType}
    (ready :
      JumpCapturedTypeReadiness context parameter argumentId)
    (sourceEmission :
      context.local argumentId =
        .ok (.local sourceName sourceSurfaceType))
    (destinationEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType)) :
    sourceSurfaceType = destinationSurfaceType := by
  cases ready with
  | intro sourceType sharedType sourceTypeLookup sourceTypeEmission
      parameterTypeEmission =>
      have emittedSourceType :
          Direct.ofImpureType sourceType =
            .ok sourceSurfaceType :=
        Direct.Context.local_type sourceEmission sourceTypeLookup
      have emittedDestinationType :
          Direct.ofImpureType parameter.type =
            .ok destinationSurfaceType :=
        Direct.parameterExpression_type destinationEmission
      have sharedSource_eq :
          sharedType = sourceSurfaceType :=
        Except.ok.inj
          (sourceTypeEmission.symm.trans emittedSourceType)
      have sharedDestination_eq :
          sharedType = destinationSurfaceType :=
        Except.ok.inj
          (parameterTypeEmission.symm.trans emittedDestinationType)
      exact sharedSource_eq.symm.trans sharedDestination_eq

/--
The exact emitted destination of an erased jump argument has the object-pointer
Surface C type of `lean_box(0)`.
-/
theorem erasedDestinationType_eq
    {parameter : Param .impure}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    (ready :
      Direct.ofImpureType parameter.type =
        .ok .leanObjectPointer)
    (destinationEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType)) :
    destinationSurfaceType = .leanObjectPointer := by
  have emittedDestinationType :
      Direct.ofImpureType parameter.type =
        .ok destinationSurfaceType :=
    Direct.parameterExpression_type destinationEmission
  exact
    (Except.ok.inj
      (ready.symm.trans emittedDestinationType)).symm

/--
Executable equality on the exact finite Surface C representation range of
`Direct.ofImpureType`.
-/
def sameImpureSurfaceType :
    Surface.CType → Surface.CType → Bool
  | .float64, .float64
  | .float32, .float32
  | .uint8, .uint8
  | .uint16, .uint16
  | .uint32, .uint32
  | .uint64, .uint64
  | .size, .size
  | .pointer .leanObject, .pointer .leanObject =>
      true
  | _, _ =>
      false

/-- A successful finite representation comparison proves type equality. -/
theorem sameImpureSurfaceType_eq
    {left right : Surface.CType}
    (same : sameImpureSurfaceType left right = true) :
    left = right := by
  cases left <;> cases right <;>
    simp [sameImpureSurfaceType] at same ⊢
  case pointer.pointer left right =>
    cases left <;> cases right <;>
      simp at same ⊢

/-- Every successfully emitted impure representation compares with itself. -/
theorem sameImpureSurfaceType_self_of_emission
    {type : Expr}
    {surfaceType : Surface.CType}
    (emitted :
      Direct.ofImpureType type = .ok surfaceType) :
    sameImpureSurfaceType surfaceType surfaceType = true := by
  rcases Direct.ofImpureType_result_cases emitted with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

/-!
The representation certificate is executable over the resolved
context and the finite argument and parameter lists.
-/
section JumpArgumentTypesDecidable

/-- `JumpArgumentTypesReady context parameters arguments` is decidable for every context and every parameter and
argument list. -/
instance jumpArgumentTypesReadyDecidable :
    ∀ (context : Direct.Context)
      (parameters : List (Param .impure))
      (arguments : List (Arg .impure)),
      Decidable (JumpArgumentTypesReady context parameters arguments)
  | _, [], [] =>
      isTrue .nil
  | _, [], _ :: _ =>
      isFalse fun ready => by cases ready
  | _, _ :: _, [] =>
      isFalse fun ready => by cases ready
  | context,
      parameter :: parameters,
      .fvar argumentId :: arguments =>
      match sourceTypeLookup :
          context.localType argumentId with
      | none =>
          isFalse fun ready => by
            cases ready with
            | fvar sourceType _ lookup _ _ _ =>
                simp [sourceTypeLookup] at lookup
      | some sourceType =>
          match sourceEmission :
              Direct.ofImpureType sourceType with
          | .error sourceError =>
              isFalse fun ready => by
                cases ready with
                | fvar readySourceType _ lookup emitted _ _ =>
                    have sourceType_eq :
                        readySourceType = sourceType := by
                      simpa [sourceTypeLookup] using lookup.symm
                    subst readySourceType
                    simp [sourceEmission] at emitted
          | .ok sourceSurfaceType =>
              match parameterEmission :
                  Direct.ofImpureType parameter.type with
              | .error parameterError =>
                  isFalse fun ready => by
                    cases ready with
                    | fvar _ _ _ _ emitted _ =>
                        simp [parameterEmission] at emitted
              | .ok parameterSurfaceType =>
                  match surfaceTypesSame :
                      sameImpureSurfaceType
                        sourceSurfaceType parameterSurfaceType with
                  | true =>
                      have surfaceTypes_eq :
                          sourceSurfaceType =
                            parameterSurfaceType :=
                        sameImpureSurfaceType_eq surfaceTypesSame
                      match jumpArgumentTypesReadyDecidable
                          context parameters arguments with
                      | isTrue tail =>
                          isTrue <| by
                            subst parameterSurfaceType
                            exact .fvar sourceType sourceSurfaceType
                              sourceTypeLookup sourceEmission
                              parameterEmission tail
                      | isFalse tailNotReady =>
                          isFalse fun ready =>
                            tailNotReady ready.fvarTail
                  | false =>
                      isFalse fun ready => by
                        cases ready with
                        | fvar readySourceType readySurfaceType
                            lookup sourceEmitted parameterEmitted _ =>
                            have sourceType_eq :
                                readySourceType = sourceType := by
                              simpa [sourceTypeLookup] using lookup.symm
                            subst readySourceType
                            have sourceSurfaceType_eq :
                                readySurfaceType =
                                  sourceSurfaceType := by
                              simpa [sourceEmission] using
                                sourceEmitted.symm
                            have parameterSurfaceType_eq :
                                readySurfaceType =
                                  parameterSurfaceType := by
                              simpa [parameterEmission] using
                                parameterEmitted.symm
                            have emittedTypes_eq :
                                sourceSurfaceType =
                                  parameterSurfaceType :=
                              sourceSurfaceType_eq.symm.trans
                                parameterSurfaceType_eq
                            have sameFalse :
                                sameImpureSurfaceType sourceSurfaceType
                                  sourceSurfaceType = false := by
                              simpa [emittedTypes_eq] using
                                surfaceTypesSame
                            have sameTrue :=
                              sameImpureSurfaceType_self_of_emission
                                sourceEmission
                            exact Bool.noConfusion
                              (sameTrue.symm.trans sameFalse)
  | context,
      parameter :: parameters,
      .erased :: arguments =>
      match parameterEmission :
          Direct.ofImpureType parameter.type with
      | .error parameterError =>
          isFalse fun ready => by
            cases ready with
            | erased emitted _ =>
                simp [parameterEmission] at emitted
      | .ok parameterSurfaceType =>
          match surfaceTypeSame :
              sameImpureSurfaceType parameterSurfaceType
                .leanObjectPointer with
          | true =>
              have surfaceType_eq :
                  parameterSurfaceType =
                    Surface.CType.leanObjectPointer :=
                sameImpureSurfaceType_eq surfaceTypeSame
              match jumpArgumentTypesReadyDecidable
                  context parameters arguments with
              | isTrue tail =>
                  isTrue <| by
                    subst parameterSurfaceType
                    exact .erased parameterEmission tail
              | isFalse tailNotReady =>
                  isFalse fun ready =>
                    tailNotReady ready.erasedTail
          | false =>
              isFalse fun ready => by
                cases ready with
                | erased emitted _ =>
                    have emitted_eq :
                        parameterSurfaceType =
                          Surface.CType.leanObjectPointer := by
                      simpa [parameterEmission] using emitted
                    have sameFalse :
                        sameImpureSurfaceType
                          Surface.CType.leanObjectPointer
                          Surface.CType.leanObjectPointer = false := by
                      simpa [emitted_eq] using surfaceTypeSame
                    have sameTrue :
                        sameImpureSurfaceType
                          Surface.CType.leanObjectPointer
                          Surface.CType.leanObjectPointer = true :=
                      rfl
                    exact Bool.noConfusion
                      (sameTrue.symm.trans sameFalse)

end JumpArgumentTypesDecidable

/-!
Every code node has representation-ready jumps, including jumps
inside join bodies, case alternatives, and continuation-bearing operations.
-/
mutual

  inductive CodeJumpTypesReady
      (context : Direct.Context) : Code .impure → Prop where
    | letDecl
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context (.let declaration next)
    | joinPoint
        (hbody : CodeJumpTypesReady context declaration.value)
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context (.jp declaration next)
    | jump
        (hjoin :
          context.joinInfo fvarId = some declaration)
        (harguments :
          JumpArgumentTypesReady context
            declaration.params.toList arguments.toList) :
        CodeJumpTypesReady context (.jmp fvarId arguments)
    | cases
        (halternatives :
          ∀ alternative ∈ cases.alts.toList,
            AltJumpTypesReady context alternative) :
        CodeJumpTypesReady context (.cases cases)
    | return :
        CodeJumpTypesReady context (.return fvarId)
    | unreachable :
        CodeJumpTypesReady context (.unreach type)
    | objectSet
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context
          (.oset objectId index value next)
    | usizeSet
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context
          (.uset objectId index valueId next)
    | scalarSet
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context (.setTag objectId tag next)
    | increment
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context
          (.inc fvarId count check persistent next)
    | decrement
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context
          (.dec fvarId count check persistent objects next)
    | delete
        (hnext : CodeJumpTypesReady context next) :
        CodeJumpTypesReady context (.del fvarId next)

  inductive AltJumpTypesReady
      (context : Direct.Context) : Alt .impure → Prop where
    | constructor
        (hcode : CodeJumpTypesReady context code) :
        AltJumpTypesReady context (.ctorAlt info code)
    | default
        (hcode : CodeJumpTypesReady context code) :
        AltJumpTypesReady context (.default code)

end

/-- Jump representation readiness of a declaration value: `CodeJumpTypesReady context` for a code body, and no condition
for an `extern` value. -/
def DeclValueJumpTypesReady
    (context : Direct.Context) : DeclValue .impure → Prop
  | .code code => CodeJumpTypesReady context code
  | .extern _ => True

/-- Representation readiness for every jump in one resolved declaration. -/
def DeclJumpTypesReady
    (baseContext : Direct.Context) (declaration : Decl .impure) : Prop :=
  DeclValueJumpTypesReady
    (FunctionContext.forDeclaration baseContext declaration)
    declaration.value

/-- Failures of the jump representation checker: fuel exhaustion, a join point missing from the context, or jump
arguments incompatible with the join parameters. -/
inductive CheckError where
  | outOfFuel
  | missingJoin (fvarId : FVarId)
  | incompatibleJumpArguments

private def checkAltWithFuel
    (_fuel : Nat)
    (context : Direct.Context)
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (PLift (CodeJumpTypesReady context code))) :
    Except CheckError
      (PLift (AltJumpTypesReady context alternative)) := do
  match halternative : alternative with
  | .ctorAlt _ code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨halternative.symm ▸ .constructor ready⟩
  | .default code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨halternative.symm ▸ .default ready⟩

private def checkAltsWithFuel
    (fuel : Nat)
    (context : Direct.Context)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (PLift (CodeJumpTypesReady context code))) :
    (alternatives : List (Alt .impure)) →
      Except CheckError
        (PLift
          (∀ alternative ∈ alternatives,
            AltJumpTypesReady context alternative))
  | [] =>
      .ok ⟨fun _ membership => nomatch membership⟩
  | alternative :: alternatives => do
      let ⟨headReady⟩ ←
        checkAltWithFuel fuel context alternative checkCode
      let ⟨tailReady⟩ ←
        checkAltsWithFuel fuel context checkCode alternatives
      return ⟨fun candidate membership =>
        match List.mem_cons.mp membership with
        | .inl equality =>
            equality ▸ headReady
        | .inr membership =>
            tailReady candidate membership⟩

/--
Total proof-producing checker for representation-compatible jumps over every
real impure LCNF code constructor.

The checker reads the same resolved local and join types used by direct C
emission. Fuel exhaustion or an incompatible assignment can only reject; a
successful result contains the complete recursive readiness proof.
-/
def checkCodeWithFuel :
    (fuel : Nat) →
    (context : Direct.Context) →
    (code : Code .impure) →
    Except CheckError
      (PLift (CodeJumpTypesReady context code))
  | 0, _, _ =>
      .error .outOfFuel
  | fuel + 1, context, code => do
      match hcode : code with
      | .let _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .letDecl nextReady⟩
      | .jp declaration next =>
          let ⟨bodyReady⟩ ←
            checkCodeWithFuel fuel context declaration.value
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸
            .joinPoint bodyReady nextReady⟩
      | .jmp fvarId arguments =>
          match hjoin : context.joinInfo fvarId with
          | none =>
              throw (.missingJoin fvarId)
          | some declaration =>
              if harguments :
                  JumpArgumentTypesReady context
                    declaration.params.toList
                    arguments.toList then
                return ⟨hcode.symm ▸
                  .jump hjoin harguments⟩
              else
                throw .incompatibleJumpArguments
      | .cases cases =>
          let recurse := fun nested =>
            checkCodeWithFuel fuel context nested
          let ⟨alternatives⟩ ←
            checkAltsWithFuel fuel context recurse
              cases.alts.toList
          return ⟨hcode.symm ▸ .cases alternatives⟩
      | .return _ =>
          return ⟨hcode.symm ▸ .return⟩
      | .unreach _ =>
          return ⟨hcode.symm ▸ .unreachable⟩
      | .oset _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .objectSet nextReady⟩
      | .uset _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .usizeSet nextReady⟩
      | .sset _ _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .scalarSet nextReady⟩
      | .setTag _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .setTag nextReady⟩
      | .inc _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .increment nextReady⟩
      | .dec _ _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .decrement nextReady⟩
      | .del _ next =>
          let ⟨nextReady⟩ ←
            checkCodeWithFuel fuel context next
          return ⟨hcode.symm ▸ .delete nextReady⟩

/-- Check every jump in one exact internalized declaration. -/
def checkDecl
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Except CheckError
      (PLift (DeclJumpTypesReady baseContext declaration)) := do
  match hvalue : declaration.value with
  | .extern _ =>
      return ⟨by
        simp [DeclJumpTypesReady, DeclValueJumpTypesReady, hvalue]⟩
  | .code code =>
      let ⟨ready⟩ ←
        checkCodeWithFuel (codeFuel code + 1)
          (FunctionContext.forDeclaration baseContext declaration)
          code
      return ⟨by
        simpa [DeclJumpTypesReady, DeclValueJumpTypesReady, hvalue]
          using ready⟩

/-- Every declaration of the list satisfies `DeclJumpTypesReady context`. -/
def DeclarationsJumpTypesReady
    (context : Direct.Context)
    (declarations : List (Decl .impure)) : Prop :=
  Every (DeclJumpTypesReady context) declarations

/-- Check the complete internalized declaration list in one resolved context. -/
def checkDeclarations
    (context : Direct.Context) :
    (declarations : List (Decl .impure)) →
      Except CheckError
        (PLift
          (DeclarationsJumpTypesReady context declarations)) :=
  Readiness.checkEvery (checkDecl context)

/--
Representation readiness for the exact declarations and context passed to
C emission.
-/
def FunctionSectionJumpTypesReady
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Prop :=
  DeclarationsJumpTypesReady
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Produce the complete resolved-function-section certificate. -/
def checkFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except CheckError
      (PLift (FunctionSectionJumpTypesReady resolved runtime)) :=
  checkDeclarations
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Boolean form of `checkFunctionSection`: `true` exactly when the section certificate is produced. -/
def validateFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Bool :=
  match checkFunctionSection resolved runtime with
  | .ok _ =>
      true
  | .error _ =>
      false

/-- Boolean validation retains the full kernel-checked section certificate. -/
theorem validateFunctionSection_sound
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    (validated :
      validateFunctionSection resolved runtime = true) :
    FunctionSectionJumpTypesReady resolved runtime := by
  cases hcheck : checkFunctionSection resolved runtime with
  | error error =>
      simp [validateFunctionSection, hcheck] at validated
  | ok certificate =>
      exact certificate.down

end LeanCodegen.EmitC.Readiness

namespace LeanCodegen

open Lean.Compiler.LCNF

namespace EmitC.Readiness.CodeJumpTypesReady

/-- `CodeJumpTypesReady` of a `uset` node implies `CodeJumpTypesReady` of its continuation. -/
theorem usizeSet_next
    (ready :
      CodeJumpTypesReady context
        (.uset objectId index valueId next)) :
    CodeJumpTypesReady context next := by
  cases ready
  assumption

/-- `CodeJumpTypesReady` of an `sset` node implies `CodeJumpTypesReady` of its continuation. -/
theorem scalarSet_next
    (ready :
      CodeJumpTypesReady context
        (.sset objectId index offset valueId type next)) :
    CodeJumpTypesReady context next := by
  cases ready
  assumption

/-- `CodeJumpTypesReady` of an `inc` node implies `CodeJumpTypesReady` of its continuation. -/
theorem increment_next
    (ready :
      CodeJumpTypesReady context
        (.inc objectId count check persistent next)) :
    CodeJumpTypesReady context next := by
  cases ready
  assumption

/-- `CodeJumpTypesReady` of a `dec` node implies `CodeJumpTypesReady` of its continuation. -/
theorem decrement_next
    (ready :
      CodeJumpTypesReady context
        (.dec objectId count check persistent knownObjects next)) :
    CodeJumpTypesReady context next := by
  cases ready
  assumption

/-- `CodeJumpTypesReady` of a `cases` node implies `CodeJumpTypesReady` of the alternative body that `selectAlt?`
selects for `tag`. -/
theorem cases_selected
    (ready :
      CodeJumpTypesReady context (.cases caseInfo))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeJumpTypesReady context body := by
  cases ready with
  | cases alternativesReady =>
      exact selectAlt?_of_forall (fun _ _ ready => by cases ready; assumption)
        (fun _ ready => by cases ready; assumption) alternativesReady selection

end EmitC.Readiness.CodeJumpTypesReady

end LeanCodegen
