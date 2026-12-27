/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Lexical.History

import all CertiLean.Simulation.Block.Locals

/-!
# Generated locals of let declarations

`declareVariables` emits an uninitialized automatic local for every non-tail
let on the current declaration-producing spine. `DeclaredLetOnSpine` records that a let
lies on that spine. `GeneratedLetLocal` and `LetLocal` give the
exact generated local that the internalized `FVarId` resolver selects for it,
transported through preserved lookups and fresh temporaries.
`DeclaredLetLocals` provides these locals for every let still ahead.
`DeclaredLocals` carries it together with the join-parameter provider, is built
from the actual lowering, and is restricted along every continuation. All of
these certificates involve compiler computations only.
-/

@[expose] public section

/-!
## Generated locals for let declarations

`declareVariables` emits an uninitialized automatic local for every
non-tail let declaration on the current declaration-producing spine. This
module connects that real declaration pass to the exact local later selected
through the internalized `FVarId` resolver.

All certificates here contain compiler computations only. Runtime values and
target assignment execution are attached by the ordinary-let simulation.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

/--
A let declaration occurs on the exact spine traversed by
`declareVariables`. Each let edge records that declaration collection does
not stop at a recognized tail call.
-/
inductive DeclaredLetOnSpine
    (context : Direct.Context)
    (target : LetDecl .impure) :
    Code .impure → Prop where
  | head
      (next : Code .impure)
      (notTail :
        ¬Direct.isTailCall context (.let target next)) :
      DeclaredLetOnSpine context target (.let target next)
  | letNext
      (declaration : LetDecl .impure)
      (next : Code .impure)
      (notTail :
        ¬Direct.isTailCall context (.let declaration next))
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target (.let declaration next)
  | joinNext
      (declaration : FunDecl .impure)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target (.jp declaration next)
  | objectSetNext
      (objectId : FVarId)
      (index : Nat)
      (value : Arg .impure)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target
        (.oset objectId index value next)
  | usizeSetNext
      (objectId : FVarId)
      (index : Nat)
      (valueId : FVarId)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target
        (.uset objectId index valueId next)
  | scalarSetNext
      (objectId : FVarId)
      (wordIndex offset : Nat)
      (valueId : FVarId)
      (type : Expr)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target
        (.sset objectId wordIndex offset valueId type next)
  | setTagNext
      (objectId : FVarId)
      (tag : Nat)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target (.setTag objectId tag next)
  | incrementNext
      (objectId : FVarId)
      (count : Nat)
      (check persistent : Bool)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target
        (.inc objectId count check persistent next)
  | decrementNext
      (objectId : FVarId)
      (count : Nat)
      (check persistent : Bool)
      (objects : Option Nat)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target
        (.dec objectId count check persistent objects next)
  | deleteNext
      (objectId : FVarId)
      (next : Code .impure)
      (membership : DeclaredLetOnSpine context target next) :
      DeclaredLetOnSpine context target (.del objectId next)

namespace DeclaredLetOnSpine

/--
The target let declaration occurs in the exact declaration list reconstructed
from `declareVariables`.
-/
theorem declarationMember
    {context : Direct.Context}
    {target : LetDecl .impure}
    {code : Code .impure}
    (spine : DeclaredLetOnSpine context target code)
    {declarations : List (Surface.CType × String)}
    (emitted :
      ConstructorCorrespondence.declarations? context code =
        some declarations) :
    ∃ surfaceType,
      Direct.ofImpureType target.type = .ok surfaceType ∧
        (surfaceType, Direct.binderName target.binderName) ∈
          declarations := by
  induction spine generalizing declarations with
  | head next notTail =>
      cases typeEmission :
          Direct.ofImpureType target.type with
      | error error =>
          simp [ConstructorCorrespondence.declarations?,
            notTail, ConstructorCorrespondence.resultValue?, typeEmission]
            at emitted
      | ok surfaceType =>
          cases restEmitted :
              ConstructorCorrespondence.declarations?
                context next with
          | none =>
              simp [ConstructorCorrespondence.declarations?,
                notTail, ConstructorCorrespondence.resultValue?, typeEmission,
                restEmitted] at emitted
          | some rest =>
              simp [ConstructorCorrespondence.declarations?,
                notTail, ConstructorCorrespondence.resultValue?, typeEmission,
                restEmitted] at emitted
              subst declarations
              exact ⟨surfaceType, rfl, by simp⟩
  | letNext declaration next notTail membership inductionHypothesis =>
      cases typeEmission :
          Direct.ofImpureType declaration.type with
      | error error =>
          simp [ConstructorCorrespondence.declarations?,
            notTail, ConstructorCorrespondence.resultValue?, typeEmission]
            at emitted
      | ok surfaceType =>
          cases restEmitted :
              ConstructorCorrespondence.declarations?
                context next with
          | none =>
              simp [ConstructorCorrespondence.declarations?,
                notTail, ConstructorCorrespondence.resultValue?, typeEmission,
                restEmitted] at emitted
          | some rest =>
              simp [ConstructorCorrespondence.declarations?,
                notTail, ConstructorCorrespondence.resultValue?, typeEmission,
                restEmitted] at emitted
              subst declarations
              obtain ⟨targetType, targetTypeEmission, targetMember⟩ :=
                inductionHypothesis restEmitted
              exact
                ⟨targetType, targetTypeEmission, by simp [targetMember]⟩
  | joinNext declaration next membership inductionHypothesis =>
      cases parameter :
          ConstructorCorrespondence.parameterDeclarations?
            declaration.params.toList with
      | none =>
          simp [ConstructorCorrespondence.declarations?,
            parameter] at emitted
      | some parameterDeclarations =>
          cases restEmitted :
              ConstructorCorrespondence.declarations?
                context next with
          | none =>
              simp [ConstructorCorrespondence.declarations?,
                parameter, restEmitted] at emitted
          | some rest =>
              simp [ConstructorCorrespondence.declarations?,
                parameter, restEmitted] at emitted
              subst declarations
              obtain ⟨surfaceType, typeEmission, member⟩ :=
                inductionHypothesis restEmitted
              exact
                ⟨surfaceType, typeEmission,
                  List.mem_append_right parameterDeclarations member⟩
  | objectSetNext objectId index value next membership inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        emitted
  | usizeSetNext objectId index valueId next membership inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        emitted
  | scalarSetNext objectId wordIndex offset valueId type next membership
      inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        emitted
  | setTagNext objectId tag next membership inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        emitted
  | incrementNext objectId count check persistent next membership
      inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        emitted
  | decrementNext objectId count check persistent objects next membership
      inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        emitted
  | deleteNext objectId next membership inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        emitted

end DeclaredLetOnSpine

/--
The exact generated local produced for one non-tail let declaration.
-/
structure GeneratedLetLocal
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (declaration : LetDecl .impure) : Type where
  destinationSurfaceType : Surface.CType
  generatedLocal :
    GeneratedLocalBindingCertificate clightContext loweringState
      destinationSurfaceType
      (Direct.binderName declaration.binderName)
  variableMember :
    (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
      loweringState.variables
  typeEmission :
    Direct.ofImpureType declaration.type =
      .ok destinationSurfaceType

/--
The exact generated let local selected through the internalized `FVarId`
resolver.
-/
structure LetLocal
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (declaration : LetDecl .impure) : Type
    extends
      GeneratedLetLocal clightContext loweringState declaration where
  localEmission :
    directContext.local declaration.fvarId =
      .ok (.local
        (Direct.binderName declaration.binderName)
        destinationSurfaceType)

namespace GeneratedLetLocal

/-- Transport one generated let local through preserved local lookups. -/
@[no_expose] def rebaseLoweringState
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {declaration : LetDecl .impure}
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item},
        item ∈ initialState.variables →
          item ∈ finalState.variables)
    (certificate :
      GeneratedLetLocal clightContext initialState declaration) :
    GeneratedLetLocal clightContext finalState declaration where
  destinationSurfaceType := certificate.destinationSurfaceType
  generatedLocal :=
    GeneratedLocalBindingCertificate.ofResolution
      certificate.generatedLocal.binding
      certificate.generatedLocal.typeTranslation
      certificate.generatedLocal.kind
      (preservesLocal certificate.generatedLocal.resolves)
  variableMember :=
    preservesVariable certificate.variableMember
  typeEmission := certificate.typeEmission

end GeneratedLetLocal

namespace LetLocal

/-- Attach the internalized resolver equality to one generated let local. -/
def ofGenerated
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (generated :
      GeneratedLetLocal clightContext loweringState declaration)
    (ready :
      NameReadiness.LetResolverReady directContext declaration) :
    LetLocal directContext clightContext loweringState declaration := by
  have localEmission :
      directContext.local declaration.fvarId =
        .ok (.local
          (Direct.binderName declaration.binderName)
          generated.destinationSurfaceType) := by
    rcases ready with
      ⟨resolvedSurfaceType, resolvedTypeEmission, resolvedLocalEmission⟩
    have surfaceType_eq :
        generated.destinationSurfaceType = resolvedSurfaceType :=
      Except.ok.inj
        (generated.typeEmission.symm.trans resolvedTypeEmission)
    subst resolvedSurfaceType
    exact resolvedLocalEmission
  exact {
    toGeneratedLetLocal := generated
    localEmission := localEmission
  }

/-- Transport one exact let local through preserved local lookups. -/
@[no_expose] def rebaseLoweringState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {declaration : LetDecl .impure}
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item},
        item ∈ initialState.variables →
          item ∈ finalState.variables)
    (certificate :
      LetLocal directContext clightContext initialState
        declaration) :
    LetLocal directContext clightContext finalState declaration where
  toGeneratedLetLocal :=
    certificate.toGeneratedLetLocal.rebaseLoweringState
      preservesLocal preservesVariable
  localEmission := certificate.localEmission

/--
Transport one generated let local across allocation of a fresh Clight
temporary. Fresh temporaries do not alter source-local resolution or the
function's generated-variable declarations.
-/
def rebaseAfterFreshTemporary
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {type : CertiLean.CompCert.V318.Clight.CType}
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState type)
    (certificate :
      LetLocal directContext clightContext loweringState
        declaration) :
    LetLocal directContext clightContext fresh.finalState
      declaration :=
  rebaseLoweringState
    (by
      intro name binding resolution
      simpa [ToClight.FreshTemporaryCertificate.finalState] using
        resolution)
    (by
      intro item membership
      simpa [ToClight.FreshTemporaryCertificate.finalState] using
        membership)
    certificate

/--
Transporting a let local across a fresh temporary (`rebaseAfterFreshTemporary`) keeps the binding of
its generated local.
-/
@[simp]
theorem rebaseAfterFreshTemporary_binding
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {type : CertiLean.CompCert.V318.Clight.CType}
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState type)
    (certificate :
      LetLocal directContext clightContext loweringState
        declaration) :
    (rebaseAfterFreshTemporary fresh certificate).generatedLocal.binding =
      certificate.generatedLocal.binding := by
  rfl

end LetLocal

/--
Generated-local certificates for every let declaration still on the exact
current declaration-producing spine.
-/
def DeclaredLetLocals
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (code : Code .impure) : Prop :=
  ∀ {declaration : LetDecl .impure},
    DeclaredLetOnSpine directContext declaration code →
      Nonempty
        (GeneratedLetLocal clightContext loweringState declaration)

namespace EmittedCodeLowering

/--
The real declaration prefix supplies the exact generated local for any
non-tail let on the current declaration-producing spine.
-/
theorem declaredLetGeneratedLocal
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : CertiLean.CompCert.V318.Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody)
    {declaration : LetDecl .impure}
    (spine :
      DeclaredLetOnSpine directContext declaration code) :
    Nonempty
      (GeneratedLetLocal clightContext
        lowering.basicInitialState declaration) := by
  obtain ⟨declarations, emittedDeclarations, _⟩ :=
    ConstructorCorrespondence.declareVariables_text
      lowering.declarationsEmission
  obtain ⟨surfaceType, typeEmission, declarationMember⟩ :=
    spine.declarationMember emittedDeclarations
  obtain ⟨identifier, clightType, identifierResolution,
      typeTranslation, localResolution⟩ :=
    lower_declareVariables_member_resolves_generated
      lowering.declarationsEmission emittedDeclarations
      lowering.declarationsLowering declarationMember
  have variableMember :
      (identifier, clightType) ∈
        lowering.basicInitialState.variables :=
    lower_declareVariables_member_variable
      lowering.declarationsEmission emittedDeclarations
      lowering.declarationsLowering declarationMember
      identifierResolution typeTranslation
  let binding : ToClight.LocalBinding := {
    sourceName := Direct.binderName declaration.binderName
    identifier := identifier
    type := clightType
    kind := .variable
  }
  exact ⟨{
    destinationSurfaceType := surfaceType
    generatedLocal :=
      GeneratedLocalBindingCertificate.ofResolution binding
        typeTranslation rfl (by simpa [binding] using localResolution)
    variableMember := by
      change (identifier, clightType) ∈
        lowering.basicInitialState.variables
      exact variableMember
    typeEmission := typeEmission
  }⟩

end EmittedCodeLowering

namespace DeclaredLetLocals

/-- Transport the complete provider through preserved local lookups. -/
theorem rebaseLoweringState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {code : Code .impure}
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item},
        item ∈ initialState.variables →
          item ∈ finalState.variables)
    (locals :
      DeclaredLetLocals directContext clightContext
        initialState code) :
    DeclaredLetLocals directContext clightContext
      finalState code := by
  intro declaration spine
  exact
    ⟨(Classical.choice (locals spine)).rebaseLoweringState
      preservesLocal preservesVariable⟩

/-- Select the generated local of the leading non-tail let declaration. -/
theorem head
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext
        loweringState (.let declaration next))
    (notTail :
      ¬Direct.isTailCall directContext (.let declaration next)) :
    Nonempty
      (GeneratedLetLocal clightContext loweringState declaration) :=
  locals (.head next notTail)

end DeclaredLetLocals

end CertiLean.EmitC.Simulation

/-!
## Generated locals declared ahead of execution

The declaration prefix allocates locals for both ordinary let
binders and declared join parameters. Recursive execution carries these
compiler-only providers together so every constructor transports one coherent
certificate for the declarations still ahead on the current code spine.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF

/-- All generated locals declared ahead on one code spine. -/
structure DeclaredLocals
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (code : Code .impure) : Prop where
  joinParameters :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState code
  lets :
    DeclaredLetLocals directContext clightContext
      loweringState code

namespace DeclaredLocals

/-- Build both declaration providers from the actual lowering. -/
theorem ofLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : CertiLean.CompCert.V318.Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) :
    DeclaredLocals directContext clightContext
      lowering.basicInitialState code where
  joinParameters := by
    intro declaration spine
    exact lowering.declaredJoinParameterVariableLocals spine
  lets := by
    intro declaration spine
    exact lowering.declaredLetGeneratedLocal spine

/--
Transport both declaration providers through preserved local lookups and
generated-variable membership.
-/
theorem rebaseLoweringState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {code : Code .impure}
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item},
        item ∈ initialState.variables →
          item ∈ finalState.variables)
    (locals :
      DeclaredLocals directContext clightContext
        initialState code) :
    DeclaredLocals directContext clightContext finalState code where
  joinParameters :=
    DeclaredJoinParameterLocals.rebaseLoweringState
      preservesLocal preservesVariable locals.joinParameters
  lets :=
    DeclaredLetLocals.rebaseLoweringState
      preservesLocal preservesVariable locals.lets

/-- Restrict both providers to a non-tail let continuation. -/
theorem letNext
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredLocals directContext clightContext loweringState
        (.let declaration next))
    (notTail :
      ¬Direct.isTailCall directContext (.let declaration next)) :
    DeclaredLocals directContext clightContext loweringState
      next where
  joinParameters := by
    intro target spine
    exact locals.joinParameters (.letNext declaration next notTail spine)
  lets := by
    intro target spine
    exact locals.lets (.letNext declaration next notTail spine)

/-- Restrict both providers to a join continuation. -/
theorem joinPointNext
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredLocals directContext clightContext loweringState
        (.jp declaration next)) :
    DeclaredLocals directContext clightContext loweringState
      next where
  joinParameters := by
    intro target spine
    exact locals.joinParameters (.joinNext declaration next spine)
  lets := by
    intro target spine
    exact locals.lets (.joinNext declaration next spine)

/-- Restrict both providers to a `usize`-set continuation. -/
theorem usizeSetNext
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {index : Nat}
    {valueId : FVarId}
    {next : Code .impure}
    (locals :
      DeclaredLocals directContext clightContext loweringState
        (.uset objectId index valueId next)) :
    DeclaredLocals directContext clightContext loweringState
      next where
  joinParameters := by
    intro target spine
    exact locals.joinParameters (.usizeSetNext objectId index valueId next spine)
  lets := by
    intro target spine
    exact locals.lets (.usizeSetNext objectId index valueId next spine)

/-- Restrict both providers to a scalar-set continuation. -/
theorem scalarSetNext
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {wordIndex offset : Nat}
    {valueId : FVarId}
    {type : Expr}
    {next : Code .impure}
    (locals :
      DeclaredLocals directContext clightContext loweringState
        (.sset objectId wordIndex offset valueId type next)) :
    DeclaredLocals directContext clightContext loweringState
      next where
  joinParameters := by
    intro target spine
    exact locals.joinParameters (.scalarSetNext objectId wordIndex offset valueId type next spine)
  lets := by
    intro target spine
    exact locals.lets (.scalarSetNext objectId wordIndex offset valueId type next spine)

/-- Restrict both providers to an increment continuation. -/
theorem incrementNext
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {next : Code .impure}
    (locals :
      DeclaredLocals directContext clightContext loweringState
        (.inc objectId count check persistent next)) :
    DeclaredLocals directContext clightContext loweringState
      next where
  joinParameters := by
    intro target spine
    exact locals.joinParameters (.incrementNext objectId count check persistent next spine)
  lets := by
    intro target spine
    exact locals.lets (.incrementNext objectId count check persistent next spine)

/-- Restrict both providers to a decrement continuation. -/
theorem decrementNext
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (locals :
      DeclaredLocals directContext clightContext loweringState
        (.dec objectId count check persistent objects next)) :
    DeclaredLocals directContext clightContext loweringState
      next where
  joinParameters := by
    intro target spine
    exact locals.joinParameters (.decrementNext objectId count check persistent objects next spine)
  lets := by
    intro target spine
    exact locals.lets (.decrementNext objectId count check persistent objects next spine)

end DeclaredLocals

end CertiLean.EmitC.Simulation
