/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.ElimDead.Ready

/-!
# Retained join environments for dead-local elimination

Certificates attached to join declarations that survive dead-local elimination, so that
a jump into a retained body can be simulated. `DeadReadyJoinDecl` records the captured
scope, the exact body trace and the readiness of the body. `DeadClosedJoinDecl` adds a
`DeadCodeTrace.ClosedCertificate` for the body, `DeadFreshClosedJoinDecl` fixes a
protected predicate from which the eliminated binders are fresh, and
`DeadFreshClosedJoinEvidence` packages this evidence independently of the current scope.

These lift to a relation on join environments indexed by the current live set,
`JoinEnv.DeadFreshClosedOnUsedOr`, which has monotonicity lemmas, insertion of retained
or dead joins, and a lookup theorem that returns the stored certificate.
`DeadJoinDeclCompatible` and `JoinEnv.DeadCompatibleOnUsed` allow each declaration to
be either unchanged or traced, and they preserve jump metadata and parameter binding.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
A retained closed join declaration together with the lexical scope captured
by its body and the readiness proof for that body.

The capture scope may be smaller than the current execution scope, but every
captured local remains present in the current scope.
-/
structure DeadReadyJoinDecl
    (globals : GlobalInfo)
    (limits : RuntimeLimits)
    (currentScope : Scope)
    (ambient : FVarId → Prop)
    (source target : FunDecl .impure) where
  captureScope : Scope
  captureExtends :
    Scope.UsedExtends captureScope currentScope
  declarationTrace :
    DeadJoinDeclTrace source target
  bodyStart : UsedLocalDecls
  bodyFinish : UsedLocalDecls
  bodyTrace :
    DeadCodeTrace bodyStart source.value bodyFinish target.value
  finishProtected :
    ∀ fvarId, UsedLocalDecls.Live bodyFinish fvarId →
      ambient fvarId
  ready :
    CodeReady globals limits
      (captureScope.addParams source.params.toList)
      source.value

/--
A retained closed join declaration whose exact body trace carries a complete
closed semantic certificate.

This strengthens `DeadReadyJoinDecl` at the recursive-control-flow boundary:
a live jump can recover not only body readiness, but also the certificate used
to simulate the finite source body execution.
-/
structure DeadClosedJoinDecl
    (primitives : Primitives)
    (globals : GlobalInfo)
    (limits : RuntimeLimits)
    (currentScope : Scope)
    (ambient : FVarId → Prop)
    (source target : FunDecl .impure) where
  captureScope : Scope
  captureExtends :
    Scope.UsedExtends captureScope currentScope
  declarationTrace :
    DeadJoinDeclTrace source target
  bodyStart : UsedLocalDecls
  bodyFinish : UsedLocalDecls
  bodyTrace :
    DeadCodeTrace bodyStart source.value bodyFinish target.value
  finishProtected :
    ∀ fvarId, UsedLocalDecls.Live bodyFinish fvarId →
      ambient fvarId
  certificate :
    DeadCodeTrace.ClosedCertificate primitives globals limits
      (_scope := captureScope.addParams source.params.toList)
      bodyTrace

/--
A retained closed join declaration together with the ambient-freshness proof
for its exact body certificate.

This structure deliberately keeps the ambient predicate fixed: freshness of
eliminated binders is contravariant in the protected set.
-/
structure DeadFreshClosedJoinDecl
    (primitives : Primitives)
    (globals : GlobalInfo)
    (limits : RuntimeLimits)
    (currentScope : Scope)
    (ambient : FVarId → Prop)
    (source target : FunDecl .impure) where
  closed :
    DeadClosedJoinDecl primitives globals limits currentScope ambient
      source target
  fresh :
    closed.certificate.AmbientFresh ambient

/--
Scope-independent semantic evidence for one retained join declaration.

The exact certificate records the lexical scope captured when the declaration
was created. The surrounding execution may later enter the body from a larger
dynamic join environment, so the evidence itself does not require that
environment's current scope as an index.
-/
structure DeadFreshClosedJoinEvidence
    (primitives : Primitives)
    (globals : GlobalInfo)
    (limits : RuntimeLimits)
    (observed : UsedLocalDecls)
    (ambient : FVarId → Prop)
    (source target : FunDecl .impure) where
  captureScope : Scope
  declarationTrace :
    DeadJoinDeclTrace source target
  bodyStart : UsedLocalDecls
  bodyFinish : UsedLocalDecls
  bodyTrace :
    DeadCodeTrace bodyStart source.value bodyFinish target.value
  observedCovered :
    ∀ fvarId, UsedLocalDecls.Live observed fvarId →
      UsedLocalDecls.Live bodyStart fvarId ∨ ambient fvarId
  finishProtected :
    ∀ fvarId, UsedLocalDecls.Live bodyFinish fvarId →
      ambient fvarId
  capturedProtected :
    ∀ fvarId, bodyTrace.Captured fvarId →
      ambient fvarId
  certificate :
    DeadCodeTrace.ClosedCertificate primitives globals limits
      (_scope := captureScope.addParams source.params.toList)
      bodyTrace
  fresh :
    certificate.AmbientFresh ambient

/--
Every source join that is live now or protected for a later retained-body
jump has a matching target declaration with a fresh closed body certificate.
-/
abbrev JoinEnv.DeadFreshClosedOnUsedOr
    (primitives : Primitives)
    (globals : GlobalInfo)
    (limits : RuntimeLimits)
    (observed : UsedLocalDecls)
    (ambient : FVarId → Prop)
    (used : UsedLocalDecls)
    (source target : JoinEnv) : Prop :=
  JoinEnv.RelatedOnUsedOr used ambient
    (fun sourceDecl targetDecl =>
      Nonempty
        (DeadFreshClosedJoinEvidence primitives globals limits
          observed ambient sourceDecl targetDecl))
    source target

namespace JoinEnv.DeadFreshClosedOnUsedOr

/--
Closed evidence persists when every newly requested identifier was already
live or protected.
-/
theorem mono
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {observed : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {smaller larger : UsedLocalDecls}
    {source target : JoinEnv}
    (hclosed :
      JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
        observed ambient larger source target)
    (hselected :
      ∀ fvarId,
        (UsedLocalDecls.Live smaller fvarId ∨ ambient fvarId) →
          UsedLocalDecls.Live larger fvarId ∨ ambient fvarId) :
    JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
      observed ambient smaller source target :=
  JoinEnv.RelatedOnUsedOr.mono hclosed hselected

/-- Ordinary used-local containment is enough to restrict closed evidence. -/
theorem monoUsed
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {observed : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {smaller larger : UsedLocalDecls}
    {source target : JoinEnv}
    (hclosed :
      JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
        observed ambient larger source target)
    (hlive :
      ∀ fvarId, UsedLocalDecls.Live smaller fvarId →
        UsedLocalDecls.Live larger fvarId) :
    JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
      observed ambient smaller source target :=
  mono hclosed <| by
    intro fvarId hselected
    exact hselected.elim
      (fun hsmall => Or.inl (hlive fvarId hsmall))
      Or.inr

/--
Insert a retained source/target pair together with its exact recursive
certificate and stable protected-local bounds.
-/
theorem insertCertificate
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {observed : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {used start finish : UsedLocalDecls}
    {source target : JoinEnv}
    (hclosed :
      JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
        observed ambient used source target)
    {scope : Scope}
    {joinId : FVarId}
    {binderName : Name}
    {params : Array (Param .impure)}
    {type : Expr}
    {sourceBody targetBody : Code .impure}
    (hbodyTrace :
      DeadCodeTrace start sourceBody finish targetBody)
    (hcertificate :
      DeadCodeTrace.ClosedCertificate primitives globals limits
        (_scope := scope.addParams params.toList) hbodyTrace)
    (hcertificateFresh :
      hcertificate.AmbientFresh ambient)
    (hobservedCovered :
      ∀ fvarId, UsedLocalDecls.Live observed fvarId →
        UsedLocalDecls.Live start fvarId ∨ ambient fvarId)
    (hfinishProtected :
      ∀ fvarId, UsedLocalDecls.Live finish fvarId →
        ambient fvarId)
    (hcapturedProtected :
      ∀ fvarId, hbodyTrace.Captured fvarId →
        ambient fvarId) :
    JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
      observed ambient used
      (source.insert
        (.mk joinId binderName params type sourceBody))
      (target.insert
        (.mk joinId binderName params type targetBody)) := by
  refine
    JoinEnv.RelatedOnUsedOr.insert hclosed
      (.mk joinId binderName params type sourceBody)
      (.mk joinId binderName params type targetBody)
      rfl ?_
  exact
    ⟨{
      captureScope := scope
      declarationTrace := .mk hbodyTrace
      bodyStart := start
      bodyFinish := finish
      bodyTrace := hbodyTrace
      observedCovered := hobservedCovered
      finishProtected := hfinishProtected
      capturedProtected := hcapturedProtected
      certificate := hcertificate
      fresh := hcertificateFresh
    }⟩

/--
A source-only erased join preserves closed evidence when its name is excluded
from both the current live set and the stable protected predicate.
-/
theorem insertSourceDead
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {observed : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {used : UsedLocalDecls}
    {source target : JoinEnv}
    (hclosed :
      JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
        observed ambient used source target)
    (decl : FunDecl .impure)
    (hdead : used.contains decl.fvarId = false)
    (hprotected :
      ∀ fvarId, ambient fvarId →
        fvarId.name ≠ decl.fvarId.name) :
    JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
      observed ambient used (source.insert decl) target :=
  JoinEnv.RelatedOnUsedOr.insertSourceExcluded hclosed decl <| by
    intro fvarId hselected
    exact hselected.elim
      (UsedLocalDecls.excludesName_of_not_contains hdead fvarId)
      (hprotected fvarId)

/--
A live-or-protected lookup exposes the exact recursive body certificate and
all stable observation bounds stored at insertion.
-/
theorem lookup
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {observed : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {used : UsedLocalDecls}
    {source target : JoinEnv}
    (hclosed :
      JoinEnv.DeadFreshClosedOnUsedOr primitives globals limits
        observed ambient used source target)
    {fvarId : FVarId}
    (hselected :
      UsedLocalDecls.Live used fvarId ∨ ambient fvarId)
    {sourceDecl : FunDecl .impure}
    (hsource : source fvarId = some sourceDecl) :
    ∃ targetDecl, ∃ captureScope : Scope, ∃ bodyStart bodyFinish,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart
            sourceDecl.value bodyFinish targetDecl.value,
        target fvarId = some targetDecl ∧
          DeadJoinDeclTrace sourceDecl targetDecl ∧
          (∀ candidateId,
            UsedLocalDecls.Live observed candidateId →
              UsedLocalDecls.Live bodyStart candidateId ∨
                ambient candidateId) ∧
          (∀ candidateId,
            UsedLocalDecls.Live bodyFinish candidateId →
              ambient candidateId) ∧
          (∀ candidateId,
            bodyTrace.Captured candidateId →
              ambient candidateId) ∧
          ∃ certificate :
              DeadCodeTrace.ClosedCertificate
                primitives globals limits
                (_scope :=
                  captureScope.addParams sourceDecl.params.toList)
                bodyTrace,
            certificate.AmbientFresh ambient := by
  obtain ⟨targetDecl, htarget, hdecl⟩ :=
    hclosed fvarId hselected sourceDecl hsource
  obtain ⟨hdecl⟩ := hdecl
  exact
    ⟨targetDecl, hdecl.captureScope,
      hdecl.bodyStart, hdecl.bodyFinish, hdecl.bodyTrace,
      htarget, hdecl.declarationTrace,
      hdecl.observedCovered,
      hdecl.finishProtected, hdecl.capturedProtected,
      hdecl.certificate, hdecl.fresh⟩

end JoinEnv.DeadFreshClosedOnUsedOr

/--
Ambient declarations may remain unchanged, while a retained join declaration
may carry an exact transformed-body trace.
-/
def DeadJoinDeclCompatible
    (source target : FunDecl .impure) : Prop :=
  source = target ∨ DeadJoinDeclTrace source target

namespace DeadJoinDeclCompatible

/-- Every unchanged join declaration is compatible with itself. -/
theorem refl
    (decl : FunDecl .impure) :
    DeadJoinDeclCompatible decl decl :=
  Or.inl rfl

end DeadJoinDeclCompatible

/--
The source and target join environments are compatible on every identifier
currently observable to dead-local analysis.
-/
abbrev JoinEnv.DeadCompatibleOnUsed
    (used : UsedLocalDecls) (source target : JoinEnv) : Prop :=
  JoinEnv.RelatedOnUsed used DeadJoinDeclCompatible source target

namespace JoinEnv.DeadCompatibleOnUsed

/-- Join-environment agreement induces dead-local compatibility. -/
theorem of_agrees
    {used : UsedLocalDecls} {source target : JoinEnv}
    (hagrees : JoinEnv.AgreesOnUsed used source target) :
    JoinEnv.DeadCompatibleOnUsed used source target :=
  JoinEnv.RelatedOnUsed.of_agrees
    hagrees DeadJoinDeclCompatible.refl

/-- Every join environment is dead-local compatible with itself. -/
theorem refl
    (used : UsedLocalDecls) (joins : JoinEnv) :
    JoinEnv.DeadCompatibleOnUsed used joins joins :=
  of_agrees (JoinEnv.AgreesOnUsed.refl used joins)

/-- Dead-local environment compatibility is monotone in the live set. -/
theorem mono
    {smaller larger : UsedLocalDecls} {source target : JoinEnv}
    (hcompatible :
      JoinEnv.DeadCompatibleOnUsed larger source target)
    (hlive :
      ∀ fvarId, UsedLocalDecls.Live smaller fvarId →
        UsedLocalDecls.Live larger fvarId) :
    JoinEnv.DeadCompatibleOnUsed smaller source target :=
  JoinEnv.RelatedOnUsed.mono hcompatible hlive

/-- A source-only dead join insertion preserves compatibility. -/
theorem insertSourceDead
    {used : UsedLocalDecls} {source target : JoinEnv}
    (hcompatible :
      JoinEnv.DeadCompatibleOnUsed used source target)
    (decl : FunDecl .impure)
    (hdead : used.contains decl.fvarId = false) :
    JoinEnv.DeadCompatibleOnUsed used
      (source.insert decl) target :=
  JoinEnv.RelatedOnUsed.insertSourceDead
    hcompatible decl hdead

end JoinEnv.DeadCompatibleOnUsed

end Runtime

end LeanCodegen
