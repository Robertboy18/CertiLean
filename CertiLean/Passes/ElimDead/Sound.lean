/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.ElimDead.Observe

import all Lean.Compiler.LCNF.Basic

/-!
# Soundness of dead-local elimination

The proof-producing validators of dead-local elimination and the finite simulation
theorem they feed. Certificate fragments of growing coverage each come with a checker
and a conversion to pass semantic resources: `DeadCodeTrace.EnvFreeCertificate` for
eliminated joins without ambient protected locals,
`DeadCodeTrace.StateNeutralCertificate` for traces whose lets are state-neutral, and
`DeadCodeTrace.ObservedCertificate`, which also admits retained heap effects with
concrete observation theorems and preserves ambient locals fresh from its eliminated
binders. `DeadCodeTrace.ProtectedCertificate` gives inspectable protected semantics with
recursive eliminated joins and case alternatives.

`DeadCodeTrace.checkSemanticResources` validates resources beyond the observational
fragment, and `DeadCodeTrace.checkClosedCertificate` builds closed retained-join
certificates at any depth from readiness and an exact liveness trace. By
induction on the source execution (`ClosedCertificate.FiniteMotive`),
`ClosedCertificate.simulateFinite` shows that the transformed code simulates every
finite execution of a closed trace, preserving the live-or-captured observation.
-/

@[expose] public section

namespace CertiLean

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
Proof-producing coverage of the environment-aware fragment needed to validate
eliminated joins without caller-supplied semantic evidence.

The certificate uses no ambient protected locals. Retained joins introduce a
nonempty ambient scope and are validated by the separate retained-join layer.
-/
inductive DeadCodeTrace.EnvFreeCertificate :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      (trace : DeadCodeTrace start source finish target) → Type where
  | «return» :
      DeadCodeTrace.EnvFreeCertificate
        (DeadCodeTrace.return
          (start := start) (fvarId := fvarId))
  | unreachable :
      DeadCodeTrace.EnvFreeCertificate
        (DeadCodeTrace.unreachable
          (start := start) (type := type))
  | keepLet
      {start afterNext : UsedLocalDecls}
      {decl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hkeep :
        afterNext.contains decl.fvarId = true ∨
          deadLetValueSafeToElim decl.value = false}
      (hnext : DeadCodeTrace.EnvFreeCertificate nextTrace)
      (hneutral : LetValue.StateNeutral decl.value) :
      DeadCodeTrace.EnvFreeCertificate
        (DeadCodeTrace.keepLet nextTrace hkeep)
  | eraseLet
      {start afterNext : UsedLocalDecls}
      {decl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hunused : afterNext.contains decl.fvarId = false}
      {hsafe : deadLetValueSafeToElim decl.value = true}
      (hnext : DeadCodeTrace.EnvFreeCertificate nextTrace)
      (hneutral : LetValue.StateNeutral decl.value) :
      DeadCodeTrace.EnvFreeCertificate
        (DeadCodeTrace.eraseLet nextTrace hunused hsafe)
  | eraseJoin
      {start finish : UsedLocalDecls}
      {decl : FunDecl .impure}
      {sourceNext targetNext : Code .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext finish targetNext}
      {hdead : finish.contains decl.fvarId = false}
      (hnext : DeadCodeTrace.EnvFreeCertificate nextTrace) :
      DeadCodeTrace.EnvFreeCertificate
        (DeadCodeTrace.eraseJoin nextTrace hdead)

namespace DeadCodeTrace.EnvFreeCertificate

/-- Interpret an environment-free certificate as join-aware observation. -/
theorem envObservation
    (primitives : Primitives) :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      {trace : DeadCodeTrace start source finish target} →
      DeadCodeTrace.EnvFreeCertificate trace →
        DeadCodeTrace.EnvObservation primitives
          (fun _ => False) trace
  | _, _, _, _, _, .return =>
      DeadCodeTrace.EnvObservation.return
  | _, _, _, _, _, .unreachable =>
      DeadCodeTrace.EnvObservation.unreachable
  | _, _, _, _, _, .keepLet hnext hneutral =>
      DeadCodeTrace.EnvObservation.keepLetStateNeutral
        (envObservation primitives hnext) _ hneutral
  | _, _, _, _, _, .eraseLet hnext hneutral =>
      DeadCodeTrace.EnvObservation.eraseLetStateNeutral
        (envObservation primitives hnext) _ _ hneutral
        (fun _ hfalse => hfalse.elim)
  | _, _, _, _, _, .eraseJoin hnext =>
      DeadCodeTrace.EnvObservation.eraseJoin
        (envObservation primitives hnext) _

/-- Convert a checked environment-free trace into pass semantic resources. -/
def resources
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (certificate :
      DeadCodeTrace.EnvFreeCertificate trace) :
    DeadCodeTrace.Resources primitives trace :=
  ⟨(envObservation primitives certificate).refinement⟩

/--
Proof-producing validator for the environment-free eliminated-join fragment.
-/
def check :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      (trace : DeadCodeTrace start source finish target) →
        Except String (DeadCodeTrace.EnvFreeCertificate trace)
  | _, _, _, _, .return =>
      .ok .return
  | _, _, _, _, .unreachable =>
      .ok .unreachable
  | _, _, _, _, .keepLet hnext _hkeep => do
      let next ← check hnext
      let ⟨hneutral⟩ ← LetValue.checkStateNeutral _
      return .keepLet next hneutral
  | _, _, _, _, .eraseLet hnext _hunused _hsafe => do
      let next ← check hnext
      let ⟨hneutral⟩ ← LetValue.checkStateNeutral _
      return .eraseLet next hneutral
  | _, _, _, _, .eraseJoin hnext _hdead => do
      return .eraseJoin (← check hnext)
  | _, _, _, _, .keepJoin .. =>
      .error "environment-free validator does not cover retained joins"
  | _, _, _, _, .jump =>
      .error "environment-free validator does not cover jumps"
  | _, _, _, _, .cases .. =>
      .error "environment-free validator does not cover cases"
  | _, _, _, _, .keepObjectSet .. =>
      .error "environment-free validator does not cover object-field writes"
  | _, _, _, _, .eraseObjectSet .. =>
      .error "environment-free validator does not cover removed object-field writes"
  | _, _, _, _, .keepUSizeSet .. =>
      .error "environment-free validator does not cover machine-word writes"
  | _, _, _, _, .eraseUSizeSet .. =>
      .error "environment-free validator does not cover removed machine-word writes"
  | _, _, _, _, .keepScalarSet .. =>
      .error "environment-free validator does not cover scalar-byte writes"
  | _, _, _, _, .eraseScalarSet .. =>
      .error "environment-free validator does not cover removed scalar-byte writes"
  | _, _, _, _, .setTag .. =>
      .error "environment-free validator does not cover constructor-tag writes"
  | _, _, _, _, .increment .. =>
      .error "environment-free validator does not cover increments"
  | _, _, _, _, .decrement .. =>
      .error "environment-free validator does not cover decrements"
  | _, _, _, _, .delete .. =>
      .error "environment-free validator does not cover direct deletion"

/-- Validate and return resources for the checked eliminated-join fragment. -/
def checkResources
    (primitives : Primitives)
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    (trace : DeadCodeTrace start source finish target) :
    Except String (DeadCodeTrace.Resources primitives trace) := do
  let certificate ← check trace
  return certificate.resources

end DeadCodeTrace.EnvFreeCertificate

/--
Proof-producing coverage of the dead-local trace fragment whose lets are
state-neutral.

The certificate is indexed by the liveness trace. It cannot
be reused for a different transformed program.
-/
inductive DeadCodeTrace.StateNeutralCertificate :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      (trace : DeadCodeTrace start source finish target) → Type where
  | «return» :
      DeadCodeTrace.StateNeutralCertificate
        (DeadCodeTrace.return
          (start := start) (fvarId := fvarId))
  | unreachable :
      DeadCodeTrace.StateNeutralCertificate
        (DeadCodeTrace.unreachable
          (start := start) (type := type))
  | keepLet
      {start afterNext : UsedLocalDecls}
      {decl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hkeep :
        afterNext.contains decl.fvarId = true ∨
          deadLetValueSafeToElim decl.value = false}
      (hnext :
        DeadCodeTrace.StateNeutralCertificate nextTrace)
      (hneutral : LetValue.StateNeutral decl.value) :
      DeadCodeTrace.StateNeutralCertificate
        (DeadCodeTrace.keepLet nextTrace hkeep)
  | eraseLet
      {start afterNext : UsedLocalDecls}
      {decl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hunused : afterNext.contains decl.fvarId = false}
      {hsafe : deadLetValueSafeToElim decl.value = true}
      (hnext :
        DeadCodeTrace.StateNeutralCertificate nextTrace)
      (hneutral : LetValue.StateNeutral decl.value) :
      DeadCodeTrace.StateNeutralCertificate
        (DeadCodeTrace.eraseLet nextTrace hunused hsafe)

namespace DeadCodeTrace.StateNeutralCertificate

/--
Proof-producing validator for the state-neutral trace fragment.

Every successful result is indexed by the liveness trace.
Unsupported control flow and heap effects reject without producing a
certificate.
-/
def check :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      (trace : DeadCodeTrace start source finish target) →
        Except String (DeadCodeTrace.StateNeutralCertificate trace)
  | _, _, _, _, .return =>
      .ok .return
  | _, _, _, _, .unreachable =>
      .ok .unreachable
  | _, _, _, _, .keepLet hnext _hkeep => do
      let next ← check hnext
      let ⟨hneutral⟩ ← LetValue.checkStateNeutral _
      return .keepLet next hneutral
  | _, _, _, _, .eraseLet hnext _hunused _hsafe => do
      let next ← check hnext
      let ⟨hneutral⟩ ← LetValue.checkStateNeutral _
      return .eraseLet next hneutral
  | _, _, _, _, .keepJoin .. =>
      .error "state-neutral validator does not cover retained joins"
  | _, _, _, _, .eraseJoin .. =>
      .error "state-neutral validator does not cover eliminated joins"
  | _, _, _, _, .jump =>
      .error "state-neutral validator does not cover jumps"
  | _, _, _, _, .cases .. =>
      .error "state-neutral validator does not cover cases"
  | _, _, _, _, .keepObjectSet .. =>
      .error "state-neutral validator does not cover object-field writes"
  | _, _, _, _, .eraseObjectSet .. =>
      .error "state-neutral validator does not cover removed object-field writes"
  | _, _, _, _, .keepUSizeSet .. =>
      .error "state-neutral validator does not cover machine-word writes"
  | _, _, _, _, .eraseUSizeSet .. =>
      .error "state-neutral validator does not cover removed machine-word writes"
  | _, _, _, _, .keepScalarSet .. =>
      .error "state-neutral validator does not cover scalar-byte writes"
  | _, _, _, _, .eraseScalarSet .. =>
      .error "state-neutral validator does not cover removed scalar-byte writes"
  | _, _, _, _, .setTag .. =>
      .error "state-neutral validator does not cover constructor-tag writes"
  | _, _, _, _, .increment .. =>
      .error "state-neutral validator does not cover increments"
  | _, _, _, _, .decrement .. =>
      .error "state-neutral validator does not cover decrements"
  | _, _, _, _, .delete .. =>
      .error "state-neutral validator does not cover direct deletion"

/-- Interpret a state-neutral trace certificate as observational semantics. -/
theorem observation
    (primitives : Primitives) :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      {trace : DeadCodeTrace start source finish target} →
      DeadCodeTrace.StateNeutralCertificate trace →
        DeadCodeTrace.Observation primitives trace
  | _, _, _, _, _, .return =>
      DeadCodeTrace.Observation.return
  | _, _, _, _, _, .unreachable =>
      DeadCodeTrace.Observation.unreachable
  | _, _, _, _, _, .keepLet hnext hneutral =>
      DeadCodeTrace.Observation.keepLetStateNeutral
        (observation primitives hnext) _ hneutral
  | _, _, _, _, _, .eraseLet hnext hneutral =>
      DeadCodeTrace.Observation.eraseLetStateNeutral
        (observation primitives hnext) _ _ hneutral

end DeadCodeTrace.StateNeutralCertificate

/--
Proof-producing coverage of the dead-local trace fragment whose eliminated
lets are state-neutral and whose retained heap effects have concrete
observation theorems.

Removed heap writes, joins, jumps, and cases remain outside this certificate.
Reference-count and direct-deletion nodes require the named primitive
observation laws when the certificate is interpreted.
-/
inductive DeadCodeTrace.ObservedCertificate :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      (trace : DeadCodeTrace start source finish target) → Type where
  | «return» :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.return
          (start := start) (fvarId := fvarId))
  | unreachable :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.unreachable
          (start := start) (type := type))
  | keepLet
      {start afterNext : UsedLocalDecls}
      {decl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hkeep :
        afterNext.contains decl.fvarId = true ∨
          deadLetValueSafeToElim decl.value = false}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace)
      (hneutral : LetValue.StateNeutral decl.value) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.keepLet nextTrace hkeep)
  | eraseLet
      {start afterNext : UsedLocalDecls}
      {decl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hunused : afterNext.contains decl.fvarId = false}
      {hsafe : deadLetValueSafeToElim decl.value = true}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace)
      (hneutral : LetValue.StateNeutral decl.value) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.eraseLet nextTrace hunused hsafe)
  | keepObjectSet
      {start afterNext : UsedLocalDecls}
      {sourceNext targetNext : Code .impure}
      {objectId : FVarId} {index : Nat} {value : Arg .impure}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hlive : afterNext.contains objectId = true}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.keepObjectSet
          (objectId := objectId) (index := index) (value := value)
          nextTrace hlive)
  | keepUSizeSet
      {start afterNext : UsedLocalDecls}
      {sourceNext targetNext : Code .impure}
      {objectId valueId : FVarId} {index : Nat}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hlive : afterNext.contains objectId = true}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.keepUSizeSet
          (objectId := objectId) (index := index) (valueId := valueId)
          nextTrace hlive)
  | keepScalarSet
      {start afterNext : UsedLocalDecls}
      {sourceNext targetNext : Code .impure}
      {objectId valueId : FVarId}
      {index offset : Nat} {type : Expr}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      {hlive : afterNext.contains objectId = true}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.keepScalarSet
          (objectId := objectId) (index := index) (offset := offset)
          (valueId := valueId) (type := type) nextTrace hlive)
  | setTag
      {start afterNext : UsedLocalDecls}
      {sourceNext targetNext : Code .impure}
      {objectId : FVarId} {tag : Nat}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.setTag
          (objectId := objectId) (tag := tag) nextTrace)
  | increment
      {start afterNext : UsedLocalDecls}
      {sourceNext targetNext : Code .impure}
      {objectId : FVarId} {count : Nat}
      {check persistent : Bool}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.increment
          (objectId := objectId) (count := count)
          (check := check) (persistent := persistent) nextTrace)
  | decrement
      {start afterNext : UsedLocalDecls}
      {sourceNext targetNext : Code .impure}
      {objectId : FVarId} {count : Nat}
      {check persistent : Bool} {objects : Option Nat}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.decrement
          (objectId := objectId) (count := count)
          (check := check) (persistent := persistent)
          (objects := objects) nextTrace)
  | delete
      {start afterNext : UsedLocalDecls}
      {sourceNext targetNext : Code .impure}
      {objectId : FVarId}
      {nextTrace :
        DeadCodeTrace start sourceNext afterNext targetNext}
      (hnext : DeadCodeTrace.ObservedCertificate nextTrace) :
      DeadCodeTrace.ObservedCertificate
        (DeadCodeTrace.delete
          (objectId := objectId) nextTrace)

namespace DeadCodeTrace.ObservedCertificate

/--
Proof-producing validator for the currently checked observational trace
fragment.
-/
def check :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      (trace : DeadCodeTrace start source finish target) →
        Except String (DeadCodeTrace.ObservedCertificate trace)
  | _, _, _, _, .return =>
      .ok .return
  | _, _, _, _, .unreachable =>
      .ok .unreachable
  | _, _, _, _, .keepLet hnext _hkeep => do
      let next ← check hnext
      let ⟨hneutral⟩ ← LetValue.checkStateNeutral _
      return .keepLet next hneutral
  | _, _, _, _, .eraseLet hnext _hunused _hsafe => do
      let next ← check hnext
      let ⟨hneutral⟩ ← LetValue.checkStateNeutral _
      return .eraseLet next hneutral
  | _, _, _, _, .keepObjectSet hnext _hlive => do
      return .keepObjectSet (← check hnext)
  | _, _, _, _, .keepUSizeSet hnext _hlive => do
      return .keepUSizeSet (← check hnext)
  | _, _, _, _, .keepScalarSet hnext _hlive => do
      return .keepScalarSet (← check hnext)
  | _, _, _, _, .setTag hnext => do
      return .setTag (← check hnext)
  | _, _, _, _, .increment hnext => do
      return .increment (← check hnext)
  | _, _, _, _, .decrement hnext => do
      return .decrement (← check hnext)
  | _, _, _, _, .delete hnext => do
      return .delete (← check hnext)
  | _, _, _, _, .keepJoin .. =>
      .error "observational validator does not cover retained joins"
  | _, _, _, _, .eraseJoin .. =>
      .error "observational validator does not cover eliminated joins"
  | _, _, _, _, .jump =>
      .error "observational validator does not cover jumps"
  | _, _, _, _, .cases .. =>
      .error "observational validator does not cover cases"
  | _, _, _, _, .eraseObjectSet .. =>
      .error "observational validator does not cover removed object-field writes"
  | _, _, _, _, .eraseUSizeSet .. =>
      .error "observational validator does not cover removed machine-word writes"
  | _, _, _, _, .eraseScalarSet .. =>
      .error "observational validator does not cover removed scalar-byte writes"

/--
An observational certificate preserves every ambient local when each
eliminated let binder is excluded from the ambient predicate.
-/
def AmbientFresh
    (ambient : FVarId → Prop) :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      {trace : DeadCodeTrace start source finish target} →
      DeadCodeTrace.ObservedCertificate trace → Prop
  | _, _, _, _, _, .return =>
      True
  | _, _, _, _, _, .unreachable =>
      True
  | _, _, _, _, _, .keepLet hnext _ =>
      AmbientFresh ambient hnext
  | _, _, _, _, _, .eraseLet (decl := decl) hnext _ =>
      AmbientFresh ambient hnext ∧
        ∀ candidateId, ambient candidateId →
          candidateId.name ≠ decl.fvarId.name
  | _, _, _, _, _, .keepObjectSet hnext =>
      AmbientFresh ambient hnext
  | _, _, _, _, _, .keepUSizeSet hnext =>
      AmbientFresh ambient hnext
  | _, _, _, _, _, .keepScalarSet hnext =>
      AmbientFresh ambient hnext
  | _, _, _, _, _, .setTag hnext =>
      AmbientFresh ambient hnext
  | _, _, _, _, _, .increment hnext =>
      AmbientFresh ambient hnext
  | _, _, _, _, _, .decrement hnext =>
      AmbientFresh ambient hnext
  | _, _, _, _, _, .delete hnext =>
      AmbientFresh ambient hnext

/-- The empty ambient predicate is fresh for every observational certificate. -/
theorem ambientFresh_false :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      {trace : DeadCodeTrace start source finish target} →
      (certificate : DeadCodeTrace.ObservedCertificate trace) →
        AmbientFresh (fun _ => False) certificate
  | _, _, _, _, _, .return =>
      trivial
  | _, _, _, _, _, .unreachable =>
      trivial
  | _, _, _, _, _, .keepLet hnext _ =>
      ambientFresh_false hnext
  | _, _, _, _, _, .eraseLet hnext _ =>
      ⟨ambientFresh_false hnext, by
        intro _ hfalse
        contradiction⟩
  | _, _, _, _, _, .keepObjectSet hnext =>
      ambientFresh_false hnext
  | _, _, _, _, _, .keepUSizeSet hnext =>
      ambientFresh_false hnext
  | _, _, _, _, _, .keepScalarSet hnext =>
      ambientFresh_false hnext
  | _, _, _, _, _, .setTag hnext =>
      ambientFresh_false hnext
  | _, _, _, _, _, .increment hnext =>
      ambientFresh_false hnext
  | _, _, _, _, _, .decrement hnext =>
      ambientFresh_false hnext
  | _, _, _, _, _, .delete hnext =>
      ambientFresh_false hnext

/--
Readiness proves ambient freshness whenever every protected name
is already recorded by the current lexical scope.
-/
theorem ambientFresh_of_codeReady
    (ambient : FVarId → Prop) :
    {globals : GlobalInfo} →
      {limits : RuntimeLimits} →
      {scope : Scope} →
      {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      {trace : DeadCodeTrace start source finish target} →
      (certificate : DeadCodeTrace.ObservedCertificate trace) →
      CodeReady globals limits scope source →
      (∀ fvarId, ambient fvarId → scope.used fvarId) →
        AmbientFresh ambient certificate
  | _, _, _, _, _, _, _, _, .return, _, _ =>
      trivial
  | _, _, _, _, _, _, _, _, .unreachable, _, _ =>
      trivial
  | _, _, _, _, _, _, _, _, .keepLet hnext _, hready, hambient => by
      cases hready with
      | letDecl _ _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady
              (fun fvarId hfvarId => Or.inr (hambient fvarId hfvarId))
  | _, _, _, _, _, _, _, _, .eraseLet hnext _, hready, hambient => by
      cases hready with
      | letDecl _ hfresh hnextReady =>
          exact
            ⟨ambientFresh_of_codeReady ambient hnext hnextReady
                (fun fvarId hfvarId => Or.inr (hambient fvarId hfvarId)),
              fun candidateId hcandidate =>
                hfresh.name_ne (hambient candidateId hcandidate)⟩
  | _, _, _, _, _, _, _, _, .keepObjectSet hnext, hready, hambient => by
      cases hready with
      | objectSet _ _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady hambient
  | _, _, _, _, _, _, _, _, .keepUSizeSet hnext, hready, hambient => by
      cases hready with
      | usizeSet _ _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady hambient
  | _, _, _, _, _, _, _, _, .keepScalarSet hnext, hready, hambient => by
      cases hready with
      | scalarSet _ _ _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady hambient
  | _, _, _, _, _, _, _, _, .setTag hnext, hready, hambient => by
      cases hready with
      | setTag _ _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady hambient
  | _, _, _, _, _, _, _, _, .increment hnext, hready, hambient => by
      cases hready with
      | increment _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady hambient
  | _, _, _, _, _, _, _, _, .decrement hnext, hready, hambient => by
      cases hready with
      | decrement _ _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady hambient
  | _, _, _, _, _, _, _, _, .delete hnext, hready, hambient => by
      cases hready with
      | delete _ hnextReady =>
          exact
            ambientFresh_of_codeReady ambient hnext hnextReady hambient

/--
Interpret a checked local-effect certificate while preserving every ambient
local excluded from its eliminated binders.
-/
theorem protectedObservation
    (primitives : Primitives)
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    (ambient : FVarId → Prop) :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      {trace : DeadCodeTrace start source finish target} →
      (certificate : DeadCodeTrace.ObservedCertificate trace) →
      AmbientFresh ambient certificate →
        DeadCodeTrace.ProtectedObservation primitives ambient trace
  | _, _, _, _, _, .return, _ =>
      DeadCodeTrace.ProtectedObservation.return
  | _, _, _, _, _, .unreachable, _ =>
      DeadCodeTrace.ProtectedObservation.unreachable
  | _, _, _, _, _, .keepLet hnext hneutral, hfresh =>
      DeadCodeTrace.ProtectedObservation.keepLetStateNeutral
        (protectedObservation primitives hlaws ambient hnext hfresh)
        _ hneutral
  | _, _, _, _, _, .eraseLet hnext hneutral, hfresh =>
      DeadCodeTrace.ProtectedObservation.eraseLetStateNeutral
        (protectedObservation primitives hlaws ambient hnext hfresh.1)
        _ _ hneutral hfresh.2
  | _, _, _, _, _, .keepObjectSet hnext, hfresh =>
      DeadCodeTrace.ProtectedObservation.keepObjectSet
        (protectedObservation primitives hlaws ambient hnext hfresh) _
  | _, _, _, _, _, .keepUSizeSet hnext, hfresh =>
      DeadCodeTrace.ProtectedObservation.keepUSizeSet
        (protectedObservation primitives hlaws ambient hnext hfresh) _
  | _, _, _, _, _, .keepScalarSet hnext, hfresh =>
      DeadCodeTrace.ProtectedObservation.keepScalarSet
        (protectedObservation primitives hlaws ambient hnext hfresh) _
  | _, _, _, _, _, .setTag hnext, hfresh =>
      DeadCodeTrace.ProtectedObservation.setTag
        (protectedObservation primitives hlaws ambient hnext hfresh)
  | _, _, _, _, _, .increment hnext, hfresh =>
      DeadCodeTrace.ProtectedObservation.increment
        (protectedObservation primitives hlaws ambient hnext hfresh)
  | _, _, _, _, _, .decrement hnext, hfresh =>
      DeadCodeTrace.ProtectedObservation.decrement hlaws
        (protectedObservation primitives hlaws ambient hnext hfresh)
  | _, _, _, _, _, .delete hnext, hfresh =>
      DeadCodeTrace.ProtectedObservation.delete hlaws
        (protectedObservation primitives hlaws ambient hnext hfresh)

/-- Interpret a checked observational certificate as trace semantics. -/
theorem observation
    (primitives : Primitives)
    (hlaws : Primitives.ReferenceEffectObservation primitives) :
    {start finish : UsedLocalDecls} →
      {source target : Code .impure} →
      {trace : DeadCodeTrace start source finish target} →
      DeadCodeTrace.ObservedCertificate trace →
        DeadCodeTrace.Observation primitives trace
  | _, _, _, _, _, .return =>
      DeadCodeTrace.Observation.return
  | _, _, _, _, _, .unreachable =>
      DeadCodeTrace.Observation.unreachable
  | _, _, _, _, _, .keepLet hnext hneutral =>
      DeadCodeTrace.Observation.keepLetStateNeutral
        (observation primitives hlaws hnext) _ hneutral
  | _, _, _, _, _, .eraseLet hnext hneutral =>
      DeadCodeTrace.Observation.eraseLetStateNeutral
        (observation primitives hlaws hnext) _ _ hneutral
  | _, _, _, _, _, .keepObjectSet hnext =>
      DeadCodeTrace.Observation.keepObjectSet
        (observation primitives hlaws hnext) _
  | _, _, _, _, _, .keepUSizeSet hnext =>
      DeadCodeTrace.Observation.keepUSizeSet
        (observation primitives hlaws hnext) _
  | _, _, _, _, _, .keepScalarSet hnext =>
      DeadCodeTrace.Observation.keepScalarSet
        (observation primitives hlaws hnext) _
  | _, _, _, _, _, .setTag hnext =>
      DeadCodeTrace.Observation.setTag
        (observation primitives hlaws hnext)
  | _, _, _, _, _, .increment hnext =>
      DeadCodeTrace.Observation.increment
        (observation primitives hlaws hnext)
  | _, _, _, _, _, .decrement hnext =>
      DeadCodeTrace.Observation.decrement hlaws
        (observation primitives hlaws hnext)
  | _, _, _, _, _, .delete hnext =>
      DeadCodeTrace.Observation.delete hlaws
        (observation primitives hlaws hnext)

/-- Convert a checked observational certificate into pass resources. -/
def resources
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    (certificate : DeadCodeTrace.ObservedCertificate trace) :
    DeadCodeTrace.Resources primitives trace :=
  ⟨(observation primitives hlaws certificate).refinement⟩

/-- Validate the checked observational fragment and return pass resources. -/
def checkResources
    (primitives : Primitives)
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    (trace : DeadCodeTrace start source finish target) :
    Except String (DeadCodeTrace.Resources primitives trace) := do
  let certificate ← check trace
  return certificate.resources hlaws

/--
Validate the checked observational fragment using the concrete
reference-count and direct-deletion relations.
-/
def checkConcreteResources
    (primitives : Primitives)
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    (trace : DeadCodeTrace start source finish target) :
    Except String
      (DeadCodeTrace.Resources
        primitives.withConcreteReferenceEffects trace) :=
  checkResources primitives.withConcreteReferenceEffects
    primitives.withConcreteReferenceEffects_observation trace

end DeadCodeTrace.ObservedCertificate

mutual

  /--
  Inspectable protected semantics for the checked dead-local fragment.

  Ordinary straight-line nodes carry exact observational evidence. Eliminated
  joins and case alternatives remain structurally recursive. Retained joins,
  live jumps, and removed field writes are outside this leaf certificate.
  -/
  inductive DeadCodeTrace.ProtectedCertificate
      (ambient : FVarId → Prop) :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (trace : DeadCodeTrace start source finish target) → Type where
    | «return» :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.return
            (start := start) (fvarId := fvarId))
    | unreachable :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.unreachable
            (start := start) (type := type))
    | observed
        {trace : DeadCodeTrace start source finish target}
        (certificate : DeadCodeTrace.ObservedCertificate trace)
        (fresh :
          DeadCodeTrace.ObservedCertificate.AmbientFresh
            ambient certificate) :
        DeadCodeTrace.ProtectedCertificate ambient trace
    | keepLet
        {decl : LetDecl .impure}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hkeep :
          afterNext.contains decl.fvarId = true ∨
            deadLetValueSafeToElim decl.value = false}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace)
        (neutral : LetValue.StateNeutral decl.value) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.keepLet nextTrace hkeep)
    | eraseLet
        {decl : LetDecl .impure}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hunused : afterNext.contains decl.fvarId = false}
        {hsafe : deadLetValueSafeToElim decl.value = true}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace)
        (neutral : LetValue.StateNeutral decl.value)
        (fresh :
          ∀ candidateId, ambient candidateId →
            candidateId.name ≠ decl.fvarId.name) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.eraseLet nextTrace hunused hsafe)
    | keepObjectSet
        {objectId : FVarId} {index : Nat} {value : Arg .impure}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive : afterNext.contains objectId = true}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.keepObjectSet
            (objectId := objectId) (index := index) (value := value)
            nextTrace hlive)
    | keepUSizeSet
        {objectId valueId : FVarId} {index : Nat}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive : afterNext.contains objectId = true}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.keepUSizeSet
            (objectId := objectId) (index := index) (valueId := valueId)
            nextTrace hlive)
    | keepScalarSet
        {objectId valueId : FVarId}
        {index offset : Nat} {type : Expr}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive : afterNext.contains objectId = true}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.keepScalarSet
            (objectId := objectId) (index := index) (offset := offset)
            (valueId := valueId) (type := type) nextTrace hlive)
    | setTag
        {objectId : FVarId} {tag : Nat}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.setTag
            (objectId := objectId) (tag := tag) nextTrace)
    | increment
        {objectId : FVarId} {count : Nat}
        {check persistent : Bool}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.increment
            (objectId := objectId) (count := count)
            (check := check) (persistent := persistent) nextTrace)
    | decrement
        {objectId : FVarId} {count : Nat}
        {check persistent : Bool} {objects : Option Nat}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.decrement
            (objectId := objectId) (count := count)
            (check := check) (persistent := persistent)
            (objects := objects) nextTrace)
    | delete
        {objectId : FVarId}
        {nextTrace :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.delete
            (objectId := objectId) nextTrace)
    | eraseJoin
        {decl : FunDecl .impure}
        {nextTrace :
          DeadCodeTrace start sourceNext finish targetNext}
        {hdead : finish.contains decl.fvarId = false}
        (next : DeadCodeTrace.ProtectedCertificate ambient nextTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.eraseJoin nextTrace hdead)
    | cases
        {altsTrace :
          DeadAltsTrace start sourceAlts afterAlts targetAlts}
        (alts : DeadAltsTrace.ProtectedCertificate ambient altsTrace) :
        DeadCodeTrace.ProtectedCertificate ambient
          (DeadCodeTrace.cases
            (typeName := typeName) (resultType := resultType)
            (discr := discr) altsTrace)

  /-- Protected semantics for one case alternative. -/
  inductive DeadAltTrace.ProtectedCertificate
      (ambient : FVarId → Prop) :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (trace : DeadAltTrace start source finish target) → Type where
    | constructor
        {codeTrace :
          DeadCodeTrace start sourceCode finish targetCode}
        (code :
          DeadCodeTrace.ProtectedCertificate ambient codeTrace) :
        DeadAltTrace.ProtectedCertificate ambient
          (DeadAltTrace.constructor (info := info) codeTrace)
    | default
        {codeTrace :
          DeadCodeTrace start sourceCode finish targetCode}
        (code :
          DeadCodeTrace.ProtectedCertificate ambient codeTrace) :
        DeadAltTrace.ProtectedCertificate ambient
          (DeadAltTrace.default codeTrace)

  /-- Protected semantics for a case-alternative list. -/
  inductive DeadAltsTrace.ProtectedCertificate
      (ambient : FVarId → Prop) :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (trace : DeadAltsTrace start source finish target) → Type where
    | nil :
        DeadAltsTrace.ProtectedCertificate ambient
          (DeadAltsTrace.nil (start := start))
    | cons
        {headTrace :
          DeadAltTrace start sourceHead middle targetHead}
        {tailTrace :
          DeadAltsTrace middle sourceTail finish targetTail}
        (head :
          DeadAltTrace.ProtectedCertificate ambient headTrace)
        (tail :
          DeadAltsTrace.ProtectedCertificate ambient tailTrace) :
        DeadAltsTrace.ProtectedCertificate ambient
          (DeadAltsTrace.cons headTrace tailTrace)

end

mutual

  /--
  Interpret an inspectable protected certificate as strong environment-aware
  dead-local semantics.
  -/
  def DeadCodeTrace.ProtectedCertificate.observationLift
      (primitives : Primitives)
      (hlaws : Primitives.ReferenceEffectObservation primitives) :
      {ambient : FVarId → Prop} →
        {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        {trace : DeadCodeTrace start source finish target} →
        DeadCodeTrace.ProtectedCertificate ambient trace →
          PLift
            (DeadCodeTrace.ProtectedObservation primitives ambient trace)
    | _, _, _, _, _, _, .return =>
        ⟨DeadCodeTrace.ProtectedObservation.return⟩
    | _, _, _, _, _, _, .unreachable =>
        ⟨DeadCodeTrace.ProtectedObservation.unreachable⟩
    | _, _, _, _, _, _, .observed certificate fresh =>
        ⟨DeadCodeTrace.ObservedCertificate.protectedObservation
          primitives hlaws _ certificate fresh⟩
    | _, _, _, _, _, _, .keepLet next neutral =>
        ⟨DeadCodeTrace.ProtectedObservation.keepLetStateNeutral
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down _ neutral⟩
    | _, _, _, _, _, _, .eraseLet next neutral fresh =>
        ⟨DeadCodeTrace.ProtectedObservation.eraseLetStateNeutral
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down _ _ neutral fresh⟩
    | _, _, _, _, _, _, .keepObjectSet next =>
        ⟨DeadCodeTrace.ProtectedObservation.keepObjectSet
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down _⟩
    | _, _, _, _, _, _, .keepUSizeSet next =>
        ⟨DeadCodeTrace.ProtectedObservation.keepUSizeSet
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down _⟩
    | _, _, _, _, _, _, .keepScalarSet next =>
        ⟨DeadCodeTrace.ProtectedObservation.keepScalarSet
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down _⟩
    | _, _, _, _, _, _, .setTag next =>
        ⟨DeadCodeTrace.ProtectedObservation.setTag
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down⟩
    | _, _, _, _, _, _, .increment next =>
        ⟨DeadCodeTrace.ProtectedObservation.increment
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down⟩
    | _, _, _, _, _, _, .decrement next =>
        ⟨DeadCodeTrace.ProtectedObservation.decrement hlaws
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down⟩
    | _, _, _, _, _, _, .delete next =>
        ⟨DeadCodeTrace.ProtectedObservation.delete hlaws
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down⟩
    | _, _, _, _, _, _, .eraseJoin next =>
        ⟨DeadCodeTrace.ProtectedObservation.eraseJoin
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws next).down _⟩
    | _, _, _, _, _, _, .cases alts =>
        ⟨DeadCodeTrace.ProtectedObservation.cases
          (DeadAltsTrace.ProtectedCertificate.resources
            primitives hlaws alts)⟩

  /-- Interpret one protected alternative certificate. -/
  def DeadAltTrace.ProtectedCertificate.resource
      (primitives : Primitives)
      (hlaws : Primitives.ReferenceEffectObservation primitives) :
      {ambient : FVarId → Prop} →
        {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        {trace : DeadAltTrace start source finish target} →
        DeadAltTrace.ProtectedCertificate ambient trace →
          DeadAltTrace.ProtectedResources primitives ambient trace
    | _, _, _, _, _, _, .constructor code =>
        .constructor
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws code).down
    | _, _, _, _, _, _, .default code =>
        .default
          (DeadCodeTrace.ProtectedCertificate.observationLift
            primitives hlaws code).down

  /-- Interpret a protected alternative-list certificate pointwise. -/
  def DeadAltsTrace.ProtectedCertificate.resources
      (primitives : Primitives)
      (hlaws : Primitives.ReferenceEffectObservation primitives) :
      {ambient : FVarId → Prop} →
        {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        {trace : DeadAltsTrace start source finish target} →
        DeadAltsTrace.ProtectedCertificate ambient trace →
          DeadAltsTrace.ProtectedResources primitives ambient trace
    | _, _, _, _, _, _, .nil =>
        .nil
    | _, _, _, _, _, _, .cons head tail =>
        .cons
          (DeadAltTrace.ProtectedCertificate.resource
            primitives hlaws head)
          (DeadAltsTrace.ProtectedCertificate.resources
            primitives hlaws tail)

end

namespace DeadCodeTrace.ProtectedCertificate

/-- Interpret an inspectable protected certificate as checked semantics. -/
theorem observation
    (primitives : Primitives)
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (certificate : DeadCodeTrace.ProtectedCertificate ambient trace) :
    DeadCodeTrace.ProtectedObservation primitives ambient trace :=
  (observationLift primitives hlaws certificate).down

end DeadCodeTrace.ProtectedCertificate

mutual

  /--
  Validate the protected observational fragment with no captured ambient
  locals.

  Successful validation returns the proof-carrying certificate itself.
  Retained joins, jumps, and removed field writes remain outside this
  certificate.
  -/
  def DeadCodeTrace.ProtectedCertificate.checkFalse :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (trace : DeadCodeTrace start source finish target) →
          Except String
            (DeadCodeTrace.ProtectedCertificate
              (fun _ => False) trace)
    | _, _, _, _, .return =>
        .ok .return
    | _, _, _, _, .unreachable =>
        .ok .unreachable
    | _, _, _, _, .keepLet hnext _hkeep => do
        let next ←
          DeadCodeTrace.ProtectedCertificate.checkFalse hnext
        let ⟨neutral⟩ ← LetValue.checkStateNeutral _
        return .keepLet next neutral
    | _, _, _, _, .eraseLet hnext _hunused _hsafe => do
        let next ←
          DeadCodeTrace.ProtectedCertificate.checkFalse hnext
        let ⟨neutral⟩ ← LetValue.checkStateNeutral _
        return .eraseLet next neutral
          (fun _ hfalse => False.elim hfalse)
    | _, _, _, _, .keepObjectSet hnext _hlive => do
        return .keepObjectSet
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .keepUSizeSet hnext _hlive => do
        return .keepUSizeSet
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .keepScalarSet hnext _hlive => do
        return .keepScalarSet
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .setTag hnext => do
        return .setTag
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .increment hnext => do
        return .increment
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .decrement hnext => do
        return .decrement
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .delete hnext => do
        return .delete
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .eraseJoin hnext _hdead => do
        return .eraseJoin
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hnext)
    | _, _, _, _, .cases halts => do
        return .cases
          (← DeadAltsTrace.ProtectedCertificate.checkFalse halts)
    | _, _, _, _, .keepJoin .. =>
        .error "protected validator does not cover retained joins"
    | _, _, _, _, .jump =>
        .error "protected validator does not cover jumps"
    | _, _, _, _, .eraseObjectSet .. =>
        .error "protected validator does not cover removed object-field writes"
    | _, _, _, _, .eraseUSizeSet .. =>
        .error "protected validator does not cover removed machine-word writes"
    | _, _, _, _, .eraseScalarSet .. =>
        .error "protected validator does not cover removed scalar-byte writes"

  /-- Validate one protected case alternative. -/
  def DeadAltTrace.ProtectedCertificate.checkFalse :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (trace : DeadAltTrace start source finish target) →
          Except String
            (DeadAltTrace.ProtectedCertificate
              (fun _ => False) trace)
    | _, _, _, _, .constructor hcode => do
        return .constructor
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hcode)
    | _, _, _, _, .default hcode => do
        return .default
          (← DeadCodeTrace.ProtectedCertificate.checkFalse hcode)

  /-- Validate a protected case-alternative list. -/
  def DeadAltsTrace.ProtectedCertificate.checkFalse :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (trace : DeadAltsTrace start source finish target) →
          Except String
            (DeadAltsTrace.ProtectedCertificate
              (fun _ => False) trace)
    | _, _, _, _, .nil =>
        .ok .nil
    | _, _, _, _, .cons hhead htail => do
        return .cons
          (← DeadAltTrace.ProtectedCertificate.checkFalse hhead)
          (← DeadAltsTrace.ProtectedCertificate.checkFalse htail)

end

mutual

  /--
  Validate semantic resources beyond the purely observational fragment.

  Retained instructions compose their continuation resources directly, so an
  identity jump may occur beneath any retained straight-line prefix. Erased lets
  and erased object-field, machine-word and scalar-byte writes use the stronger
  observational validator (`DeadCodeTrace.ObservedCertificate.checkConcreteResources`),
  an erased join uses `DeadCodeTrace.EnvFreeCertificate.checkResources`, and
  retained joins are rejected.
  -/
  def DeadCodeTrace.checkSemanticResources
      (primitives : Primitives) :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (trace : DeadCodeTrace start source finish target) →
          Except String
            (DeadCodeTrace.Resources
              primitives.withConcreteReferenceEffects trace)
    | _, _, _, _, .return =>
        .ok .reflexive
    | _, _, _, _, .unreachable =>
        .ok .reflexive
    | _, _, _, _, .jump =>
        .ok .reflexive
    | _, _, _, _, .keepLet hnext hkeep => do
        return .keepLet hkeep
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .keepObjectSet hnext hlive => do
        return .keepObjectSet hlive
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .keepUSizeSet hnext hlive => do
        return .keepUSizeSet hlive
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .keepScalarSet hnext hlive => do
        return .keepScalarSet hlive
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .setTag hnext => do
        return .setTag
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .increment hnext => do
        return .increment
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .decrement hnext => do
        return .decrement
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .delete hnext => do
        return .delete
          (← DeadCodeTrace.checkSemanticResources primitives hnext)
    | _, _, _, _, .eraseLet hnext hunused hsafe =>
        DeadCodeTrace.ObservedCertificate.checkConcreteResources
          primitives (.eraseLet hnext hunused hsafe)
    | _, _, _, _, .eraseObjectSet hnext hdead =>
        DeadCodeTrace.ObservedCertificate.checkConcreteResources
          primitives (.eraseObjectSet hnext hdead)
    | _, _, _, _, .eraseUSizeSet hnext hdead =>
        DeadCodeTrace.ObservedCertificate.checkConcreteResources
          primitives (.eraseUSizeSet hnext hdead)
    | _, _, _, _, .eraseScalarSet hnext hdead =>
        DeadCodeTrace.ObservedCertificate.checkConcreteResources
          primitives (.eraseScalarSet hnext hdead)
    | _, _, _, _, .keepJoin .. =>
        .error "semantic validator does not cover retained joins"
    | _, _, _, _, .eraseJoin hnext hdead =>
        DeadCodeTrace.EnvFreeCertificate.checkResources
          primitives.withConcreteReferenceEffects
          (.eraseJoin hnext hdead)
    | _, _, _, _, .cases halts => do
        return .cases
          (← DeadAltsTrace.checkSemanticResources primitives halts)

  /-- Validate the semantic resources of the trace of one case alternative, at the primitives
  `primitives.withConcreteReferenceEffects`, from those of its code (`DeadCodeTrace.checkSemanticResources`). -/
  def DeadAltTrace.checkSemanticResources
      (primitives : Primitives) :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (trace : DeadAltTrace start source finish target) →
          Except String
            (DeadAltTrace.Resources
              primitives.withConcreteReferenceEffects trace)
    | _, _, _, _, .constructor hcode => do
        return .constructor
          (← DeadCodeTrace.checkSemanticResources primitives hcode)
    | _, _, _, _, .default hcode => do
        return .default
          (← DeadCodeTrace.checkSemanticResources primitives hcode)

  /-- Validate the semantic resources of the trace of a case-alternative list, alternative by alternative, failing
  when one of them fails. -/
  def DeadAltsTrace.checkSemanticResources
      (primitives : Primitives) :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (trace : DeadAltsTrace start source finish target) →
          Except String
            (DeadAltsTrace.Resources
              primitives.withConcreteReferenceEffects trace)
    | _, _, _, _, .nil =>
        .ok .nil
    | _, _, _, _, .cons hhead htail => do
        return .cons
          (← DeadAltTrace.checkSemanticResources primitives hhead)
          (← DeadAltsTrace.checkSemanticResources primitives htail)

end

mutual

  /--
  Construct a closed retained-join certificate from readiness and
  an exact liveness trace.

  Recursive syntax nodes retain closed certificates for every child, so
  retained joins are admitted at arbitrary IR depth. Compact
  environment-safe certificates remain the leaf representation.
  -/
  @[no_expose] def DeadCodeTrace.checkClosedCertificate
      (primitives : Primitives)
      (globals : GlobalInfo)
      (limits : RuntimeLimits) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (ready :
          CodeReadyWithJoinNames globals limits scope source) →
        (trace : DeadCodeTrace start source finish target) →
          Except String
            (DeadCodeTrace.ClosedCertificate
              primitives globals limits (_scope := scope) trace)
    | _, _, _, _, _, ready, .keepLet hnext _ => do
        let ⟨neutral⟩ ← LetValue.checkStateNeutral _
        return .keepLet ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits ready.letNext hnext)
          neutral
    | _, _, _, _, _, ready, .eraseLet hnext _ _ => do
        let ⟨neutral⟩ ← LetValue.checkStateNeutral _
        return .eraseLet ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits ready.letNext hnext)
          neutral
    | _, _, _, _, _, ready, .keepJoin hnext _ hbody => do
        let next ←
          DeadCodeTrace.checkClosedCertificate
            primitives globals limits ready.joinNext hnext
        let body ←
          DeadCodeTrace.checkClosedCertificate
            primitives globals limits ready.joinBody hbody
        return .keepJoin ready next body
    | _, _, _, _, _, ready, .eraseJoin hnext _ => do
        return .eraseJoin ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits ready.joinNext hnext)
    | _, _, _, _, _, ready, .cases halts => do
        return .cases ready
          (← DeadAltsTrace.checkClosedCertificate
            primitives globals limits
            ready.joinNamesUsed ready.caseAlts halts)
    | _, _, _, _, _, ready, .keepObjectSet hnext _ => do
        return .keepObjectSet ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits (ready.straightNext rfl) hnext)
    | _, _, _, _, _, ready, .keepUSizeSet hnext _ => do
        return .keepUSizeSet ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits (ready.straightNext rfl) hnext)
    | _, _, _, _, _, ready, .keepScalarSet hnext _ => do
        return .keepScalarSet ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits (ready.straightNext rfl) hnext)
    | _, _, _, _, _, ready, .setTag hnext => do
        return .setTag ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits (ready.straightNext rfl) hnext)
    | _, _, _, _, _, ready, .increment hnext => do
        return .increment ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits (ready.straightNext rfl) hnext)
    | _, _, _, _, _, ready, .decrement hnext => do
        return .decrement ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits (ready.straightNext rfl) hnext)
    | _, _, _, _, _, ready, .delete hnext => do
        return .delete ready
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits (ready.straightNext rfl) hnext)
    | _, _, _, _, _, ready, trace => do
        let envSafe ←
          DeadCodeTrace.checkEnvSafeCertificate trace
        return .joinFree ready envSafe

  /-- Construct a closed certificate for one case alternative. -/
  @[no_expose] def DeadAltTrace.checkClosedCertificate
      (primitives : Primitives)
      (globals : GlobalInfo)
      (limits : RuntimeLimits) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (joinNamesUsed : Scope.JoinNamesUsed scope) →
        (ready : AltReady globals limits scope source) →
        (trace : DeadAltTrace start source finish target) →
          Except String
            (DeadAltTrace.ClosedCertificate
              primitives globals limits (_scope := scope) trace)
    | _, _, _, _, _, joinNamesUsed,
        ready, .constructor hcode => do
        return .constructor
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits
            ⟨AltReadyBody.constructorCode ready, joinNamesUsed⟩ hcode)
    | _, _, _, _, _, joinNamesUsed,
        ready, .default hcode => do
        return .default
          (← DeadCodeTrace.checkClosedCertificate
            primitives globals limits
            ⟨AltReadyBody.defaultCode ready, joinNamesUsed⟩ hcode)

  /-- Construct closed certificates for all case alternatives. -/
  @[no_expose] def DeadAltsTrace.checkClosedCertificate
      (primitives : Primitives)
      (globals : GlobalInfo)
      (limits : RuntimeLimits) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (joinNamesUsed : Scope.JoinNamesUsed scope) →
        (ready :
          ∀ alt ∈ source,
            AltReady globals limits scope alt) →
        (trace : DeadAltsTrace start source finish target) →
          Except String
            (DeadAltsTrace.ClosedCertificate
              primitives globals limits (_scope := scope) trace)
    | _, _, _, _, _, _, _, .nil =>
        .ok .nil
    | _, _, _, _, _, joinNamesUsed, ready,
        .cons hhead htail => do
        let head ←
          DeadAltTrace.checkClosedCertificate
            primitives globals limits joinNamesUsed
            (ready _ (by simp)) hhead
        let tail ←
          DeadAltsTrace.checkClosedCertificate
            primitives globals limits joinNamesUsed
            (fun alt hmem => ready alt (by simp [hmem]))
            htail
        return .cons head tail

end

/--
Dependent induction motive for finite execution simulation.

Keeping the execution indices explicit gives Lean's `Exec` recursor a stable
motive while the target trace, certificate, paired environment, and target
state remain universally quantified.
-/
def DeadCodeTrace.ClosedCertificate.FiniteMotive
    (primitives : Primitives)
    (globals : GlobalInfo)
    (limits : RuntimeLimits)
    (ambient : FVarId → Prop)
    (sourceJoins : JoinEnv)
    (left : State)
    (source : Code .impure)
    (leftResult :
      ExecResult (model primitives.withConcreteBoxing))
    (_sourceExec :
      Exec (model primitives.withConcreteBoxing)
        sourceJoins left source leftResult) : Prop :=
  ∀ {scope : Scope}
    {start finish : UsedLocalDecls}
    {target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    {targetJoins : JoinEnv}
    {right : State}
    {observed : UsedLocalDecls},
    (∀ fvarId, UsedLocalDecls.Live observed fvarId →
      UsedLocalDecls.Live start fvarId ∨ ambient fvarId) →
    (certificate :
      DeadCodeTrace.ClosedCertificate primitives globals limits
        (_scope := scope) trace) →
    certificate.AmbientFresh ambient →
    (∀ fvarId, trace.Captured fvarId →
      ambient fvarId) →
    JoinEnv.DeadFreshClosedOnUsedOr
        primitives globals limits observed ambient finish
        sourceJoins targetJoins →
    State.AgreesOnUsedOr finish ambient left right →
    ∃ rightResult,
      Exec (model primitives.withConcreteBoxing)
          targetJoins right target rightResult ∧
        ExecResult.AgreesOnUsedOr primitives observed ambient
          leftResult rightResult

/--
Every finite execution of a closed dead-local trace is simulated by
the transformed code while preserving the exact live-or-captured observation.

Induction is over the source execution derivation. In particular, the body
execution premise of a dynamic jump is structurally smaller, so recursive join
behavior is discharged by the induction hypothesis using the exact body
certificate stored in the paired join environments.
-/
theorem DeadCodeTrace.ClosedCertificate.simulateFinite
    (primitives : Primitives)
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {ambient : FVarId → Prop}
    {source : Code .impure}
    {sourceJoins : JoinEnv}
    {left : State}
    {leftResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (sourceExec :
      Exec (model primitives.withConcreteBoxing)
        sourceJoins left source leftResult) :
    DeadCodeTrace.ClosedCertificate.FiniteMotive
      primitives globals limits ambient
      sourceJoins left source leftResult sourceExec := by
  refine Exec.recOn
    (motive := fun joins state code result exec =>
      DeadCodeTrace.ClosedCertificate.FiniteMotive
        primitives globals limits ambient
        joins state code result exec)
    sourceExec
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro state state' value joins next result decl
      hvalue hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | keepLet nextCertificate neutral =>
            have hrightEval :
                EvalLet (model primitives.withConcreteBoxing)
                  right decl.type decl.value right value :=
              hstates.forgetProtected.evalLet_stateNeutral
                (deadCollectLetValue_live _ decl.value)
                neutral hvalue
            have hstateEq :=
              EvalLet.state_eq_of_stateNeutral neutral hvalue
            subst state'
            have hafter :
                State.AgreesOnUsedOr _ ambient
                  (state.write decl.fvarId value)
                  (right.write decl.fvarId value) :=
              (hstates.monoUsed
                (deadCollectLetValue_extends _ decl.value)).write
                  decl.fvarId value
            obtain ⟨rightResult, htargetNext, hagrees⟩ :=
              hnextIH
                hobserved
                (.joinFree ready.letNext nextCertificate)
                fresh captured
                (hjoins.monoUsed
                  (deadCollectLetValue_extends _ decl.value))
                hafter
            exact
              ⟨rightResult, .letStep hrightEval htargetNext,
                hagrees⟩
        | eraseLet nextCertificate neutral =>
            have hstateEq :=
              EvalLet.state_eq_of_stateNeutral neutral hvalue
            subst state'
            have hafter :
                State.AgreesOnUsedOr _ ambient
                  (state.write decl.fvarId value) right :=
              hstates.writeLeft decl.fvarId value
                (UsedLocalDecls.excludesName_of_not_contains ‹_›)
                fresh.2
            exact
              hnextIH
                hobserved
                (.joinFree ready.letNext nextCertificate)
                fresh.1 captured hjoins hafter
    | keepLet _ nextCertificate neutral =>
        have hrightEval :
            EvalLet (model primitives.withConcreteBoxing)
              right decl.type decl.value right value :=
          hstates.forgetProtected.evalLet_stateNeutral
            (deadCollectLetValue_live _ decl.value)
            neutral hvalue
        have hstateEq :=
          EvalLet.state_eq_of_stateNeutral neutral hvalue
        subst state'
        have hafter :
            State.AgreesOnUsedOr _ ambient
              (state.write decl.fvarId value)
              (right.write decl.fvarId value) :=
          (hstates.monoUsed
            (deadCollectLetValue_extends _ decl.value)).write
              decl.fvarId value
        obtain ⟨rightResult, htargetNext, hagrees⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (deadCollectLetValue_extends _ decl.value))
            hafter
        exact
          ⟨rightResult, .letStep hrightEval htargetNext, hagrees⟩
    | eraseLet _ nextCertificate neutral =>
        have hstateEq :=
          EvalLet.state_eq_of_stateNeutral neutral hvalue
        subst state'
        have hafter :
            State.AgreesOnUsedOr _ ambient
              (state.write decl.fvarId value) right :=
          hstates.writeLeft decl.fvarId value
            (UsedLocalDecls.excludesName_of_not_contains ‹_›)
            fresh.2
        exact
          hnextIH hobserved nextCertificate fresh.1 captured
            hjoins hafter
  · intro state next result joins decl hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | eraseJoin nextCertificate =>
            exact
              hnextIH
                hobserved
                (.joinFree ready.joinNext nextCertificate)
                fresh.1 captured
                (hjoins.insertSourceDead decl ‹_› fresh.2)
                hstates
    | keepJoin _ nextCertificate bodyCertificate =>
        apply
          DeadCodeTrace.simulateFreshClosedJoinOnUsedOr
            primitives (by assumption) (by assumption)
              bodyCertificate fresh.2
              hobserved
              (fun fvarId hlive =>
                captured fvarId (Or.inl hlive))
              (fun fvarId hbodyCaptured =>
                captured fvarId
                  (Or.inr (Or.inr hbodyCaptured)))
              hjoins hstates (.joinPoint hnext)
        intro hnextJoins hnextStates _hnextExec
        exact
          hnextIH hobserved nextCertificate fresh.1
            (fun fvarId hnextCaptured =>
              captured fvarId
                (Or.inr (Or.inl hnextCaptured)))
            hnextJoins hnextStates
    | eraseJoin _ nextCertificate =>
        exact
          hnextIH hobserved nextCertificate fresh.1 captured
            (hjoins.insertSourceDead decl ‹_› fresh.2)
            hstates
  · intro joins decl state values state' result fvarId args
      hjoin hargs hbind hbody hbodyIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      _hobserved certificate fresh _captured hjoins hstates
    cases certificate with
    | joinFree _ envSafe =>
        cases envSafe with
        | jump =>
            have hjoinLive :
                UsedLocalDecls.Live
                  (deadCollectArgs (start.insert fvarId) args)
                  fvarId :=
              deadCollectArgs_extends (start.insert fvarId) args
                fvarId
                (UsedLocalDecls.live_insert_self start fvarId)
            obtain
              ⟨targetDecl, captureScope, bodyStart, bodyFinish,
                bodyTrace, htargetJoin, hdeclTrace,
                hobservedCovered, hfinishProtected,
                hcapturedProtected, hbodyCertificate,
                hbodyFresh⟩ :=
              hjoins.lookup (Or.inl hjoinLive) hjoin
            have htargetArgs :
                EvalArgs (model primitives.withConcreteBoxing)
                  right args.toList values :=
              hstates.forgetProtected.evalArgs
                (deadCollectArgs_live
                  (start.insert fvarId) args)
                hargs
            obtain
              ⟨targetBodyState, htargetBindSource, hbodyAmbient⟩ :=
              State.AgreesOn.bindParams primitives
                hstates.forgetUsed hbind
            have htargetBind :
                bindParams (model primitives.withConcreteBoxing)
                    targetDecl.params.toList values right =
                  some targetBodyState := by
              rw [← hdeclTrace.params_eq]
              exact htargetBindSource
            have hbodyJoins :
                JoinEnv.DeadFreshClosedOnUsedOr
                  primitives globals limits observed ambient bodyFinish
                  joins targetJoins :=
              hjoins.mono <| by
                intro candidateId hselected
                exact hselected.elim
                  (fun hlive =>
                    Or.inr
                      (hfinishProtected candidateId hlive))
                  Or.inr
            have hbodyStates :
                State.AgreesOnUsedOr bodyFinish ambient
                  state' targetBodyState :=
              State.AgreesOnUsedOr.ofAmbient
                hbodyAmbient hfinishProtected
            obtain
              ⟨rightResult, htargetBody, hresults⟩ :=
              hbodyIH
                hobservedCovered hbodyCertificate hbodyFresh
                hcapturedProtected hbodyJoins hbodyStates
            exact
              ⟨rightResult,
                .jump htargetJoin htargetArgs htargetBind htargetBody,
                hresults⟩
  · intro state discrValue tag body joins result casesCode
      hdiscr htag hselect hbody hbodyIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | @cases _ _ afterAlts _ _ _ discr _ altsCertificate =>
            have hdiscrLive :
                UsedLocalDecls.Live (afterAlts.insert discr) discr :=
              UsedLocalDecls.live_insert_self afterAlts discr
            have hrightDiscr :
                right.read discr = some discrValue :=
              (hstates.read_eq discr
                (Or.inl hdiscrLive)).symm.trans hdiscr
            have hrightTag :
                (model primitives.withConcreteBoxing).tag
                    discrValue right =
                  some tag := by
              exact (Value.readTag?_congr (hstates.caseTag?_eq discrValue) _).symm.trans htag
            obtain
              ⟨bodyStart, bodyFinish, targetBody, bodyTrace,
                bodyEnvSafe, htargetSelect, hbodyFresh,
                hstart, hfinish, hbodyCaptured⟩ :=
              altsCertificate.selectAlt?_some fresh hselect
            have hfinishToCase :
                UsedLocalDecls.Extends
                  bodyFinish (afterAlts.insert discr) :=
              hfinish.trans
                (UsedLocalDecls.insert_extends afterAlts discr)
            obtain
              ⟨rightResult, htargetBody, hresults⟩ :=
              hbodyIH
                (fun fvarId hlive =>
                  (hobserved fvarId hlive).elim
                    (fun hstartLive =>
                      Or.inl (hstart fvarId hstartLive))
                    Or.inr)
                (.joinFree
                  (ready.caseBody hselect)
                  bodyEnvSafe)
                hbodyFresh
                (fun fvarId hbodyCapture =>
                  captured fvarId
                    (hbodyCaptured fvarId hbodyCapture))
                (hjoins.monoUsed hfinishToCase)
                (hstates.monoUsed hfinishToCase)
            exact
              ⟨rightResult,
                .cases hrightDiscr hrightTag
                  htargetSelect htargetBody,
                hresults⟩
    | @cases _ _ afterAlts _ _ _ discr _ _ _ altsCertificate =>
        have hdiscrLive :
            UsedLocalDecls.Live (afterAlts.insert discr) discr :=
          UsedLocalDecls.live_insert_self afterAlts discr
        have hrightDiscr :
            right.read discr = some discrValue :=
          (hstates.read_eq discr
            (Or.inl hdiscrLive)).symm.trans hdiscr
        have hrightTag :
            (model primitives.withConcreteBoxing).tag
                discrValue right =
              some tag := by
          exact (Value.readTag?_congr (hstates.caseTag?_eq discrValue) _).symm.trans htag
        obtain
          ⟨bodyStart, bodyFinish, targetBody, bodyTrace,
            bodyCertificate, htargetSelect, hbodyFresh,
            hstart, hfinish, hbodyCaptured⟩ :=
          altsCertificate.selectAlt?_some fresh hselect
        have hfinishToCase :
            UsedLocalDecls.Extends
              bodyFinish (afterAlts.insert discr) :=
          hfinish.trans
            (UsedLocalDecls.insert_extends afterAlts discr)
        obtain
          ⟨rightResult, htargetBody, hresults⟩ :=
          hbodyIH
            (fun fvarId hlive =>
              (hobserved fvarId hlive).elim
                (fun hstartLive =>
                  Or.inl (hstart fvarId hstartLive))
                Or.inr)
            bodyCertificate hbodyFresh
            (fun fvarId hbodyCapture =>
              captured fvarId
                (hbodyCaptured fvarId hbodyCapture))
            (hjoins.monoUsed hfinishToCase)
            (hstates.monoUsed hfinishToCase)
        exact
          ⟨rightResult,
            .cases hrightDiscr hrightTag
              htargetSelect htargetBody,
            hresults⟩
  · intro state fvarId value joins hvalue
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate _fresh _captured _hjoins hstates
    cases certificate with
    | joinFree _ envSafe =>
        cases envSafe with
        | «return» =>
            have hrightValue :
                right.read fvarId = some value :=
              (hstates.read_eq fvarId
                (Or.inl
                  (UsedLocalDecls.live_insert_self start fvarId))).symm.trans
                hvalue
            exact
              ⟨.returned value right, .return hrightValue,
                (ExecResult.AgreesOnUsedOr.returned
                  (hstates.monoUsed
                    (UsedLocalDecls.insert_extends start fvarId))).monoCovered
                      hobserved⟩
  · intro joins state type
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate _fresh _captured _hjoins hstates
    cases certificate with
    | joinFree _ envSafe =>
        cases envSafe with
        | unreachable =>
            exact
              ⟨.unreachable right, .unreachable,
                (ExecResult.AgreesOnUsedOr.unreachable hstates).monoCovered
                  hobserved⟩
  · intro state objectId object value fieldValue index state'
      joins next result hobject hvalue hset hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | keepObjectSet nextEnvSafe =>
            have hobjectLive :=
              deadCollectArg_extends _ value objectId ‹_›
            have hrightObject :
                right.read objectId = some object :=
              (hstates.read_eq objectId
                (Or.inl hobjectLive)).symm.trans hobject
            have hrightValue :
                EvalArg (model primitives.withConcreteBoxing)
                  right value fieldValue :=
              hstates.forgetProtected.evalArg
                (deadCollectArg_live _ value) hvalue
            obtain ⟨right', hrightSet, hafterSet⟩ :=
              hstates.objectSet hset
            have hafterFull :
                State.AgreesOnUsedOr
                  (deadCollectArg _ value) ambient state' right' :=
              hafterSet
            have hafter :
                State.AgreesOnUsedOr _ ambient state' right' :=
              hafterFull.monoUsed
                (deadCollectArg_extends _ value)
            obtain
              ⟨rightResult, htargetNext, hresults⟩ :=
              hnextIH hobserved
                (.joinFree (ready.straightNext rfl) nextEnvSafe)
                fresh captured
                (hjoins.monoUsed
                  (deadCollectArg_extends _ value))
                hafter
            exact
              ⟨rightResult,
                .objectSet hrightObject hrightValue
                  hrightSet htargetNext,
                hresults⟩
    | keepObjectSet _ nextCertificate =>
        have hobjectLive :=
          deadCollectArg_extends _ value objectId ‹_›
        have hrightObject :
            right.read objectId = some object :=
          (hstates.read_eq objectId
            (Or.inl hobjectLive)).symm.trans hobject
        have hrightValue :
            EvalArg (model primitives.withConcreteBoxing)
              right value fieldValue :=
          hstates.forgetProtected.evalArg
            (deadCollectArg_live _ value) hvalue
        obtain ⟨right', hrightSet, hafterSet⟩ :=
          hstates.objectSet hset
        have hafterFull :
            State.AgreesOnUsedOr
              (deadCollectArg _ value) ambient state' right' :=
          hafterSet
        have hafter :
            State.AgreesOnUsedOr _ ambient state' right' :=
          hafterFull.monoUsed
            (deadCollectArg_extends _ value)
        obtain
          ⟨rightResult, htargetNext, hresults⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (deadCollectArg_extends _ value))
            hafter
        exact
          ⟨rightResult,
            .objectSet hrightObject hrightValue
              hrightSet htargetNext,
            hresults⟩
  · intro state objectId object valueId fieldValue index state'
      joins next result hobject hvalue hset hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | keepUSizeSet nextEnvSafe =>
            have hobjectLive :=
              UsedLocalDecls.live_insert_of_live
                (insertedId := valueId) (liveId := objectId) ‹_›
            have hrightObject :
                right.read objectId = some object :=
              (hstates.read_eq objectId
                (Or.inl hobjectLive)).symm.trans hobject
            have hrightValue :
                right.read valueId = some fieldValue :=
              (hstates.read_eq valueId
                (Or.inl
                  (UsedLocalDecls.live_insert_self _ valueId))).symm.trans
                    hvalue
            obtain ⟨right', hrightSet, hafterSet⟩ :=
              hstates.usizeSet hset
            have hafter :
                State.AgreesOnUsedOr _ ambient state' right' :=
              State.AgreesOnUsedOr.monoUsed hafterSet
                (UsedLocalDecls.insert_extends _ valueId)
            obtain
              ⟨rightResult, htargetNext, hresults⟩ :=
              hnextIH hobserved
                (.joinFree (ready.straightNext rfl) nextEnvSafe)
                fresh captured
                (hjoins.monoUsed
                  (UsedLocalDecls.insert_extends _ valueId))
                hafter
            exact
              ⟨rightResult,
                .usizeSet hrightObject hrightValue
                  hrightSet htargetNext,
                hresults⟩
    | keepUSizeSet _ nextCertificate =>
        have hobjectLive :=
          UsedLocalDecls.live_insert_of_live
            (insertedId := valueId) (liveId := objectId) ‹_›
        have hrightObject :
            right.read objectId = some object :=
          (hstates.read_eq objectId
            (Or.inl hobjectLive)).symm.trans hobject
        have hrightValue :
            right.read valueId = some fieldValue :=
          (hstates.read_eq valueId
            (Or.inl
              (UsedLocalDecls.live_insert_self _ valueId))).symm.trans
                hvalue
        obtain ⟨right', hrightSet, hafterSet⟩ :=
          hstates.usizeSet hset
        have hafter :
            State.AgreesOnUsedOr _ ambient state' right' :=
          State.AgreesOnUsedOr.monoUsed hafterSet
            (UsedLocalDecls.insert_extends _ valueId)
        obtain
          ⟨rightResult, htargetNext, hresults⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (UsedLocalDecls.insert_extends _ valueId))
            hafter
        exact
          ⟨rightResult,
            .usizeSet hrightObject hrightValue
              hrightSet htargetNext,
            hresults⟩
  · intro state objectId object valueId fieldValue index offset type state'
      joins next result hobject hvalue hset hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | keepScalarSet nextEnvSafe =>
            have hobjectLive :=
              UsedLocalDecls.live_insert_of_live
                (insertedId := valueId) (liveId := objectId) ‹_›
            have hrightObject :
                right.read objectId = some object :=
              (hstates.read_eq objectId
                (Or.inl hobjectLive)).symm.trans hobject
            have hrightValue :
                right.read valueId = some fieldValue :=
              (hstates.read_eq valueId
                (Or.inl
                  (UsedLocalDecls.live_insert_self _ valueId))).symm.trans
                    hvalue
            obtain ⟨right', hrightSet, hafterSet⟩ :=
              hstates.scalarSet hset
            have hafter :
                State.AgreesOnUsedOr _ ambient state' right' :=
              State.AgreesOnUsedOr.monoUsed hafterSet
                (UsedLocalDecls.insert_extends _ valueId)
            obtain
              ⟨rightResult, htargetNext, hresults⟩ :=
              hnextIH hobserved
                (.joinFree (ready.straightNext rfl) nextEnvSafe)
                fresh captured
                (hjoins.monoUsed
                  (UsedLocalDecls.insert_extends _ valueId))
                hafter
            exact
              ⟨rightResult,
                .scalarSet hrightObject hrightValue
                  hrightSet htargetNext,
                hresults⟩
    | keepScalarSet _ nextCertificate =>
        have hobjectLive :=
          UsedLocalDecls.live_insert_of_live
            (insertedId := valueId) (liveId := objectId) ‹_›
        have hrightObject :
            right.read objectId = some object :=
          (hstates.read_eq objectId
            (Or.inl hobjectLive)).symm.trans hobject
        have hrightValue :
            right.read valueId = some fieldValue :=
          (hstates.read_eq valueId
            (Or.inl
              (UsedLocalDecls.live_insert_self _ valueId))).symm.trans
                hvalue
        obtain ⟨right', hrightSet, hafterSet⟩ :=
          hstates.scalarSet hset
        have hafter :
            State.AgreesOnUsedOr _ ambient state' right' :=
          State.AgreesOnUsedOr.monoUsed hafterSet
            (UsedLocalDecls.insert_extends _ valueId)
        obtain
          ⟨rightResult, htargetNext, hresults⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (UsedLocalDecls.insert_extends _ valueId))
            hafter
        exact
          ⟨rightResult,
            .scalarSet hrightObject hrightValue
              hrightSet htargetNext,
            hresults⟩
  · intro state objectId object tag state' joins next result
      hobject hset hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | setTag nextEnvSafe =>
            have hrightObject :
                right.read objectId = some object :=
              (hstates.read_eq objectId
                (Or.inl
                  (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                    hobject
            obtain ⟨right', hrightSet, hafterSet⟩ :=
              hstates.setTag hset
            have hafter :
                State.AgreesOnUsedOr _ ambient state' right' :=
              State.AgreesOnUsedOr.monoUsed hafterSet
                (UsedLocalDecls.insert_extends _ objectId)
            obtain
              ⟨rightResult, htargetNext, hresults⟩ :=
              hnextIH hobserved
                (.joinFree (ready.straightNext rfl) nextEnvSafe)
                fresh captured
                (hjoins.monoUsed
                  (UsedLocalDecls.insert_extends _ objectId))
                hafter
            exact
              ⟨rightResult,
                .setTag hrightObject hrightSet htargetNext,
                hresults⟩
    | setTag _ nextCertificate =>
        have hrightObject :
            right.read objectId = some object :=
          (hstates.read_eq objectId
            (Or.inl
              (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                hobject
        obtain ⟨right', hrightSet, hafterSet⟩ :=
          hstates.setTag hset
        have hafter :
            State.AgreesOnUsedOr _ ambient state' right' :=
          State.AgreesOnUsedOr.monoUsed hafterSet
            (UsedLocalDecls.insert_extends _ objectId)
        obtain
          ⟨rightResult, htargetNext, hresults⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (UsedLocalDecls.insert_extends _ objectId))
            hafter
        exact
          ⟨rightResult,
            .setTag hrightObject hrightSet htargetNext,
            hresults⟩
  · intro state objectId value count check persistent state'
      joins next result hvalue hinc hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | increment nextEnvSafe =>
            have hrightValue :
                right.read objectId = some value :=
              (hstates.read_eq objectId
                (Or.inl
                  (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                    hvalue
            obtain ⟨right', hrightStep, hafterStep⟩ :=
              hstates.increment hinc
            have hafter :
                State.AgreesOnUsedOr _ ambient state' right' :=
              State.AgreesOnUsedOr.monoUsed hafterStep
                (UsedLocalDecls.insert_extends _ objectId)
            obtain
              ⟨rightResult, htargetNext, hresults⟩ :=
              hnextIH hobserved
                (.joinFree (ready.straightNext rfl) nextEnvSafe)
                fresh captured
                (hjoins.monoUsed
                  (UsedLocalDecls.insert_extends _ objectId))
                hafter
            exact
              ⟨rightResult,
                .increment hrightValue hrightStep htargetNext,
                hresults⟩
    | increment _ nextCertificate =>
        have hrightValue :
            right.read objectId = some value :=
          (hstates.read_eq objectId
            (Or.inl
              (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                hvalue
        obtain ⟨right', hrightStep, hafterStep⟩ :=
          hstates.increment hinc
        have hafter :
            State.AgreesOnUsedOr _ ambient state' right' :=
          State.AgreesOnUsedOr.monoUsed hafterStep
            (UsedLocalDecls.insert_extends _ objectId)
        obtain
          ⟨rightResult, htargetNext, hresults⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (UsedLocalDecls.insert_extends _ objectId))
            hafter
        exact
          ⟨rightResult,
            .increment hrightValue hrightStep htargetNext,
            hresults⟩
  · intro state objectId value count check persistent objects state'
      joins next result hvalue hdec hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | decrement nextEnvSafe =>
            have hrightValue :
                right.read objectId = some value :=
              (hstates.read_eq objectId
                (Or.inl
                  (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                    hvalue
            obtain ⟨right', hrightStep, hafterStep⟩ :=
              hlaws.decrement hstates hdec
            have hafter :
                State.AgreesOnUsedOr _ ambient state' right' :=
              State.AgreesOnUsedOr.monoUsed hafterStep
                (UsedLocalDecls.insert_extends _ objectId)
            obtain
              ⟨rightResult, htargetNext, hresults⟩ :=
              hnextIH hobserved
                (.joinFree (ready.straightNext rfl) nextEnvSafe)
                fresh captured
                (hjoins.monoUsed
                  (UsedLocalDecls.insert_extends _ objectId))
                hafter
            exact
              ⟨rightResult,
                .decrement hrightValue hrightStep htargetNext,
                hresults⟩
    | decrement _ nextCertificate =>
        have hrightValue :
            right.read objectId = some value :=
          (hstates.read_eq objectId
            (Or.inl
              (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                hvalue
        obtain ⟨right', hrightStep, hafterStep⟩ :=
          hlaws.decrement hstates hdec
        have hafter :
            State.AgreesOnUsedOr _ ambient state' right' :=
          State.AgreesOnUsedOr.monoUsed hafterStep
            (UsedLocalDecls.insert_extends _ objectId)
        obtain
          ⟨rightResult, htargetNext, hresults⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (UsedLocalDecls.insert_extends _ objectId))
            hafter
        exact
          ⟨rightResult,
            .decrement hrightValue hrightStep htargetNext,
            hresults⟩
  · intro state objectId value state' joins next result
      hvalue hdelete hnext hnextIH
    unfold DeadCodeTrace.ClosedCertificate.FiniteMotive
    intro scope start finish target trace targetJoins right observed
      hobserved certificate fresh captured hjoins hstates
    cases certificate with
    | joinFree ready envSafe =>
        cases envSafe with
        | delete nextEnvSafe =>
            have hrightValue :
                right.read objectId = some value :=
              (hstates.read_eq objectId
                (Or.inl
                  (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                    hvalue
            obtain ⟨right', hrightStep, hafterStep⟩ :=
              hlaws.delete hstates hdelete
            have hafter :
                State.AgreesOnUsedOr _ ambient state' right' :=
              State.AgreesOnUsedOr.monoUsed hafterStep
                (UsedLocalDecls.insert_extends _ objectId)
            obtain
              ⟨rightResult, htargetNext, hresults⟩ :=
              hnextIH hobserved
                (.joinFree (ready.straightNext rfl) nextEnvSafe)
                fresh captured
                (hjoins.monoUsed
                  (UsedLocalDecls.insert_extends _ objectId))
                hafter
            exact
              ⟨rightResult,
                .delete hrightValue hrightStep htargetNext,
                hresults⟩
    | delete _ nextCertificate =>
        have hrightValue :
            right.read objectId = some value :=
          (hstates.read_eq objectId
            (Or.inl
              (UsedLocalDecls.live_insert_self _ objectId))).symm.trans
                hvalue
        obtain ⟨right', hrightStep, hafterStep⟩ :=
          hlaws.delete hstates hdelete
        have hafter :
            State.AgreesOnUsedOr _ ambient state' right' :=
          State.AgreesOnUsedOr.monoUsed hafterStep
            (UsedLocalDecls.insert_extends _ objectId)
        obtain
          ⟨rightResult, htargetNext, hresults⟩ :=
          hnextIH hobserved nextCertificate fresh captured
            (hjoins.monoUsed
              (UsedLocalDecls.insert_extends _ objectId))
            hafter
        exact
          ⟨rightResult,
            .delete hrightValue hrightStep htargetNext,
            hresults⟩

end Runtime

end CertiLean
