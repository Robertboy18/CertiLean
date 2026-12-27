/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.ElimDead.Agree

/-!
# Checked certificates for dead-local elimination

Inspectable certificates over the liveness traces of dead-local elimination, together
with their checkers. `DeadCodeTrace.checkJoinFree` decides the structural join-free
property. `DeadCodeTrace.EnvSafeCertificate` keeps every instruction and control-flow
constructor of a join-free trace, so later proofs can discharge each effect explicitly;
`checkEnvSafeCertificate` builds it and rejects retained joins, while `AmbientFresh` and
`checkCapturedFresh` state and check that eliminated lets are fresh from an ambient
protected predicate, such as the captured-live predicate of the root trace.

`DeadCodeTrace.ClosedCertificate` is the closed, trace-indexed certificate for the whole
pass. Join-free subtrees carry readiness and an environment-safe certificate,
while retained and erased joins, cases and the straight-line effects keep certificates
for every nested subtree. Every constructor of a closed certificate stores the readiness
of its source code, and the certificate has its own ambient-freshness predicate and
captured-freshness checker. Every definition comes with companions for one case
alternative and for alternative lists.
-/

@[expose] public section

namespace CertiLean

open Lean

open Lean.Compiler.LCNF

namespace Runtime

mutual

  /-- Check the structural join-free property for code. -/
  def DeadCodeTrace.checkJoinFree :
      (trace : DeadCodeTrace start source finish target) →
        Except String (PLift (DeadCodeTrace.JoinFree trace))
    | .keepLet hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .eraseLet hnext _ _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .keepJoin .. =>
        .error "join-free certificate encountered retained join"
    | .eraseJoin hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .jump =>
        .ok ⟨True.intro⟩
    | .cases halts => do
        let ⟨halts⟩ ← DeadAltsTrace.checkJoinFree halts
        return ⟨halts⟩
    | .return =>
        .ok ⟨True.intro⟩
    | .unreachable =>
        .ok ⟨True.intro⟩
    | .keepObjectSet hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .eraseObjectSet hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .keepUSizeSet hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .eraseUSizeSet hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .keepScalarSet hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .eraseScalarSet hnext _ => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .setTag hnext => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .increment hnext => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .decrement hnext => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩
    | .delete hnext => do
        let ⟨hnext⟩ ← DeadCodeTrace.checkJoinFree hnext
        return ⟨hnext⟩

  /-- Check the structural join-free property for one case alternative. -/
  def DeadAltTrace.checkJoinFree :
      (trace : DeadAltTrace start source finish target) →
        Except String (PLift (DeadAltTrace.JoinFree trace))
    | .constructor hcode => do
        let ⟨hcode⟩ ← DeadCodeTrace.checkJoinFree hcode
        return ⟨hcode⟩
    | .default hcode => do
        let ⟨hcode⟩ ← DeadCodeTrace.checkJoinFree hcode
        return ⟨hcode⟩

  /-- Check the structural join-free property for case alternatives. -/
  def DeadAltsTrace.checkJoinFree :
      (trace : DeadAltsTrace start source finish target) →
        Except String (PLift (DeadAltsTrace.JoinFree trace))
    | .nil =>
        .ok ⟨True.intro⟩
    | .cons hhead htail => do
        let ⟨hhead⟩ ← DeadAltTrace.checkJoinFree hhead
        let ⟨htail⟩ ← DeadAltsTrace.checkJoinFree htail
        return ⟨hhead, htail⟩

end

mutual

  /--
  An inspectable join-free trace.

  Unlike the proposition-valued `JoinFree` predicate, this certificate retains
  every instruction and control-flow constructor. A later environment-aware
  interpreter can therefore discharge each effect explicitly; no jump or
  eliminated instruction is hidden behind an opaque subtree theorem.
  -/
  inductive DeadCodeTrace.EnvSafeCertificate :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (trace : DeadCodeTrace start source finish target) → Type where
    | keepLet
        {decl : LetDecl .impure}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hkeep :
          afterNext.contains decl.fvarId = true ∨
            deadLetValueSafeToElim decl.value = false}
        (next : DeadCodeTrace.EnvSafeCertificate hnext)
        (neutral : LetValue.StateNeutral decl.value) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.keepLet hnext hkeep)
    | eraseLet
        {decl : LetDecl .impure}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hunused :
          afterNext.contains decl.fvarId = false}
        {hsafe :
          deadLetValueSafeToElim decl.value = true}
        (next : DeadCodeTrace.EnvSafeCertificate hnext)
        (neutral : LetValue.StateNeutral decl.value) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.eraseLet hnext hunused hsafe)
    | eraseJoin
        {decl : FunDecl .impure}
        {hnext :
          DeadCodeTrace start sourceNext finish targetNext}
        {hdead :
          finish.contains decl.fvarId = false}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.eraseJoin hnext hdead)
    | jump :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.jump
            (start := start) (joinId := joinId)
            (arguments := arguments))
    | cases
        {halts :
          DeadAltsTrace start sourceAlts afterAlts targetAlts}
        (alts : DeadAltsTrace.EnvSafeCertificate halts) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.cases
            (typeName := typeName) (resultType := resultType)
            (discr := discr) halts)
    | «return» :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.return
            (start := start) (fvarId := fvarId))
    | unreachable :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.unreachable
            (start := start) (type := type))
    | keepObjectSet
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive :
          afterNext.contains objectId = true}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.keepObjectSet
            (objectId := objectId) (index := index) (value := value)
            hnext hlive)
    | keepUSizeSet
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive :
          afterNext.contains objectId = true}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.keepUSizeSet
            (objectId := objectId) (index := index) (valueId := valueId)
            hnext hlive)
    | keepScalarSet
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive :
          afterNext.contains objectId = true}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.keepScalarSet
            (objectId := objectId) (index := index) (offset := offset)
            (valueId := valueId) (type := type) hnext hlive)
    | setTag
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.setTag
            (objectId := objectId) (tag := tag) hnext)
    | increment
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.increment
            (objectId := objectId) (count := count)
            (check := check) (persistent := persistent) hnext)
    | decrement
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.decrement
            (objectId := objectId) (count := count)
            (check := check) (persistent := persistent)
            (objects := objects) hnext)
    | delete
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (next : DeadCodeTrace.EnvSafeCertificate hnext) :
        DeadCodeTrace.EnvSafeCertificate
          (DeadCodeTrace.delete
            (objectId := objectId) hnext)

  /-- Inspectable environment-safe certificate for one case alternative. -/
  inductive DeadAltTrace.EnvSafeCertificate :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (trace : DeadAltTrace start source finish target) → Type where
    | constructor
        {hcode :
          DeadCodeTrace start sourceCode finish targetCode}
        (code : DeadCodeTrace.EnvSafeCertificate hcode) :
        DeadAltTrace.EnvSafeCertificate
          (DeadAltTrace.constructor
            (info := info) hcode)
    | default
        {hcode :
          DeadCodeTrace start sourceCode finish targetCode}
        (code : DeadCodeTrace.EnvSafeCertificate hcode) :
        DeadAltTrace.EnvSafeCertificate
          (DeadAltTrace.default hcode)

  /-- Inspectable environment-safe certificate for case alternatives. -/
  inductive DeadAltsTrace.EnvSafeCertificate :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (trace : DeadAltsTrace start source finish target) → Type where
    | nil :
        DeadAltsTrace.EnvSafeCertificate
          (DeadAltsTrace.nil (start := start))
    | cons
        {hhead :
          DeadAltTrace start sourceHead middle targetHead}
        {htail :
          DeadAltsTrace middle sourceTail finish targetTail}
        (head : DeadAltTrace.EnvSafeCertificate hhead)
        (tail : DeadAltsTrace.EnvSafeCertificate htail) :
        DeadAltsTrace.EnvSafeCertificate
          (DeadAltsTrace.cons hhead htail)

end

mutual

  /--
  Build the inspectable environment-safe certificate for a trace.

  Retained joins are rejected here because they are represented recursively by
  `ClosedCertificate.keepJoin`. Erased object-field, machine-word and scalar-byte
  writes are rejected too, and a let value that `LetValue.checkStateNeutral` does
  not accept makes the check fail.
  -/
  def DeadCodeTrace.checkEnvSafeCertificate :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (trace : DeadCodeTrace start source finish target) →
          Except String (DeadCodeTrace.EnvSafeCertificate trace)
    | _, _, _, _, .keepLet hnext _ => do
        let ⟨neutral⟩ ← LetValue.checkStateNeutral _
        return .keepLet
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
          neutral
    | _, _, _, _, .eraseLet hnext _ _ => do
        let ⟨neutral⟩ ← LetValue.checkStateNeutral _
        return .eraseLet
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
          neutral
    | _, _, _, _, .keepJoin .. =>
        .error "environment-safe certificate encountered retained join"
    | _, _, _, _, .eraseJoin hnext _ => do
        return .eraseJoin
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
    | _, _, _, _, .jump =>
        .ok .jump
    | _, _, _, _, .cases halts => do
        return .cases
          (← DeadAltsTrace.checkEnvSafeCertificate halts)
    | _, _, _, _, .return =>
        .ok .return
    | _, _, _, _, .unreachable =>
        .ok .unreachable
    | _, _, _, _, .keepObjectSet hnext _ => do
        return .keepObjectSet
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
    | _, _, _, _, .eraseObjectSet .. =>
        .error
          "closed certificate requires ownership evidence for removed object-field writes"
    | _, _, _, _, .keepUSizeSet hnext _ => do
        return .keepUSizeSet
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
    | _, _, _, _, .eraseUSizeSet .. =>
        .error
          "closed certificate requires ownership evidence for removed machine-word writes"
    | _, _, _, _, .keepScalarSet hnext _ => do
        return .keepScalarSet
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
    | _, _, _, _, .eraseScalarSet .. =>
        .error
          "closed certificate requires ownership evidence for removed scalar-byte writes"
    | _, _, _, _, .setTag hnext => do
        return .setTag
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
    | _, _, _, _, .increment hnext => do
        return .increment
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
    | _, _, _, _, .decrement hnext => do
        return .decrement
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)
    | _, _, _, _, .delete hnext => do
        return .delete
          (← DeadCodeTrace.checkEnvSafeCertificate hnext)

  /-- Build the environment-safe certificate for the trace of one alternative from the one of its code
  (`DeadCodeTrace.checkEnvSafeCertificate`), failing when that fails. -/
  def DeadAltTrace.checkEnvSafeCertificate :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (trace : DeadAltTrace start source finish target) →
          Except String (DeadAltTrace.EnvSafeCertificate trace)
    | _, _, _, _, .constructor hcode => do
        return .constructor
          (← DeadCodeTrace.checkEnvSafeCertificate hcode)
    | _, _, _, _, .default hcode => do
        return .default
          (← DeadCodeTrace.checkEnvSafeCertificate hcode)

  /-- Build the environment-safe certificate for the trace of a list of alternatives, alternative by alternative,
  failing when one of them fails. -/
  def DeadAltsTrace.checkEnvSafeCertificate :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (trace : DeadAltsTrace start source finish target) →
          Except String (DeadAltsTrace.EnvSafeCertificate trace)
    | _, _, _, _, .nil =>
        .ok .nil
    | _, _, _, _, .cons hhead htail => do
        return .cons
          (← DeadAltTrace.checkEnvSafeCertificate hhead)
          (← DeadAltsTrace.checkEnvSafeCertificate htail)

end

mutual

  /--
  Every eliminated let in an inspectable environment-safe certificate is
  fresh from an ambient protected-local predicate.
  -/
  def DeadCodeTrace.EnvSafeCertificate.AmbientFresh
      (ambient : FVarId → Prop) :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        {trace : DeadCodeTrace start source finish target} →
        DeadCodeTrace.EnvSafeCertificate trace → Prop
    | _, _, _, _, _, .keepLet next _ =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next
    | _, _, _, _, _, .eraseLet (decl := decl) next _ =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next ∧
          ∀ candidateId, ambient candidateId →
            candidateId.name ≠ decl.fvarId.name
    | _, _, _, _, _, .eraseJoin (decl := decl) next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next ∧
          ∀ candidateId, ambient candidateId →
            candidateId.name ≠ decl.fvarId.name
    | _, _, _, _, _, .jump =>
        True
    | _, _, _, _, _, .cases alts =>
        DeadAltsTrace.EnvSafeCertificate.AmbientFresh ambient alts
    | _, _, _, _, _, .return =>
        True
    | _, _, _, _, _, .unreachable =>
        True
    | _, _, _, _, _, .keepObjectSet next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next
    | _, _, _, _, _, .keepUSizeSet next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next
    | _, _, _, _, _, .keepScalarSet next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next
    | _, _, _, _, _, .setTag next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next
    | _, _, _, _, _, .increment next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next
    | _, _, _, _, _, .decrement next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next
    | _, _, _, _, _, .delete next =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient next

  /-- Ambient freshness for one inspectable case alternative. -/
  def DeadAltTrace.EnvSafeCertificate.AmbientFresh
      (ambient : FVarId → Prop) :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        {trace : DeadAltTrace start source finish target} →
        DeadAltTrace.EnvSafeCertificate trace → Prop
    | _, _, _, _, _, .constructor code =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient code
    | _, _, _, _, _, .default code =>
        DeadCodeTrace.EnvSafeCertificate.AmbientFresh ambient code

  /-- Ambient freshness for inspectable case alternatives. -/
  def DeadAltsTrace.EnvSafeCertificate.AmbientFresh
      (ambient : FVarId → Prop) :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        {trace : DeadAltsTrace start source finish target} →
        DeadAltsTrace.EnvSafeCertificate trace → Prop
    | _, _, _, _, _, .nil =>
        True
    | _, _, _, _, _, .cons head tail =>
        DeadAltTrace.EnvSafeCertificate.AmbientFresh ambient head ∧
          DeadAltsTrace.EnvSafeCertificate.AmbientFresh ambient tail

end

mutual

  /--
  Check ambient freshness against the stable captured-live predicate of one
  trace.
  -/
  def DeadCodeTrace.EnvSafeCertificate.checkCapturedFresh
      (rootTrace :
        DeadCodeTrace rootStart rootSource rootFinish rootTarget) :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        {trace : DeadCodeTrace start source finish target} →
        (certificate : DeadCodeTrace.EnvSafeCertificate trace) →
          Except String
            (PLift
              (certificate.AmbientFresh rootTrace.Captured))
    | _, _, _, _, _, .keepLet next _ => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, .eraseLet (decl := decl) next _ => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        let ⟨hfresh⟩ ←
          rootTrace.checkCapturedExcludesName decl.fvarId
        return ⟨hnext, hfresh⟩
    | _, _, _, _, _, .eraseJoin (decl := decl) next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        let ⟨hfresh⟩ ←
          rootTrace.checkCapturedExcludesName decl.fvarId
        return ⟨hnext, hfresh⟩
    | _, _, _, _, _, .jump =>
        .ok ⟨True.intro⟩
    | _, _, _, _, _, .cases alts => do
        let ⟨halts⟩ ← alts.checkCapturedFresh rootTrace
        return ⟨halts⟩
    | _, _, _, _, _, .return =>
        .ok ⟨True.intro⟩
    | _, _, _, _, _, .unreachable =>
        .ok ⟨True.intro⟩
    | _, _, _, _, _, .keepObjectSet next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, .keepUSizeSet next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, .keepScalarSet next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, .setTag next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, .increment next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, .decrement next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, .delete next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩

  /-- Check captured-live freshness for one case alternative. -/
  def DeadAltTrace.EnvSafeCertificate.checkCapturedFresh
      (rootTrace :
        DeadCodeTrace rootStart rootSource rootFinish rootTarget) :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        {trace : DeadAltTrace start source finish target} →
        (certificate : DeadAltTrace.EnvSafeCertificate trace) →
          Except String
            (PLift
              (certificate.AmbientFresh rootTrace.Captured))
    | _, _, _, _, _, .constructor code =>
        code.checkCapturedFresh rootTrace
    | _, _, _, _, _, .default code =>
        code.checkCapturedFresh rootTrace

  /-- Check captured-live freshness for case alternatives. -/
  def DeadAltsTrace.EnvSafeCertificate.checkCapturedFresh
      (rootTrace :
        DeadCodeTrace rootStart rootSource rootFinish rootTarget) :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        {trace : DeadAltsTrace start source finish target} →
        (certificate : DeadAltsTrace.EnvSafeCertificate trace) →
          Except String
            (PLift
              (certificate.AmbientFresh rootTrace.Captured))
    | _, _, _, _, _, .nil =>
        .ok ⟨True.intro⟩
    | _, _, _, _, _, .cons head tail => do
        let ⟨hhead⟩ ← head.checkCapturedFresh rootTrace
        let ⟨htail⟩ ← tail.checkCapturedFresh rootTrace
        return ⟨hhead, htail⟩

end

mutual

  /--
  A closed, trace-indexed certificate for dead-local elimination.

  Join-free subtrees carry an inspectable constructor-by-constructor
  certificate and readiness. Recursive constructors retain
  certificates for every nested subtree.
  -/
  inductive DeadCodeTrace.ClosedCertificate
      (primitives : Primitives)
      (globals : GlobalInfo)
      (limits : RuntimeLimits) :
      {_scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (trace : DeadCodeTrace start source finish target) → Type where
    | joinFree
        {_scope : Scope}
        {start finish : UsedLocalDecls}
        {source target : Code .impure}
        {trace : DeadCodeTrace start source finish target}
        (ready :
          CodeReadyWithJoinNames globals limits _scope source)
        (envSafe : DeadCodeTrace.EnvSafeCertificate trace) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope) trace
    | keepLet
        {_scope : Scope}
        {decl : LetDecl .impure}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hkeep :
          afterNext.contains decl.fvarId = true ∨
            deadLetValueSafeToElim decl.value = false}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.let decl sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope.addVariable decl.fvarId) hnext)
        (neutral : LetValue.StateNeutral decl.value) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.keepLet hnext hkeep)
    | eraseLet
        {_scope : Scope}
        {decl : LetDecl .impure}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hunused : afterNext.contains decl.fvarId = false}
        {hsafe : deadLetValueSafeToElim decl.value = true}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.let decl sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope.addVariable decl.fvarId) hnext)
        (neutral : LetValue.StateNeutral decl.value) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.eraseLet hnext hunused hsafe)
    | keepJoin
        {_scope : Scope}
        {start afterNext finish : UsedLocalDecls}
        {joinId : FVarId}
        {binderName : Name}
        {params : Array (Param .impure)}
        {type : Expr}
        {sourceBody targetBody sourceNext targetNext : Code .impure}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive :
          afterNext.contains joinId = true}
        {hbody :
          DeadCodeTrace afterNext sourceBody finish targetBody}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.jp
              (.mk joinId binderName params type sourceBody)
              sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope.addJoin joinId params.size) hnext)
        (body :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope.addParams params.toList) hbody) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.keepJoin
            (binderName := binderName)
            (params := params)
            (type := type)
            hnext hlive hbody)
    | eraseJoin
        {_scope : Scope}
        {decl : FunDecl .impure}
        {hnext :
          DeadCodeTrace start sourceNext finish targetNext}
        {hdead : finish.contains decl.fvarId = false}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.jp decl sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope :=
              _scope.addJoin decl.fvarId decl.params.size)
            hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.eraseJoin hnext hdead)
    | cases
        {_scope : Scope}
        {halts :
          DeadAltsTrace start sourceAlts afterAlts targetAlts}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.cases <|
              .mk typeName resultType discr sourceAlts.toArray))
        (alts :
          DeadAltsTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) halts) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.cases
            (typeName := typeName) (resultType := resultType)
            (discr := discr) halts)
    | keepObjectSet
        {_scope : Scope}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive : afterNext.contains objectId = true}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.oset objectId index value sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.keepObjectSet
            (objectId := objectId) (index := index) (value := value)
            hnext hlive)
    | keepUSizeSet
        {_scope : Scope}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive : afterNext.contains objectId = true}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.uset objectId index valueId sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.keepUSizeSet
            (objectId := objectId) (index := index)
            (valueId := valueId) hnext hlive)
    | keepScalarSet
        {_scope : Scope}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        {hlive : afterNext.contains objectId = true}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.sset objectId index offset valueId type sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.keepScalarSet
            (objectId := objectId) (index := index)
            (offset := offset) (valueId := valueId)
            (type := type) hnext hlive)
    | setTag
        {_scope : Scope}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.setTag objectId tag sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.setTag
            (objectId := objectId) (tag := tag) hnext)
    | increment
        {_scope : Scope}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.inc objectId count check persistent sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.increment
            (objectId := objectId) (count := count)
            (check := check) (persistent := persistent) hnext)
    | decrement
        {_scope : Scope}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.dec objectId count check persistent objects sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.decrement
            (objectId := objectId) (count := count)
            (check := check) (persistent := persistent)
            (objects := objects) hnext)
    | delete
        {_scope : Scope}
        {hnext :
          DeadCodeTrace start sourceNext afterNext targetNext}
        (ready :
          CodeReadyWithJoinNames globals limits _scope
            (.del objectId sourceNext))
        (next :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hnext) :
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadCodeTrace.delete
            (objectId := objectId) hnext)

  /-- A closed certificate for one case alternative. -/
  inductive DeadAltTrace.ClosedCertificate
      (primitives : Primitives)
      (globals : GlobalInfo)
      (limits : RuntimeLimits) :
      {_scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (trace : DeadAltTrace start source finish target) → Type where
    | constructor
        {_scope : Scope}
        {hcode :
          DeadCodeTrace start sourceCode finish targetCode}
        (code :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hcode) :
        DeadAltTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadAltTrace.constructor (info := info) hcode)
    | default
        {_scope : Scope}
        {hcode :
          DeadCodeTrace start sourceCode finish targetCode}
        (code :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hcode) :
        DeadAltTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadAltTrace.default hcode)

  /-- Closed certificates for an alternative list. -/
  inductive DeadAltsTrace.ClosedCertificate
      (primitives : Primitives)
      (globals : GlobalInfo)
      (limits : RuntimeLimits) :
      {_scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (trace : DeadAltsTrace start source finish target) → Type where
    | nil
        {_scope : Scope} :
        DeadAltsTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadAltsTrace.nil (start := start))
    | cons
        {_scope : Scope}
        {hhead :
          DeadAltTrace start sourceHead middle targetHead}
        {htail :
          DeadAltsTrace middle sourceTail finish targetTail}
        (head :
          DeadAltTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) hhead)
        (tail :
          DeadAltsTrace.ClosedCertificate primitives globals limits
            (_scope := _scope) htail) :
        DeadAltsTrace.ClosedCertificate primitives globals limits
          (_scope := _scope)
          (DeadAltsTrace.cons hhead htail)

end

mutual

/--
Every eliminated let in a closed certificate is fresh from an ambient
protected-local predicate.
-/
  def DeadCodeTrace.ClosedCertificate.AmbientFresh
      (ambient : FVarId → Prop) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        {trace : DeadCodeTrace start source finish target} →
        DeadCodeTrace.ClosedCertificate primitives globals limits
          (_scope := scope) trace → Prop
    | _, _, _, _, _, _, .joinFree _ envSafe =>
        envSafe.AmbientFresh ambient
    | _, _, _, _, _, _, .keepLet _ next _ =>
        next.AmbientFresh ambient
    | _, _, _, _, _, _, .eraseLet (decl := decl) _ next _ =>
        next.AmbientFresh ambient ∧
          ∀ candidateId, ambient candidateId →
            candidateId.name ≠ decl.fvarId.name
    | _, _, _, _, _, _, .keepJoin _ next body =>
        next.AmbientFresh ambient ∧ body.AmbientFresh ambient
    | _, _, _, _, _, _, .eraseJoin (decl := decl) _ next =>
        next.AmbientFresh ambient ∧
          ∀ candidateId, ambient candidateId →
            candidateId.name ≠ decl.fvarId.name
    | _, _, _, _, _, _, .cases _ alts =>
        alts.AmbientFresh ambient
    | _, _, _, _, _, _, .keepObjectSet _ next =>
        next.AmbientFresh ambient
    | _, _, _, _, _, _, .keepUSizeSet _ next =>
        next.AmbientFresh ambient
    | _, _, _, _, _, _, .keepScalarSet _ next =>
        next.AmbientFresh ambient
    | _, _, _, _, _, _, .setTag _ next =>
        next.AmbientFresh ambient
    | _, _, _, _, _, _, .increment _ next =>
        next.AmbientFresh ambient
    | _, _, _, _, _, _, .decrement _ next =>
        next.AmbientFresh ambient
    | _, _, _, _, _, _, .delete _ next =>
        next.AmbientFresh ambient

  /-- Ambient freshness for one closed case alternative. -/
  def DeadAltTrace.ClosedCertificate.AmbientFresh
      (ambient : FVarId → Prop) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        {trace : DeadAltTrace start source finish target} →
        DeadAltTrace.ClosedCertificate primitives globals limits
          (_scope := scope) trace → Prop
    | _, _, _, _, _, _, .constructor code =>
        code.AmbientFresh ambient
    | _, _, _, _, _, _, .default code =>
        code.AmbientFresh ambient

  /-- Ambient freshness for closed case alternatives. -/
  def DeadAltsTrace.ClosedCertificate.AmbientFresh
      (ambient : FVarId → Prop) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        {trace : DeadAltsTrace start source finish target} →
        DeadAltsTrace.ClosedCertificate primitives globals limits
          (_scope := scope) trace → Prop
    | _, _, _, _, _, _, .nil =>
        True
    | _, _, _, _, _, _, .cons head tail =>
        head.AmbientFresh ambient ∧ tail.AmbientFresh ambient

end

mutual

/--
Check closed-certificate freshness against the stable captured-live predicate
of one trace.
-/
  def DeadCodeTrace.ClosedCertificate.checkCapturedFresh
      (rootTrace :
        DeadCodeTrace rootStart rootSource rootFinish rootTarget) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        {trace : DeadCodeTrace start source finish target} →
        (certificate :
          DeadCodeTrace.ClosedCertificate primitives globals limits
            (_scope := scope) trace) →
          Except String
            (PLift
              (certificate.AmbientFresh rootTrace.Captured))
    | _, _, _, _, _, _, .joinFree _ envSafe =>
        envSafe.checkCapturedFresh rootTrace
    | _, _, _, _, _, _, .keepLet _ next _ => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, _, .eraseLet (decl := decl) _ next _ => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        let ⟨hfresh⟩ ←
          rootTrace.checkCapturedExcludesName decl.fvarId
        return ⟨hnext, hfresh⟩
    | _, _, _, _, _, _, .keepJoin _ next body => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        let ⟨hbody⟩ ← body.checkCapturedFresh rootTrace
        return ⟨hnext, hbody⟩
    | _, _, _, _, _, _, .eraseJoin (decl := decl) _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        let ⟨hfresh⟩ ←
          rootTrace.checkCapturedExcludesName decl.fvarId
        return ⟨hnext, hfresh⟩
    | _, _, _, _, _, _, .cases _ alts => do
        let ⟨halts⟩ ← alts.checkCapturedFresh rootTrace
        return ⟨halts⟩
    | _, _, _, _, _, _, .keepObjectSet _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, _, .keepUSizeSet _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, _, .keepScalarSet _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, _, .setTag _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, _, .increment _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, _, .decrement _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩
    | _, _, _, _, _, _, .delete _ next => do
        let ⟨hnext⟩ ← next.checkCapturedFresh rootTrace
        return ⟨hnext⟩

  /-- Check captured-live freshness for one closed case alternative. -/
  def DeadAltTrace.ClosedCertificate.checkCapturedFresh
      (rootTrace :
        DeadCodeTrace rootStart rootSource rootFinish rootTarget) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        {trace : DeadAltTrace start source finish target} →
        (certificate :
          DeadAltTrace.ClosedCertificate primitives globals limits
            (_scope := scope) trace) →
          Except String
            (PLift
              (certificate.AmbientFresh rootTrace.Captured))
    | _, _, _, _, _, _, .constructor code =>
        code.checkCapturedFresh rootTrace
    | _, _, _, _, _, _, .default code =>
        code.checkCapturedFresh rootTrace

  /-- Check captured-live freshness for closed case alternatives. -/
  def DeadAltsTrace.ClosedCertificate.checkCapturedFresh
      (rootTrace :
        DeadCodeTrace rootStart rootSource rootFinish rootTarget) :
      {scope : Scope} →
        {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        {trace : DeadAltsTrace start source finish target} →
        (certificate :
          DeadAltsTrace.ClosedCertificate primitives globals limits
            (_scope := scope) trace) →
          Except String
            (PLift
              (certificate.AmbientFresh rootTrace.Captured))
    | _, _, _, _, _, _, .nil =>
        .ok ⟨True.intro⟩
    | _, _, _, _, _, _, .cons head tail => do
        let ⟨hhead⟩ ← head.checkCapturedFresh rootTrace
        let ⟨htail⟩ ← tail.checkCapturedFresh rootTrace
        return ⟨hhead, htail⟩

end

end Runtime

end CertiLean
