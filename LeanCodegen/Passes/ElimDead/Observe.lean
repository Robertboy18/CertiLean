/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.ElimDead.Result

/-!
# Observational semantics of dead-local traces

What it means for one dead-local trace to be correct.
`DeadCodeTrace.Observation` lets executions start in states that differ outside the
trace's entry live set, and requires the same result with agreement on the final live
set. `DeadCodeTrace.EnvObservation` allows different but live-compatible join
environments and protects ambient locals captured by retained join bodies.
`DeadCodeTrace.ProtectedObservation` also keeps those locals in the final result, and
`DeadCodeTrace.ProtectedExecution` packages one of its target executions.

`DeadAltTrace.ProtectedResources` and `DeadAltsTrace.ProtectedResources` collect
observations for case alternatives. These resources and the inspectable alternative
certificates give `DeadAltsTrace.Arms` (`DeadAltsTrace.ProtectedResources.arms`,
`DeadAltsTrace.EnvSafeCertificate.arms`), whose selection lemmas recover the arm chosen by
`findCtorBody?`, `findDefaultBody?` or `selectAlt?`. Each observation form implies
`DeadEliminationRefinement` and is established constructor by constructor. All forms
cover returns, unreachable code, and retained or eliminated state-neutral lets.
`DeadCodeTrace.Observation` and `DeadCodeTrace.ProtectedObservation` also cover
object-field, machine-word, scalar and tag writes, increments, decrements and deletions.
The environment-aware forms handle eliminated joins, and protected observation handles
case analysis. The `simulate` fields of both environment-aware forms are instances of
`DeadCodeTrace.EnvSimulation`, parameterized by the result relation; its step lemmas prove
each retained or eliminated constructor once for both, and
`DeadCodeTrace.ProtectedObservation.toEnvObservation` forgets the protected locals.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
Observational semantics of one dead-local trace.

Executions may begin in states that differ outside the trace's live-at-entry
set. The transformed execution must produce the same returned value and states
that agree on the trace's final observable set.
-/
structure DeadCodeTrace.Observation
    (primitives : Primitives)
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    (trace : DeadCodeTrace start source finish target) : Prop where
  simulate :
    ∀ {joins : JoinEnv}
      {left right : State}
      {leftResult :
        ExecResult (model primitives.withConcreteBoxing)},
      State.AgreesOnUsed finish left right →
        Exec (model primitives.withConcreteBoxing)
          joins left source leftResult →
        ∃ rightResult,
          Exec (model primitives.withConcreteBoxing)
              joins right target rightResult ∧
            ExecResult.AgreesOnUsed primitives
              start leftResult rightResult

/--
Observational semantics of one dead-local trace when source
and target executions carry different, but live-compatible, join
environments.

The ambient-local predicate protects values captured by retained join bodies
while their enclosing continuation is simplified.
-/
structure DeadCodeTrace.EnvObservation
    (primitives : Primitives)
    (ambient : FVarId → Prop)
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    (trace : DeadCodeTrace start source finish target) : Prop where
  simulate :
    ∀ {sourceJoins targetJoins : JoinEnv}
      {left right : State}
      {leftResult :
        ExecResult (model primitives.withConcreteBoxing)},
      JoinEnv.DeadCompatibleOnUsed
          finish sourceJoins targetJoins →
        State.AgreesOnUsedOr finish ambient left right →
        Exec (model primitives.withConcreteBoxing)
          sourceJoins left source leftResult →
        ∃ rightResult,
          Exec (model primitives.withConcreteBoxing)
              targetJoins right target rightResult ∧
            ExecResult.AgreesOnUsed primitives
              start leftResult rightResult

/--
Environment-aware observation that preserves every ambient local captured by
retained join bodies in the final execution result.

This is the strong form used by the closed retained-join interpreter.
-/
structure DeadCodeTrace.ProtectedObservation
    (primitives : Primitives)
    (ambient : FVarId → Prop)
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    (trace : DeadCodeTrace start source finish target) : Prop where
  simulate :
    ∀ {sourceJoins targetJoins : JoinEnv}
      {left right : State}
      {leftResult :
        ExecResult (model primitives.withConcreteBoxing)},
      JoinEnv.DeadCompatibleOnUsed
          finish sourceJoins targetJoins →
        State.AgreesOnUsedOr finish ambient left right →
        Exec (model primitives.withConcreteBoxing)
          sourceJoins left source leftResult →
        ∃ rightResult,
          Exec (model primitives.withConcreteBoxing)
              targetJoins right target rightResult ∧
            ExecResult.AgreesOnUsedOr primitives
              start ambient leftResult rightResult

/--
One concrete target execution and its protected result relation.
-/
structure DeadCodeTrace.ProtectedExecution
    (primitives : Primitives)
    (ambient : FVarId → Prop)
    (start : UsedLocalDecls)
    (targetJoins : JoinEnv)
    (right : State)
    (target : Code .impure)
    (leftResult :
      ExecResult (model primitives.withConcreteBoxing)) : Type where
  targetResult :
    ExecResult (model primitives.withConcreteBoxing)
  targetExec :
    Exec (model primitives.withConcreteBoxing)
      targetJoins right target targetResult
  agreement :
    ExecResult.AgreesOnUsedOr primitives start ambient
      leftResult targetResult

/--
Protected semantic resources for one case alternative.
-/
inductive DeadAltTrace.ProtectedResources
    (primitives : Primitives)
    (ambient : FVarId → Prop) :
    {start finish : UsedLocalDecls} →
      {source target : Alt .impure} →
      (trace : DeadAltTrace start source finish target) → Type where
  | constructor
      (hcode :
        DeadCodeTrace.ProtectedObservation primitives ambient codeTrace) :
      DeadAltTrace.ProtectedResources primitives ambient
        (DeadAltTrace.constructor codeTrace)
  | default
      (hcode :
        DeadCodeTrace.ProtectedObservation primitives ambient codeTrace) :
      DeadAltTrace.ProtectedResources primitives ambient
        (DeadAltTrace.default codeTrace)

/--
Pointwise protected semantic resources for an alternative
list.
-/
inductive DeadAltsTrace.ProtectedResources
    (primitives : Primitives)
    (ambient : FVarId → Prop) :
    {start finish : UsedLocalDecls} →
      {source target : List (Alt .impure)} →
      (trace : DeadAltsTrace start source finish target) → Type where
  | nil :
      DeadAltsTrace.ProtectedResources primitives ambient
        DeadAltsTrace.nil
  | cons
      (hhead :
        DeadAltTrace.ProtectedResources primitives ambient headTrace)
      (htail :
        DeadAltsTrace.ProtectedResources primitives ambient tailTrace) :
      DeadAltsTrace.ProtectedResources primitives ambient
        (DeadAltsTrace.cons headTrace tailTrace)

namespace DeadAltTrace.EnvSafeCertificate

/--
Interpret one inspectable alternative certificate once code-level protected
semantics are available.
-/
def protectedResources
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    (interpret :
      ∀ {start finish : UsedLocalDecls}
        {source target : Code .impure}
        {trace : DeadCodeTrace start source finish target},
        DeadCodeTrace.EnvSafeCertificate trace →
          DeadCodeTrace.ProtectedObservation primitives ambient trace)
    {start finish : UsedLocalDecls}
    {source target : Alt .impure}
    {trace : DeadAltTrace start source finish target}
    (certificate : DeadAltTrace.EnvSafeCertificate trace) :
    DeadAltTrace.ProtectedResources primitives ambient trace := by
  cases certificate with
  | constructor code =>
      exact .constructor (interpret code)
  | default code =>
      exact .default (interpret code)

end DeadAltTrace.EnvSafeCertificate

/-- The arms of an inspectable alternative certificate with ambient freshness have inspectable
body certificates with ambient freshness. -/
theorem DeadAltsTrace.EnvSafeCertificate.arms
    {ambient : FVarId → Prop} {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate : DeadAltsTrace.EnvSafeCertificate trace)
    (fresh : certificate.AmbientFresh ambient) :
    DeadAltsTrace.Arms (fun bodyTrace =>
      ∃ bodyCertificate : DeadCodeTrace.EnvSafeCertificate bodyTrace,
        bodyCertificate.AmbientFresh ambient) trace := by
  cases certificate with
  | nil => exact .nil
  | cons head tail =>
      cases head with
      | constructor code => exact .constructor _ _ ⟨code, fresh.1⟩ (arms tail fresh.2)
      | default code => exact .default _ _ ⟨code, fresh.1⟩ (arms tail fresh.2)
termination_by sourceAlts.length

namespace DeadAltsTrace.EnvSafeCertificate

/--
Interpret an inspectable alternative-list certificate pointwise once
code-level protected semantics are available.
-/
def protectedResources
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    (interpret :
      ∀ {start finish : UsedLocalDecls}
        {source target : Code .impure}
        {trace : DeadCodeTrace start source finish target},
        DeadCodeTrace.EnvSafeCertificate trace →
          DeadCodeTrace.ProtectedObservation primitives ambient trace) :
    {start finish : UsedLocalDecls} →
      {source target : List (Alt .impure)} →
      {trace : DeadAltsTrace start source finish target} →
      DeadAltsTrace.EnvSafeCertificate trace →
        DeadAltsTrace.ProtectedResources primitives ambient trace
  | _, _, _, _, _, .nil =>
      .nil
  | _, _, _, _, _, .cons head tail =>
      .cons
        (DeadAltTrace.EnvSafeCertificate.protectedResources
          interpret head)
        (protectedResources interpret tail)

/--
Complete case selection recovers the matching target body and its exact
inspectable trace certificate.
-/
theorem selectAlt?_some
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate : DeadAltsTrace.EnvSafeCertificate trace)
    (fresh : certificate.AmbientFresh ambient)
    (hselect :
      selectAlt? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        ∃ bodyCertificate : DeadCodeTrace.EnvSafeCertificate bodyTrace,
          selectAlt? tag targetAlts = some targetBody ∧
            bodyCertificate.AmbientFresh ambient ∧
            UsedLocalDecls.Extends start bodyStart ∧
            UsedLocalDecls.Extends bodyFinish finish ∧
            (∀ candidateId,
              bodyTrace.Captured candidateId →
                trace.Captured candidateId) := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, ⟨bodyCertificate, hbodyFresh⟩,
      hstart, hfinish, hcaptured⟩ := (certificate.arms fresh).selectAlt?_some hselect
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, bodyCertificate, htarget, hbodyFresh,
    hstart, hfinish, hcaptured⟩
end DeadAltsTrace.EnvSafeCertificate

/-- The arms of protected alternative resources have protected observations. -/
theorem DeadAltsTrace.ProtectedResources.arms
    {primitives : Primitives} {ambient : FVarId → Prop} {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources : DeadAltsTrace.ProtectedResources primitives ambient trace) :
    DeadAltsTrace.Arms (DeadCodeTrace.ProtectedObservation primitives ambient) trace := by
  induction resources with
  | nil => exact .nil
  | cons head _ tail =>
      cases head with
      | constructor code => exact .constructor _ _ code tail
      | default code => exact .default _ _ code tail

namespace DeadAltsTrace.ProtectedResources

/--
Case selection returns the corresponding transformed body
with its protected observation and exact live-set bounds.
-/
theorem selectAlt?_some
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources :
      DeadAltsTrace.ProtectedResources primitives ambient trace)
    (hselect :
      selectAlt? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        selectAlt? tag targetAlts = some targetBody ∧
          DeadCodeTrace.ProtectedObservation
            primitives ambient bodyTrace ∧
          UsedLocalDecls.Extends start bodyStart ∧
          UsedLocalDecls.Extends bodyFinish finish := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish, _⟩ :=
    resources.arms.selectAlt?_some hselect
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish⟩
end DeadAltsTrace.ProtectedResources

namespace DeadCodeTrace.Observation

/-- A trace observation implies the dead-elimination refinement. -/
theorem refinement
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (htrace : DeadCodeTrace.Observation primitives trace) :
    DeadEliminationRefinement primitives source target where
  simulate := by
    intro joins state referenceResult sourceResult hrelated hsource
    obtain ⟨targetResult, htarget, hagrees⟩ :=
      htrace.simulate
        (State.AgreesOn.refl state) hsource
    exact
      ⟨targetResult, htarget,
        hrelated.transportTargetAgrees hagrees⟩

/-- Returns observe exactly the returned local and prior live set. -/
theorem «return»
    {primitives : Primitives}
    {start : UsedLocalDecls}
    {fvarId : FVarId} :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.return
        (start := start) (fvarId := fvarId)) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨value, hread, rfl⟩ :=
      (Exec.return_iff
        (model primitives.withConcreteBoxing)
        joins left fvarId leftResult).mp hsource
    have hrightRead :
        right.read fvarId = some value :=
      (hstates.read_eq fvarId
        (UsedLocalDecls.live_insert_self start fvarId)).symm.trans hread
    exact
      ⟨.returned value right,
        .return hrightRead,
        .returned
          (hstates.mono
            (UsedLocalDecls.insert_extends start fvarId))⟩

/-- Unreachable code preserves every live-state observation. -/
theorem unreachable
    {primitives : Primitives}
    {start : UsedLocalDecls}
    {type : Expr} :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.unreachable
        (start := start) (type := type)) where
  simulate := by
    intro joins left right leftResult hstates hsource
    have hresult :
        leftResult = .unreachable left :=
      (Exec.unreachable_iff
        (model primitives.withConcreteBoxing)
        joins left type leftResult).mp hsource
    subst leftResult
    exact
      ⟨.unreachable right, .unreachable,
        .unreachable hstates⟩

/--
Retaining one state-neutral let transports its evaluation and continuation
through the live-operand set.
-/
theorem keepLetStateNeutral
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {decl : LetDecl .impure}
    {sourceNext targetNext : Code .impure}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace)
    (hkeep :
      afterNext.contains decl.fvarId = true ∨
        deadLetValueSafeToElim decl.value = false)
    (hneutral : LetValue.StateNeutral decl.value) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.keepLet nextTrace hkeep) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨left', value, heval, hcontinuation⟩ :=
      (Exec.let_iff
        (model primitives.withConcreteBoxing)
        joins left decl sourceNext leftResult).mp hsource
    have hrightEval :
        EvalLet (model primitives.withConcreteBoxing)
          right decl.type decl.value right value :=
      hstates.evalLet_stateNeutral
        (deadCollectLetValue_live afterNext decl.value)
        hneutral heval
    have hleftEq :=
      EvalLet.state_eq_of_stateNeutral hneutral heval
    subst left'
    have hafter :
        State.AgreesOnUsed afterNext
          (left.write decl.fvarId value)
          (right.write decl.fvarId value) :=
      (hstates.mono
        (deadCollectLetValue_extends
          afterNext decl.value)).write decl.fvarId value
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.let_iff
          (model primitives.withConcreteBoxing)
          joins right decl targetNext rightResult).mpr
            ⟨right, value, hrightEval, htargetNext⟩,
        hagrees⟩

/--
Eliminating one state-neutral dead let preserves the exact continuation
observation.
-/
theorem eraseLetStateNeutral
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {decl : LetDecl .impure}
    {sourceNext targetNext : Code .impure}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace)
    (hunused : afterNext.contains decl.fvarId = false)
    (hsafe : deadLetValueSafeToElim decl.value = true)
    (hneutral : LetValue.StateNeutral decl.value) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.eraseLet nextTrace hunused hsafe) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨left', value, heval, hcontinuation⟩ :=
      (Exec.let_iff
        (model primitives.withConcreteBoxing)
        joins left decl sourceNext leftResult).mp hsource
    have hdead :
        State.AgreesOnUsed afterNext
          (left'.write decl.fvarId value) left :=
      EvalLet.deadWrite_agrees hneutral hunused heval
    exact
      hnext.simulate
        (hdead.trans hstates) hcontinuation

/--
Retaining one object-field write transports the concrete heap update through
the live-operand set.
-/
theorem keepObjectSet
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {index : Nat} {value : Arg .impure}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace)
    (hlive : afterNext.contains objectId = true) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.keepObjectSet
        (objectId := objectId) (index := index) (value := value)
        nextTrace hlive) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨object, fieldValue, left',
        hobject, hvalue, hset, hcontinuation⟩ :=
      (Exec.objectSet_iff
        (model primitives.withConcreteBoxing)
        joins left objectId index value sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (deadCollectArg afterNext value) objectId :=
      deadCollectArg_extends afterNext value objectId hlive
    have hrightObject :
        right.read objectId = some object :=
      (hstates.read_eq objectId hobjectLive).symm.trans hobject
    have hrightValue :
        EvalArg (model primitives.withConcreteBoxing)
          right value fieldValue :=
      hstates.evalArg
        (deadCollectArg_live afterNext value) hvalue
    obtain ⟨right', hrightSet, hafterSet⟩ :=
      hstates.objectSet hset
    have hafter :
        State.AgreesOnUsed afterNext left' right' :=
      State.AgreesOnUsed.mono
        (deadCollectArg_extends afterNext value) hafterSet
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.objectSet_iff
          (model primitives.withConcreteBoxing)
          joins right objectId index value targetNext rightResult).mpr
            ⟨object, fieldValue, right',
              hrightObject, hrightValue, hrightSet, htargetNext⟩,
        hagrees⟩

/--
Retaining one machine-word write transports the concrete heap update through
the live-operand set.
-/
theorem keepUSizeSet
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId valueId : FVarId} {index : Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace)
    (hlive : afterNext.contains objectId = true) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.keepUSizeSet
        (objectId := objectId) (index := index) (valueId := valueId)
        nextTrace hlive) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨object, fieldValue, left',
        hobject, hvalue, hset, hcontinuation⟩ :=
      (Exec.usizeSet_iff
        (model primitives.withConcreteBoxing)
        joins left objectId index valueId sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (afterNext.insert valueId) objectId :=
      UsedLocalDecls.live_insert_of_live hlive
    have hvalueLive :
        UsedLocalDecls.Live
          (afterNext.insert valueId) valueId :=
      UsedLocalDecls.live_insert_self afterNext valueId
    have hrightObject :
        right.read objectId = some object :=
      (hstates.read_eq objectId hobjectLive).symm.trans hobject
    have hrightValue :
        right.read valueId = some fieldValue :=
      (hstates.read_eq valueId hvalueLive).symm.trans hvalue
    obtain ⟨right', hrightSet, hafterSet⟩ :=
      hstates.usizeSet hset
    have hafter :
        State.AgreesOnUsed afterNext left' right' :=
      State.AgreesOnUsed.mono
        (UsedLocalDecls.insert_extends afterNext valueId) hafterSet
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.usizeSet_iff
          (model primitives.withConcreteBoxing)
          joins right objectId index valueId targetNext rightResult).mpr
            ⟨object, fieldValue, right',
              hrightObject, hrightValue, hrightSet, htargetNext⟩,
        hagrees⟩

/--
Retaining one scalar-byte write transports the concrete heap update through
the live-operand set.
-/
theorem keepScalarSet
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId valueId : FVarId} {index offset : Nat} {type : Expr}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace)
    (hlive : afterNext.contains objectId = true) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.keepScalarSet
        (objectId := objectId) (index := index) (offset := offset)
        (valueId := valueId) (type := type) nextTrace hlive) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨object, fieldValue, left',
        hobject, hvalue, hset, hcontinuation⟩ :=
      (Exec.scalarSet_iff
        (model primitives.withConcreteBoxing)
        joins left objectId index offset valueId type
        sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (afterNext.insert valueId) objectId :=
      UsedLocalDecls.live_insert_of_live hlive
    have hvalueLive :
        UsedLocalDecls.Live
          (afterNext.insert valueId) valueId :=
      UsedLocalDecls.live_insert_self afterNext valueId
    have hrightObject :
        right.read objectId = some object :=
      (hstates.read_eq objectId hobjectLive).symm.trans hobject
    have hrightValue :
        right.read valueId = some fieldValue :=
      (hstates.read_eq valueId hvalueLive).symm.trans hvalue
    obtain ⟨right', hrightSet, hafterSet⟩ :=
      hstates.scalarSet hset
    have hafter :
        State.AgreesOnUsed afterNext left' right' :=
      State.AgreesOnUsed.mono
        (UsedLocalDecls.insert_extends afterNext valueId) hafterSet
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.scalarSet_iff
          (model primitives.withConcreteBoxing)
          joins right objectId index offset valueId type
          targetNext rightResult).mpr
            ⟨object, fieldValue, right',
              hrightObject, hrightValue, hrightSet, htargetNext⟩,
        hagrees⟩

/--
Retaining one constructor-tag write transports the concrete heap update
through the live-operand set.
-/
theorem setTag
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {tag : Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.setTag
        (objectId := objectId) (tag := tag) nextTrace) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨object, left', hobject, hset, hcontinuation⟩ :=
      (Exec.setTag_iff
        (model primitives.withConcreteBoxing)
        joins left objectId tag sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (afterNext.insert objectId) objectId :=
      UsedLocalDecls.live_insert_self afterNext objectId
    have hrightObject :
        right.read objectId = some object :=
      (hstates.read_eq objectId hobjectLive).symm.trans hobject
    obtain ⟨right', hrightSet, hafterSet⟩ :=
      hstates.setTag hset
    have hafter :
        State.AgreesOnUsed afterNext left' right' :=
      State.AgreesOnUsed.mono
        (UsedLocalDecls.insert_extends afterNext objectId) hafterSet
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.setTag_iff
          (model primitives.withConcreteBoxing)
          joins right objectId tag targetNext rightResult).mpr
            ⟨object, right', hrightObject, hrightSet, htargetNext⟩,
        hagrees⟩

/--
Retaining one reference-count increment transports the concrete heap update
through the live-operand set.
-/
theorem increment
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {count : Nat}
    {check persistent : Bool}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.increment
        (objectId := objectId) (count := count)
        (check := check) (persistent := persistent) nextTrace) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨value, left', hvalue, hstep, hcontinuation⟩ :=
      (Exec.increment_iff
        (model primitives.withConcreteBoxing)
        joins left objectId count check persistent
        sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (afterNext.insert objectId) objectId :=
      UsedLocalDecls.live_insert_self afterNext objectId
    have hrightValue :
        right.read objectId = some value :=
      (hstates.read_eq objectId hobjectLive).symm.trans hvalue
    obtain ⟨right', hrightStep, hafterStep⟩ :=
      hstates.increment hstep
    have hafter :
        State.AgreesOnUsed afterNext left' right' :=
      State.AgreesOnUsed.mono
        (UsedLocalDecls.insert_extends afterNext objectId) hafterStep
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.increment_iff
          (model primitives.withConcreteBoxing)
          joins right objectId count check persistent
          targetNext rightResult).mpr
            ⟨value, right', hrightValue, hrightStep, htargetNext⟩,
        hagrees⟩

/--
Retaining one decrement transports its runtime effect through the exact
live-operand set.
-/
theorem decrement
    {primitives : Primitives}
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {count : Nat}
    {check persistent : Bool} {objects : Option Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.decrement
        (objectId := objectId) (count := count)
        (check := check) (persistent := persistent)
        (objects := objects) nextTrace) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨value, left', hvalue, hstep, hcontinuation⟩ :=
      (Exec.decrement_iff
        (model primitives.withConcreteBoxing)
        joins left objectId count check persistent objects
        sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (afterNext.insert objectId) objectId :=
      UsedLocalDecls.live_insert_self afterNext objectId
    have hrightValue :
        right.read objectId = some value :=
      (hstates.read_eq objectId hobjectLive).symm.trans hvalue
    obtain ⟨right', hrightStep, hafterStep⟩ :=
      hlaws.decrement hstates hstep
    have hafter :
        State.AgreesOnUsed afterNext left' right' :=
      State.AgreesOnUsed.mono
        (UsedLocalDecls.insert_extends afterNext objectId) hafterStep
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.decrement_iff
          (model primitives.withConcreteBoxing)
          joins right objectId count check persistent objects
          targetNext rightResult).mpr
            ⟨value, right', hrightValue, hrightStep, htargetNext⟩,
        hagrees⟩

/--
Retaining one direct deletion transports its runtime effect through the exact
live-operand set.
-/
theorem delete
    {primitives : Primitives}
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Observation primitives nextTrace) :
    DeadCodeTrace.Observation primitives
      (DeadCodeTrace.delete
        (objectId := objectId) nextTrace) where
  simulate := by
    intro joins left right leftResult hstates hsource
    obtain ⟨value, left', hvalue, hstep, hcontinuation⟩ :=
      (Exec.delete_iff
        (model primitives.withConcreteBoxing)
        joins left objectId sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (afterNext.insert objectId) objectId :=
      UsedLocalDecls.live_insert_self afterNext objectId
    have hrightValue :
        right.read objectId = some value :=
      (hstates.read_eq objectId hobjectLive).symm.trans hvalue
    obtain ⟨right', hrightStep, hafterStep⟩ :=
      hlaws.delete hstates hstep
    have hafter :
        State.AgreesOnUsed afterNext left' right' :=
      State.AgreesOnUsed.mono
        (UsedLocalDecls.insert_extends afterNext objectId) hafterStep
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.delete_iff
          (model primitives.withConcreteBoxing)
          joins right objectId targetNext rightResult).mpr
            ⟨value, right', hrightValue, hrightStep, htargetNext⟩,
        hagrees⟩

end DeadCodeTrace.Observation

/--
Simulation of `source` by `target` under states that agree on `finish` and `ambient` and
join environments compatible on `finish`: every source execution has a target execution
whose result is related to the source result by `result`.
The `simulate` fields of `DeadCodeTrace.EnvObservation` and
`DeadCodeTrace.ProtectedObservation` are this property for
`ExecResult.AgreesOnUsed primitives start` and
`ExecResult.AgreesOnUsedOr primitives start ambient`.
-/
abbrev DeadCodeTrace.EnvSimulation
    (primitives : Primitives)
    (ambient : FVarId → Prop)
    (finish : UsedLocalDecls)
    (source target : Code .impure)
    (result :
      ExecResult (model primitives.withConcreteBoxing) →
        ExecResult (model primitives.withConcreteBoxing) → Prop) : Prop :=
  ∀ {sourceJoins targetJoins : JoinEnv}
    {left right : State}
    {leftResult :
      ExecResult (model primitives.withConcreteBoxing)},
    JoinEnv.DeadCompatibleOnUsed
        finish sourceJoins targetJoins →
      State.AgreesOnUsedOr finish ambient left right →
      Exec (model primitives.withConcreteBoxing)
        sourceJoins left source leftResult →
      ∃ rightResult,
        Exec (model primitives.withConcreteBoxing)
            targetJoins right target rightResult ∧
          result leftResult rightResult

namespace DeadCodeTrace.EnvSimulation

variable {primitives : Primitives} {ambient : FVarId → Prop}
  {afterNext : UsedLocalDecls} {sourceNext targetNext : Code .impure}
  {result :
    ExecResult (model primitives.withConcreteBoxing) →
      ExecResult (model primitives.withConcreteBoxing) → Prop}

/--
Retaining one state-neutral let `decl` turns a simulation of `sourceNext` by `targetNext`
from `afterNext` into one of `.let decl sourceNext` by `.let decl targetNext` from
`deadCollectLetValue afterNext decl.value`, for the same result relation.
-/
theorem keepLetStateNeutral
    {decl : LetDecl .impure}
    (hnext :
      DeadCodeTrace.EnvSimulation primitives ambient afterNext
        sourceNext targetNext result)
    (hneutral : LetValue.StateNeutral decl.value) :
    DeadCodeTrace.EnvSimulation primitives ambient
      (deadCollectLetValue afterNext decl.value)
      (.let decl sourceNext) (.let decl targetNext) result := by
  intro sourceJoins targetJoins left right leftResult
    hjoins hstates hsource
  obtain ⟨left', value, heval, hcontinuation⟩ :=
    (Exec.let_iff
      (model primitives.withConcreteBoxing)
      sourceJoins left decl sourceNext leftResult).mp hsource
  have hrightEval :
      EvalLet (model primitives.withConcreteBoxing)
        right decl.type decl.value right value :=
    hstates.forgetProtected.evalLet_stateNeutral
      (deadCollectLetValue_live afterNext decl.value)
      hneutral heval
  have hleftEq :=
    EvalLet.state_eq_of_stateNeutral hneutral heval
  subst left'
  obtain ⟨rightResult, htargetNext, hagrees⟩ :=
    hnext
      (hjoins.mono
        (deadCollectLetValue_extends afterNext decl.value))
      ((hstates.monoUsed
        (deadCollectLetValue_extends
          afterNext decl.value)).write decl.fvarId value)
      hcontinuation
  exact
    ⟨rightResult,
      (Exec.let_iff
        (model primitives.withConcreteBoxing)
        targetJoins right decl targetNext rightResult).mpr
          ⟨right, value, hrightEval, htargetNext⟩,
      hagrees⟩

/--
Eliminating one state-neutral let `decl` whose binder is unused by `afterNext` and
excluded from `ambient` turns a simulation of `sourceNext` by `targetNext` from
`afterNext` into one of `.let decl sourceNext` by `targetNext`, for the same result
relation.
-/
theorem eraseLetStateNeutral
    {decl : LetDecl .impure}
    (hnext :
      DeadCodeTrace.EnvSimulation primitives ambient afterNext
        sourceNext targetNext result)
    (hunused : afterNext.contains decl.fvarId = false)
    (hneutral : LetValue.StateNeutral decl.value)
    (hambient :
      ∀ candidateId, ambient candidateId →
        candidateId.name ≠ decl.fvarId.name) :
    DeadCodeTrace.EnvSimulation primitives ambient afterNext
      (.let decl sourceNext) targetNext result := by
  intro sourceJoins targetJoins left right leftResult
    hjoins hstates hsource
  obtain ⟨left', value, heval, hcontinuation⟩ :=
    (Exec.let_iff
      (model primitives.withConcreteBoxing)
      sourceJoins left decl sourceNext leftResult).mp hsource
  have hleftEq :=
    EvalLet.state_eq_of_stateNeutral hneutral heval
  subst left'
  exact
    hnext hjoins
      (hstates.writeLeft decl.fvarId value
        (UsedLocalDecls.excludesName_of_not_contains hunused)
        hambient)
      hcontinuation

/--
Eliminating one join `decl` absent from `afterNext` turns a simulation of `sourceNext` by
`targetNext` into one of `.jp decl sourceNext` by `targetNext`, for the same result
relation.
-/
theorem eraseJoin
    {decl : FunDecl .impure}
    (hnext :
      DeadCodeTrace.EnvSimulation primitives ambient afterNext
        sourceNext targetNext result)
    (hdead : afterNext.contains decl.fvarId = false) :
    DeadCodeTrace.EnvSimulation primitives ambient afterNext
      (.jp decl sourceNext) targetNext result := by
  intro sourceJoins targetJoins left right leftResult
    hjoins hstates hsource
  exact
    hnext (hjoins.insertSourceDead decl hdead) hstates
      ((Exec.joinPoint_iff
        (model primitives.withConcreteBoxing)
        sourceJoins left decl sourceNext leftResult).mp hsource)

/--
Retaining one instruction `code` that reads `objectId` and takes one `step` on its value,
where `step` transports across every state agreement, turns a simulation of `sourceNext`
by `targetNext` from `afterNext` into one of `code sourceNext` by `code targetNext` from
`afterNext.insert objectId`, for the same result relation.
-/
theorem keepObjectStep
    {objectId : FVarId}
    {code : Code .impure → Code .impure}
    {step : Value → State → State → Prop}
    (hexec :
      ∀ joins state next
        (result : ExecResult (model primitives.withConcreteBoxing)),
        Exec (model primitives.withConcreteBoxing)
            joins state (code next) result ↔
          ∃ value state',
            (model primitives.withConcreteBoxing).read
                state objectId = some value ∧
              step value state state' ∧
              Exec (model primitives.withConcreteBoxing)
                joins state' next result)
    (hstep :
      ∀ {live : FVarId → Prop} {value : Value}
        {left right left' : State},
        State.AgreesOn live left right →
          step value left left' →
          ∃ right', step value right right' ∧
            State.AgreesOn live left' right')
    (hnext :
      DeadCodeTrace.EnvSimulation primitives ambient afterNext
        sourceNext targetNext result) :
    DeadCodeTrace.EnvSimulation primitives ambient
      (afterNext.insert objectId)
      (code sourceNext) (code targetNext) result := by
  intro sourceJoins targetJoins left right leftResult
    hjoins hstates hsource
  obtain ⟨value, left', hvalue, hleftStep, hcontinuation⟩ :=
    (hexec sourceJoins left sourceNext leftResult).mp hsource
  have hrightValue :
      right.read objectId = some value :=
    (hstates.read_eq objectId
      (Or.inl (UsedLocalDecls.live_insert_self afterNext objectId))).symm.trans
      hvalue
  obtain ⟨right', hrightStep, hafter⟩ := hstep hstates hleftStep
  obtain ⟨rightResult, htargetNext, hagrees⟩ :=
    hnext
      (hjoins.mono (UsedLocalDecls.insert_extends afterNext objectId))
      (State.AgreesOnUsedOr.monoUsed (after := afterNext.insert objectId)
        hafter (UsedLocalDecls.insert_extends afterNext objectId))
      hcontinuation
  exact
    ⟨rightResult,
      (hexec targetJoins right targetNext rightResult).mpr
        ⟨value, right', hrightValue, hrightStep, htargetNext⟩,
      hagrees⟩

/--
Retaining one field write `code` that reads the live `objectId` and `valueId` and takes one
`step`, where `step` transports across every state agreement, turns a simulation of
`sourceNext` by `targetNext` from `afterNext` into one of `code sourceNext` by
`code targetNext` from `afterNext.insert valueId`, for the same result relation.
-/
theorem keepFieldWrite
    {objectId valueId : FVarId}
    {code : Code .impure → Code .impure}
    {step : Value → Value → State → State → Prop}
    (hexec :
      ∀ joins state next
        (result : ExecResult (model primitives.withConcreteBoxing)),
        Exec (model primitives.withConcreteBoxing)
            joins state (code next) result ↔
          ∃ object value state',
            (model primitives.withConcreteBoxing).read
                state objectId = some object ∧
              (model primitives.withConcreteBoxing).read
                state valueId = some value ∧
              step object value state state' ∧
              Exec (model primitives.withConcreteBoxing)
                joins state' next result)
    (hstep :
      ∀ {live : FVarId → Prop} {object value : Value}
        {left right left' : State},
        State.AgreesOn live left right →
          step object value left left' →
          ∃ right', step object value right right' ∧
            State.AgreesOn live left' right')
    (hlive : afterNext.contains objectId = true)
    (hnext :
      DeadCodeTrace.EnvSimulation primitives ambient afterNext
        sourceNext targetNext result) :
    DeadCodeTrace.EnvSimulation primitives ambient
      (afterNext.insert valueId)
      (code sourceNext) (code targetNext) result := by
  intro sourceJoins targetJoins left right leftResult
    hjoins hstates hsource
  obtain ⟨object, fieldValue, left',
      hobject, hvalue, hleftSet, hcontinuation⟩ :=
    (hexec sourceJoins left sourceNext leftResult).mp hsource
  have hrightObject :
      right.read objectId = some object :=
    (hstates.read_eq objectId
      (Or.inl (UsedLocalDecls.live_insert_of_live hlive))).symm.trans hobject
  have hrightValue :
      right.read valueId = some fieldValue :=
    (hstates.read_eq valueId
      (Or.inl (UsedLocalDecls.live_insert_self afterNext valueId))).symm.trans
      hvalue
  obtain ⟨right', hrightSet, hafter⟩ := hstep hstates hleftSet
  obtain ⟨rightResult, htargetNext, hagrees⟩ :=
    hnext
      (hjoins.mono (UsedLocalDecls.insert_extends afterNext valueId))
      (State.AgreesOnUsedOr.monoUsed (after := afterNext.insert valueId)
        hafter (UsedLocalDecls.insert_extends afterNext valueId))
      hcontinuation
  exact
    ⟨rightResult,
      (hexec targetJoins right targetNext rightResult).mpr
        ⟨object, fieldValue, right',
          hrightObject, hrightValue, hrightSet, htargetNext⟩,
      hagrees⟩

end DeadCodeTrace.EnvSimulation

/--
Protected observation implies environment-aware observation: the protected result
agreement on `start` and `ambient` gives the result agreement on `start`.
-/
theorem DeadCodeTrace.ProtectedObservation.toEnvObservation
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (htrace :
      DeadCodeTrace.ProtectedObservation primitives ambient trace) :
    DeadCodeTrace.EnvObservation primitives ambient trace where
  simulate hjoins hstates hsource := by
    obtain ⟨rightResult, htarget, hagrees⟩ :=
      htrace.simulate hjoins hstates hsource
    exact ⟨rightResult, htarget, hagrees.forgetProtected⟩

namespace DeadCodeTrace.EnvObservation

/--
Environment-aware observation implies ordinary dead-elimination refinement by
using one join environment on both sides and no ambient protected locals.
-/
theorem refinement
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (htrace :
      DeadCodeTrace.EnvObservation primitives
        (fun _ => False) trace) :
    DeadEliminationRefinement primitives source target where
  simulate := by
    intro joins state referenceResult sourceResult hrelated hsource
    obtain ⟨targetResult, htarget, hagrees⟩ :=
      htrace.simulate
        (JoinEnv.DeadCompatibleOnUsed.refl finish joins)
        (State.AgreesOn.refl state)
        hsource
    exact
      ⟨targetResult, htarget,
        hrelated.transportTargetAgrees hagrees⟩

/--
Retaining one state-neutral let preserves live join-environment compatibility
and every ambient local protected by the enclosing join scope.
-/
theorem keepLetStateNeutral
    {primitives : Primitives} {ambient : FVarId → Prop} {start afterNext : UsedLocalDecls}
    {decl : LetDecl .impure} {sourceNext targetNext : Code .impure}
    {nextTrace : DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.EnvObservation primitives ambient nextTrace)
    (hkeep : afterNext.contains decl.fvarId = true ∨ deadLetValueSafeToElim decl.value = false)
    (hneutral : LetValue.StateNeutral decl.value) :
    DeadCodeTrace.EnvObservation primitives ambient (DeadCodeTrace.keepLet nextTrace hkeep) :=
  ⟨DeadCodeTrace.EnvSimulation.keepLetStateNeutral hnext.simulate hneutral⟩

/--
Eliminating one state-neutral let preserves ambient locals when its binder
name is excluded from the ambient predicate.
-/
theorem eraseLetStateNeutral
    {primitives : Primitives} {ambient : FVarId → Prop} {start afterNext : UsedLocalDecls}
    {decl : LetDecl .impure} {sourceNext targetNext : Code .impure}
    {nextTrace : DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.EnvObservation primitives ambient nextTrace)
    (hunused : afterNext.contains decl.fvarId = false)
    (hsafe : deadLetValueSafeToElim decl.value = true)
    (hneutral : LetValue.StateNeutral decl.value)
    (hambient : ∀ candidateId, ambient candidateId → candidateId.name ≠ decl.fvarId.name) :
    DeadCodeTrace.EnvObservation primitives ambient
      (DeadCodeTrace.eraseLet nextTrace hunused hsafe) :=
  ⟨DeadCodeTrace.EnvSimulation.eraseLetStateNeutral hnext.simulate hunused hneutral hambient⟩

/--
An eliminated join is unobservable when its identifier is absent from the
continuation's live set.
-/
theorem eraseJoin
    {primitives : Primitives} {ambient : FVarId → Prop} {start finish : UsedLocalDecls}
    {decl : FunDecl .impure} {sourceNext targetNext : Code .impure}
    {nextTrace : DeadCodeTrace start sourceNext finish targetNext}
    (hnext : DeadCodeTrace.EnvObservation primitives ambient nextTrace)
    (hdead : finish.contains decl.fvarId = false) :
    DeadCodeTrace.EnvObservation primitives ambient (DeadCodeTrace.eraseJoin nextTrace hdead) :=
  ⟨DeadCodeTrace.EnvSimulation.eraseJoin hnext.simulate hdead⟩

end DeadCodeTrace.EnvObservation

namespace DeadCodeTrace.ProtectedObservation

/--
Protected observation with no captured ambient locals implies the ordinary
dead-elimination refinement.
-/
theorem refinement
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (htrace :
      DeadCodeTrace.ProtectedObservation primitives
        (fun _ => False) trace) :
    DeadEliminationRefinement primitives source target :=
  htrace.toEnvObservation.refinement

/--
Returns preserve both the exact live set and every ambient local
protected by the enclosing retained-join scope.
-/
theorem «return»
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start : UsedLocalDecls}
    {fvarId : FVarId} :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.return
        (start := start) (fvarId := fvarId)) where
  simulate := by
    intro sourceJoins targetJoins left right leftResult
      _ hstates hsource
    obtain ⟨value, hread, rfl⟩ :=
      (Exec.return_iff
        (model primitives.withConcreteBoxing)
        sourceJoins left fvarId _).mp hsource
    have hrightRead :
        right.read fvarId = some value :=
      (hstates.read_eq fvarId
        (Or.inl
          (UsedLocalDecls.live_insert_self start fvarId))).symm.trans hread
    exact
      ⟨.returned value right,
        .return hrightRead,
        .returned
          (hstates.monoUsed
            (UsedLocalDecls.insert_extends start fvarId))⟩

/--
Unreachable code preserves every live and ambient state
observation.
-/
theorem unreachable
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start : UsedLocalDecls}
    {type : Expr} :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.unreachable
        (start := start) (type := type)) where
  simulate := by
    intro sourceJoins targetJoins left right leftResult
      _ hstates hsource
    have hresult :
        leftResult = .unreachable left :=
      (Exec.unreachable_iff
        (model primitives.withConcreteBoxing)
        sourceJoins left type leftResult).mp hsource
    subst leftResult
    exact
      ⟨.unreachable right, .unreachable,
        .unreachable hstates⟩

/--
Retaining one state-neutral let transports its evaluation and preserves every
ambient local protected by retained join bodies.
-/
theorem keepLetStateNeutral
    {primitives : Primitives} {ambient : FVarId → Prop} {start afterNext : UsedLocalDecls}
    {decl : LetDecl .impure} {sourceNext targetNext : Code .impure}
    {nextTrace : DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.ProtectedObservation primitives ambient nextTrace)
    (hkeep : afterNext.contains decl.fvarId = true ∨ deadLetValueSafeToElim decl.value = false)
    (hneutral : LetValue.StateNeutral decl.value) :
    DeadCodeTrace.ProtectedObservation primitives ambient (DeadCodeTrace.keepLet nextTrace hkeep) :=
  ⟨DeadCodeTrace.EnvSimulation.keepLetStateNeutral hnext.simulate hneutral⟩

/--
Eliminating one state-neutral let preserves ambient locals when its binder is
excluded from the protected predicate.
-/
theorem eraseLetStateNeutral
    {primitives : Primitives} {ambient : FVarId → Prop} {start afterNext : UsedLocalDecls}
    {decl : LetDecl .impure} {sourceNext targetNext : Code .impure}
    {nextTrace : DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.ProtectedObservation primitives ambient nextTrace)
    (hunused : afterNext.contains decl.fvarId = false)
    (hsafe : deadLetValueSafeToElim decl.value = true)
    (hneutral : LetValue.StateNeutral decl.value)
    (hambient : ∀ candidateId, ambient candidateId → candidateId.name ≠ decl.fvarId.name) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.eraseLet nextTrace hunused hsafe) :=
  ⟨DeadCodeTrace.EnvSimulation.eraseLetStateNeutral hnext.simulate hunused hneutral hambient⟩

/--
Retaining one object-field write preserves both continuation liveness and
every ambient local protected by retained join bodies.
-/
theorem keepObjectSet
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {index : Nat} {value : Arg .impure}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext :
      DeadCodeTrace.ProtectedObservation primitives ambient nextTrace)
    (hlive : afterNext.contains objectId = true) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.keepObjectSet
        (objectId := objectId) (index := index) (value := value)
        nextTrace hlive) where
  simulate := by
    intro sourceJoins targetJoins left right leftResult
      hjoins hstates hsource
    obtain ⟨object, fieldValue, left',
        hobject, hvalue, hset, hcontinuation⟩ :=
      (Exec.objectSet_iff
        (model primitives.withConcreteBoxing)
        sourceJoins left objectId index value
        sourceNext leftResult).mp hsource
    have hobjectLive :
        UsedLocalDecls.Live
          (deadCollectArg afterNext value) objectId :=
      deadCollectArg_extends afterNext value objectId hlive
    have hrightObject :
        right.read objectId = some object :=
      (hstates.read_eq objectId (Or.inl hobjectLive)).symm.trans hobject
    have hrightValue :
        EvalArg (model primitives.withConcreteBoxing)
          right value fieldValue :=
      hstates.forgetProtected.evalArg
        (deadCollectArg_live afterNext value) hvalue
    obtain ⟨right', hrightSet, hafterSet⟩ :=
      hstates.objectSet hset
    have hafterFull :
        State.AgreesOnUsedOr
          (deadCollectArg afterNext value) ambient left' right' :=
      hafterSet
    have hafter :
        State.AgreesOnUsedOr afterNext ambient left' right' :=
      hafterFull.monoUsed
        (deadCollectArg_extends afterNext value)
    obtain ⟨rightResult, htargetNext, hagrees⟩ :=
      hnext.simulate
        (hjoins.mono
          (deadCollectArg_extends afterNext value))
        hafter hcontinuation
    exact
      ⟨rightResult,
        (Exec.objectSet_iff
          (model primitives.withConcreteBoxing)
          targetJoins right objectId index value
          targetNext rightResult).mpr
            ⟨object, fieldValue, right',
              hrightObject, hrightValue, hrightSet, htargetNext⟩,
        hagrees⟩

/--
Retaining one machine-word write preserves both continuation liveness and
every ambient local protected by retained join bodies.
-/
theorem keepUSizeSet
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId valueId : FVarId} {index : Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext :
      DeadCodeTrace.ProtectedObservation primitives ambient nextTrace)
    (hlive : afterNext.contains objectId = true) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.keepUSizeSet
        (objectId := objectId) (index := index) (valueId := valueId)
        nextTrace hlive) :=
  ⟨DeadCodeTrace.EnvSimulation.keepFieldWrite
    (fun joins state next result =>
      Exec.usizeSet_iff _ joins state objectId index valueId next result)
    (fun hstates hset => hstates.usizeSet hset) hlive hnext.simulate⟩

/--
Retaining one scalar-byte write preserves both continuation liveness and
every ambient local protected by retained join bodies.
-/
theorem keepScalarSet
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId valueId : FVarId} {index offset : Nat} {type : Expr}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext :
      DeadCodeTrace.ProtectedObservation primitives ambient nextTrace)
    (hlive : afterNext.contains objectId = true) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.keepScalarSet
        (objectId := objectId) (index := index) (offset := offset)
        (valueId := valueId) (type := type) nextTrace hlive) :=
  ⟨DeadCodeTrace.EnvSimulation.keepFieldWrite
    (fun joins state next result =>
      Exec.scalarSet_iff _ joins state objectId index offset valueId type
        next result)
    (fun hstates hset => hstates.scalarSet hset) hlive hnext.simulate⟩

/--
Retaining one constructor-tag write preserves both continuation liveness and
every ambient local protected by retained join bodies.
-/
theorem setTag
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {tag : Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext :
      DeadCodeTrace.ProtectedObservation primitives ambient nextTrace) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.setTag
        (objectId := objectId) (tag := tag) nextTrace) :=
  ⟨DeadCodeTrace.EnvSimulation.keepObjectStep
    (fun joins state next result =>
      Exec.setTag_iff _ joins state objectId tag next result)
    (fun hstates hset => hstates.setTag hset) hnext.simulate⟩

/--
Retaining one reference-count increment preserves both continuation liveness
and every ambient local protected by retained join bodies.
-/
theorem increment
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {count : Nat}
    {check isPersistent : Bool}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext :
      DeadCodeTrace.ProtectedObservation primitives ambient nextTrace) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.increment
        (objectId := objectId) (count := count)
        (check := check) (persistent := isPersistent) nextTrace) :=
  ⟨DeadCodeTrace.EnvSimulation.keepObjectStep
    (fun joins state next result =>
      Exec.increment_iff _ joins state objectId count check isPersistent
        next result)
    (fun hstates hstep => hstates.increment hstep) hnext.simulate⟩

/--
Retaining one decrement preserves both continuation liveness and every ambient
local protected by retained join bodies.
-/
theorem decrement
    {primitives : Primitives}
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    {ambient : FVarId → Prop}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {count : Nat}
    {check isPersistent : Bool} {objects : Option Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext :
      DeadCodeTrace.ProtectedObservation primitives ambient nextTrace) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.decrement
        (objectId := objectId) (count := count)
        (check := check) (persistent := isPersistent)
        (objects := objects) nextTrace) :=
  ⟨DeadCodeTrace.EnvSimulation.keepObjectStep
    (fun joins state next result =>
      Exec.decrement_iff _ joins state objectId count check isPersistent
        objects next result)
    (fun hstates hstep => hlaws.decrement hstates hstep) hnext.simulate⟩

/--
Retaining one direct deletion preserves both continuation liveness and every
ambient local protected by retained join bodies.
-/
theorem delete
    {primitives : Primitives}
    (hlaws : Primitives.ReferenceEffectObservation primitives)
    {ambient : FVarId → Prop}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext :
      DeadCodeTrace.ProtectedObservation primitives ambient nextTrace) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.delete
        (objectId := objectId) nextTrace) :=
  ⟨DeadCodeTrace.EnvSimulation.keepObjectStep
    (fun joins state next result =>
      Exec.delete_iff _ joins state objectId next result)
    (fun hstates hstep => hlaws.delete hstates hstep) hnext.simulate⟩

/--
Case analysis preserves live and ambient observations when every
alternative carries its exact protected observation.
-/
theorem cases
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start afterAlts : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {typeName : Name} {resultType : Expr} {discr : FVarId}
    {altsTrace :
      DeadAltsTrace start sourceAlts afterAlts targetAlts}
    (resources :
      DeadAltsTrace.ProtectedResources
        primitives ambient altsTrace) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.cases
        (typeName := typeName) (resultType := resultType)
        (discr := discr) altsTrace) where
  simulate := by
    intro sourceJoins targetJoins left right leftResult
      hjoins hstates hsource
    obtain
      ⟨discrValue, tag, sourceBody,
        hdiscr, htag, hselect, hbodyExec⟩ :=
      (Exec.cases_iff
        (model primitives.withConcreteBoxing)
        sourceJoins left
        (.mk typeName resultType discr sourceAlts.toArray)
        leftResult).mp hsource
    have hdiscrLive :
        UsedLocalDecls.Live (afterAlts.insert discr) discr :=
      UsedLocalDecls.live_insert_self afterAlts discr
    have hrightDiscr :
        right.read discr = some discrValue :=
      (hstates.read_eq discr (Or.inl hdiscrLive)).symm.trans hdiscr
    have hrightTag :
        (model primitives.withConcreteBoxing).tag discrValue right =
          some tag := by
      change discrValue.caseTag? right = some tag
      rw [← hstates.caseTag?_eq discrValue]
      exact htag
    obtain
      ⟨bodyStart, bodyFinish, targetBody, bodyTrace,
        htargetSelect, hbodyObservation, hstart, hfinish⟩ :=
      resources.selectAlt?_some hselect
    have hfinishToCase :
        UsedLocalDecls.Extends
          bodyFinish (afterAlts.insert discr) :=
      hfinish.trans
        (UsedLocalDecls.insert_extends afterAlts discr)
    obtain ⟨rightResult, htargetBody, hagrees⟩ :=
      hbodyObservation.simulate
        (hjoins.mono hfinishToCase)
        (hstates.monoUsed hfinishToCase)
        hbodyExec
    exact
      ⟨rightResult,
        (Exec.cases_iff
          (model primitives.withConcreteBoxing)
          targetJoins right
          (.mk typeName resultType discr targetAlts.toArray)
          rightResult).mpr
            ⟨discrValue, tag, targetBody,
              hrightDiscr, hrightTag, htargetSelect,
              htargetBody⟩,
        hagrees.monoUsed hstart⟩

/--
An eliminated join preserves protected observation when its identifier is
absent from the continuation's exact live set.
-/
theorem eraseJoin
    {primitives : Primitives} {ambient : FVarId → Prop} {start finish : UsedLocalDecls}
    {decl : FunDecl .impure} {sourceNext targetNext : Code .impure}
    {nextTrace : DeadCodeTrace start sourceNext finish targetNext}
    (hnext : DeadCodeTrace.ProtectedObservation primitives ambient nextTrace)
    (hdead : finish.contains decl.fvarId = false) :
    DeadCodeTrace.ProtectedObservation primitives ambient
      (DeadCodeTrace.eraseJoin nextTrace hdead) :=
  ⟨DeadCodeTrace.EnvSimulation.eraseJoin hnext.simulate hdead⟩

end DeadCodeTrace.ProtectedObservation

namespace DeadCodeTrace.EnvObservation

/--
Returns are environment independent and preserve every ambient
local protected by the enclosing join scope.
-/
theorem «return»
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start : UsedLocalDecls}
    {fvarId : FVarId} :
    DeadCodeTrace.EnvObservation primitives ambient
      (DeadCodeTrace.return
        (start := start) (fvarId := fvarId)) :=
  DeadCodeTrace.ProtectedObservation.«return».toEnvObservation

/--
Unreachable code is environment independent and preserves the
ordinary live-state observation.
-/
theorem unreachable
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start : UsedLocalDecls}
    {type : Expr} :
    DeadCodeTrace.EnvObservation primitives ambient
      (DeadCodeTrace.unreachable
        (start := start) (type := type)) :=
  DeadCodeTrace.ProtectedObservation.unreachable.toEnvObservation

end DeadCodeTrace.EnvObservation

end Runtime

end LeanCodegen
