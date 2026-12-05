/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.ElimDead.Join
import LeanCodegen.Passes.ElimDead.Primitive

/-!
# Result agreement and retained-join simulation

How execution results of source code and dead-local-eliminated code are compared, and
the nonrecursive mechanics of retained joins. `ExecResult.AgreesOnUsed` requires
identical returned values and final states that agree on a used-local set;
`ExecResult.AgreesOnUsedOr` also protects the ambient locals captured by retained join
bodies, and can forget or weaken those components.

`DeadCodeTrace.simulateFreshClosedJoinOnUsedOr` simulates a retained join point in a fresh
closed lexical environment, indexed by the joins that are live or captured, given a
callback for its join body: it inserts the body certificate into both join environments
and weakens the result back to the caller's predicate. `ExplicitExecResultsRelated.transportTargetAgrees` makes the
explicit-boxing result relation stable under this observation equivalence.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
Two execution results agree on every observation selected by a
used-local set.

Returned values are identical. Final states may differ only in locals outside
the selected set.
-/
inductive ExecResult.AgreesOnUsed
    (primitives : Primitives)
    (used : UsedLocalDecls) :
    ExecResult (model primitives.withConcreteBoxing) →
      ExecResult (model primitives.withConcreteBoxing) → Prop where
  | returned
      (hstates : State.AgreesOnUsed used left right) :
      ExecResult.AgreesOnUsed primitives used
        (.returned value left) (.returned value right)
  | unreachable
      (hstates : State.AgreesOnUsed used left right) :
      ExecResult.AgreesOnUsed primitives used
        (.unreachable left) (.unreachable right)

/--
Two execution results preserve both the live set and every ambient
local captured by retained join bodies.

This strengthens `ExecResult.AgreesOnUsed` only at returned states. The
unreachable case still records the final state relation so recursive
control-flow proofs can continue to transport heap and captured-local
invariants uniformly.
-/
inductive ExecResult.AgreesOnUsedOr
    (primitives : Primitives)
    (used : UsedLocalDecls)
    (ambient : FVarId → Prop) :
    ExecResult (model primitives.withConcreteBoxing) →
      ExecResult (model primitives.withConcreteBoxing) → Prop where
  | returned
      (hstates :
        State.AgreesOnUsedOr used ambient left right) :
      ExecResult.AgreesOnUsedOr primitives used ambient
        (.returned value left) (.returned value right)
  | unreachable
      (hstates :
        State.AgreesOnUsedOr used ambient left right) :
      ExecResult.AgreesOnUsedOr primitives used ambient
        (.unreachable left) (.unreachable right)

namespace ExecResult.AgreesOnUsedOr

/-- Forgetting captured ambient locals recovers ordinary result agreement. -/
theorem forgetProtected
    {primitives : Primitives}
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right :
      ExecResult (model primitives.withConcreteBoxing)}
    (hagrees :
      ExecResult.AgreesOnUsedOr primitives used ambient left right) :
    ExecResult.AgreesOnUsed primitives used left right := by
  cases hagrees with
  | returned hstates =>
      exact .returned hstates.forgetProtected
  | unreachable hstates =>
      exact .unreachable hstates.forgetProtected

/--
Agreement on a larger live set implies agreement on a smaller set
while retaining every captured ambient local.
-/
theorem monoUsed
    {primitives : Primitives}
    {before after : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right :
      ExecResult (model primitives.withConcreteBoxing)}
    (hagrees :
      ExecResult.AgreesOnUsedOr primitives after ambient left right)
    (hlive :
      ∀ fvarId, UsedLocalDecls.Live before fvarId →
        UsedLocalDecls.Live after fvarId) :
    ExecResult.AgreesOnUsedOr primitives before ambient left right := by
  cases hagrees with
  | returned hstates =>
      exact .returned (hstates.monoUsed hlive)
  | unreachable hstates =>
      exact .unreachable (hstates.monoUsed hlive)

/--
Result agreement on one live set covers another when every requested
identifier is either still live or protected by the ambient predicate.
-/
theorem monoCovered
    {primitives : Primitives}
    {before after : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {left right :
      ExecResult (model primitives.withConcreteBoxing)}
    (hagrees :
      ExecResult.AgreesOnUsedOr primitives after ambient left right)
    (hcovered :
      ∀ fvarId, UsedLocalDecls.Live before fvarId →
        UsedLocalDecls.Live after fvarId ∨ ambient fvarId) :
    ExecResult.AgreesOnUsedOr primitives before ambient left right := by
  cases hagrees with
  | returned hstates =>
      exact .returned (hstates.monoCovered hcovered)
  | unreachable hstates =>
      exact .unreachable (hstates.monoCovered hcovered)

end ExecResult.AgreesOnUsedOr

/--
Retained-join mechanics for the live-or-captured environment invariant.

The inserted declaration stores the exact body certificate together with the
stable live and captured bounds required by every later dynamic jump.
-/
theorem DeadCodeTrace.simulateFreshClosedJoinOnUsedOr
    (primitives : Primitives)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {observed : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {start afterNext finish : UsedLocalDecls}
    {joinId : FVarId}
    {binderName : Name}
    {params : Array (Param .impure)}
    {type : Expr}
    {sourceBody targetBody sourceNext targetNext : Code .impure}
    {sourceJoins targetJoins : JoinEnv}
    {left right : State}
    {leftResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hnextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext)
    (hbody :
      DeadCodeTrace afterNext sourceBody finish targetBody)
    (hbodyCertificate :
      DeadCodeTrace.ClosedCertificate primitives globals limits
        (_scope := scope.addParams params.toList) hbody)
    (hbodyFresh :
      hbodyCertificate.AmbientFresh ambient)
    (hobservedCovered :
      ∀ fvarId, UsedLocalDecls.Live observed fvarId →
        UsedLocalDecls.Live start fvarId ∨ ambient fvarId)
    (hfinishProtected :
      ∀ fvarId, UsedLocalDecls.Live finish fvarId →
        ambient fvarId)
    (hcapturedProtected :
      ∀ fvarId, hbody.Captured fvarId →
        ambient fvarId)
    (hjoins :
      JoinEnv.DeadFreshClosedOnUsedOr
        primitives globals limits observed ambient finish
        sourceJoins targetJoins)
    (hstates :
      State.AgreesOnUsedOr finish ambient left right)
    (hsource :
      Exec (model primitives.withConcreteBoxing)
        sourceJoins left
        (.jp
          (.mk joinId binderName params type sourceBody)
          sourceNext)
        leftResult)
    (hrecurse :
      JoinEnv.DeadFreshClosedOnUsedOr
          primitives globals limits observed ambient afterNext
          (sourceJoins.insert
            (.mk joinId binderName params type sourceBody))
          (targetJoins.insert
            (.mk joinId binderName params type targetBody)) →
        State.AgreesOnUsedOr afterNext ambient left right →
        Exec (model primitives.withConcreteBoxing)
          (sourceJoins.insert
            (.mk joinId binderName params type sourceBody))
          left sourceNext leftResult →
        ∃ rightResult,
          Exec (model primitives.withConcreteBoxing)
              (targetJoins.insert
                (.mk joinId binderName params type targetBody))
              right targetNext rightResult ∧
            ExecResult.AgreesOnUsedOr primitives observed ambient
              leftResult rightResult) :
    ∃ rightResult,
      Exec (model primitives.withConcreteBoxing)
          targetJoins right
          (.jp
            (.mk joinId binderName params type targetBody)
            targetNext)
          rightResult ∧
        ExecResult.AgreesOnUsedOr primitives observed ambient
          leftResult rightResult := by
  have hsourceNext :
      Exec (model primitives.withConcreteBoxing)
        (sourceJoins.insert
          (.mk joinId binderName params type sourceBody))
        left sourceNext leftResult :=
    (Exec.joinPoint_iff
      (model primitives.withConcreteBoxing)
      sourceJoins left
      (.mk joinId binderName params type sourceBody)
      sourceNext leftResult).mp hsource
  have hnextStates :
      State.AgreesOnUsedOr afterNext ambient left right :=
    hstates.monoUsed hbody.extends
  have hnextJoins :
      JoinEnv.DeadFreshClosedOnUsedOr
        primitives globals limits observed ambient afterNext
        (sourceJoins.insert
          (.mk joinId binderName params type sourceBody))
        (targetJoins.insert
          (.mk joinId binderName params type targetBody)) :=
    JoinEnv.DeadFreshClosedOnUsedOr.insertCertificate
      (hjoins.monoUsed hbody.extends)
      hbody hbodyCertificate hbodyFresh
      (fun fvarId hlive =>
        (hobservedCovered fvarId hlive).elim
          (fun hstart =>
            Or.inl (hnextTrace.extends fvarId hstart))
          Or.inr)
      hfinishProtected hcapturedProtected
  obtain ⟨rightResult, htargetNext, hresults⟩ :=
    hrecurse hnextJoins hnextStates hsourceNext
  exact
    ⟨rightResult, .joinPoint htargetNext, hresults⟩

/--
The explicit-boxing final-result relation is stable under dead-local
observation equivalence on its target execution.
-/
theorem ExplicitExecResultsRelated.transportTargetAgrees
    {primitives : Primitives}
    {used : UsedLocalDecls}
    {referenceResult leftResult rightResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hrelated :
      ExplicitExecResultsRelated primitives
        referenceResult leftResult)
    (hagrees :
      ExecResult.AgreesOnUsed primitives used leftResult rightResult) :
    ExplicitExecResultsRelated primitives
      referenceResult rightResult := by
  obtain ⟨hrelation⟩ := hrelated
  cases hrelation with
  | @returned source target sourceValue targetValue
      targetType context hpost hvalue =>
      cases hagrees with
      | @returned left right value hstates =>
          have hvalue' :
              ExplicitValueRelation primitives.byteOrder
                right
                (ExplicitStateRelation.forgetTargetLocals
                  hpost hstates).embedding
                targetType
                sourceValue targetValue :=
            hvalue.transport
              (ExplicitStateRelation.forgetTargetLocals_extends
                hpost hstates)
              (by
                intro address object hlookup
                simpa [← hstates.heap_eq] using hlookup)
          exact
            ⟨.returned targetType []
              (ExplicitStateRelation.forgetTargetLocals
                hpost hstates)
              hvalue'⟩
  | unreachable context hpost =>
      cases hagrees with
      | unreachable hstates =>
          exact
            ⟨.unreachable []
              (ExplicitStateRelation.forgetTargetLocals
                hpost hstates)⟩

end Runtime

end LeanCodegen
