/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Action
public import CertiLean.Simulation.Concrete.Call.External

/-!
# A host request and its continuation

The trace of an individual call is the event fixed by its source arguments.
Erasure preserves the sleep duration, and application preserves all the
usual caller obligations, including reference counts and reserved blocks.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {program : CheckedProgram} {callbacks target : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {calls : SourceCalls} {op : Op} {args : List SourceValue}
  {state later : CertiLean.Runtime.State} {result : SourceValue}
  {event : Event} {erased thunk : SourceValue}
  {memory : Memory.State} {allocation : BlockAllocation} {values : List Value}

/-- A concrete call's present arguments determine both the host request
and the pointer to pass to `lean_apply_1`. -/
theorem related (arguments : allocation.ArgumentsRelation
    (presentBy event.op.dropped (event.sourceArgs erased thunk)) values) :
    ∃ fn, values = event.arguments fn ∧ allocation.ValueRelation thunk fn := by
  cases event with
  | printBacktrace =>
    change allocation.ArgumentsRelation [thunk] values at arguments
    cases arguments with
    | cons head tail =>
      cases tail
      exact ⟨_, rfl, head⟩
  | sleepFor ms =>
    change allocation.ArgumentsRelation [.scalar (.uint32 ms), thunk] values at arguments
    cases arguments with
    | cons duration tail =>
      cases duration.representation
      cases tail with
      | cons head last =>
        cases last
        exact ⟨_, rfl, head⟩

/-- Apply the one-argument closure at the memory left by the host operation.
Boxed unit is the sole argument, even if the host changed the heap. -/
theorem applyUnit
    (applications : CountedApplicationsRefineWith callbacks ids codes
      (MatchedApplyClosure calls) 0 [good])
    (closures : ∀ a s m, good a s m → EmbeddedClosureHeapRelation a.embedding codes s.heap m)
    (applied : MatchedApplyClosure calls thunk [.tagged 0] state later result)
    {reserved : Block → Prop}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    {fn : Value} (relatedFn : allocation.ValueRelation thunk fn) :
    ∃ word final next,
      callbacks.externalCall (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
        [fn, .long (taggedWord 0)] memory callbacks.emptyTrace word final ∧
      StepsTo (WithCounts 0 good) ids reserved allocation memory next later final ∧
      next.ValueRelation result word := by
  have unit : allocation.ValueRelation (.tagged 0) (.long (taggedWord 0)) :=
    ⟨.tagged 0 (by decide), trivial⟩
  obtain ⟨word, final, next, appliedC, extension, frame, last, counted, _, kept, output⟩ :=
    (applications _ _ _ _ _ applied).2 ClosureApplicationRuntimeLayer.applyOneArity rfl
      reserved allocation memory fn [.long (taggedWord 0)] relation held.1 (closures _ _ _ held.2)
      (fun _ member => (List.mem_singleton.mp member).symm ▸ held.2) valid
      (.cons relatedFn (.cons unit .nil))
  exact ⟨word, final, next, appliedC, ⟨extension, frame, last, counted, kept _ List.mem_cons_self⟩,
    output⟩

/-- The actual Clight external call has the specified event and the result
of applying this closure to `Unit.unit` under the caller's invariant. -/
theorem perform
    (applications : CountedApplicationsRefineWith callbacks ids codes
      (MatchedApplyClosure calls) 0 [good])
    (closures : ∀ a s m, good a s m → EmbeddedClosureHeapRelation a.embedding codes s.heap m)
    (applied : MatchedApplyClosure calls thunk [.tagged 0] state later result)
    {reserved : Block → Prop}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (arguments : allocation.ArgumentsRelation
      (presentBy event.op.dropped (event.sourceArgs erased thunk)) values) :
    ∃ word final next,
      Action callbacks event.op.external values memory (some event) word final ∧
      allocation.Extends next ∧ memory.PreservesReservedBlocks reserved final ∧
      AllocationStateRelation ids reserved next later final ∧
      WithCounts 0 good next later final ∧ next.ValueRelation result word := by
  obtain ⟨fn, rfl, relatedFn⟩ := related arguments
  obtain ⟨word, final, next, appliedC, steps, output⟩ :=
    applyUnit applications closures applied relation held valid relatedFn
  exact ⟨word, final, next, ⟨event, fn, rfl, rfl, rfl, appliedC⟩,
    steps.extension, steps.frame, steps.relation, steps.tied, output⟩

/-- Each embedding of host requests must distinguish them from silence and
from each other, and include the call of the actual continuation. -/
structure Includes (target callbacks : Runtime.Interface) where
  emit : Event → target.Trace
  visible : ∀ event, emit event ≠ target.emptyTrace
  distinct : Function.Injective emit
  action : ∀ ⦃event external args memory word final⦄,
    Action callbacks external args memory (some event) word final →
      target.externalCall external args memory (emit event) word final

/-- Project the preceding event-specific result to the standard contract
of an external Clight call, without changing the target runtime. -/
theorem run
    (includes : Includes target callbacks)
    (applications : CountedApplicationsRefineWith callbacks ids codes
      (MatchedApplyClosure calls) 0 [good])
    (closures : ∀ a s m, good a s m → EmbeddedClosureHeapRelation a.embedding codes s.heap m)
    {typed : SourceValue → Prop}
    (step : Step (MatchedApplyClosure calls) op args state later result) (type : typed result) :
    FundefCallRunAt (WithCounts 0 good) program target ids op.fundef op.parameters typed
      (presentBy op.dropped args) state later result := by
  apply ExternalCallRunAt.fundefCallRunAt
  intro reserved allocation memory values relation held valid arguments _
  obtain ⟨event, erased, thunk, rfl, rfl, applied⟩ := step
  obtain ⟨word, final, next, action, extension, frame, last, good', output⟩ :=
    perform applications closures applied relation held valid arguments
  exact ⟨includes.emit event, word, final, next, includes.action action, extension, frame,
    last, good', output, type⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
