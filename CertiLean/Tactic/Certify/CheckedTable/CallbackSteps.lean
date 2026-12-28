/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# Closure applications under a fixed heap invariant

An external can invoke a closure directly at a counted heap. An
application in an enclosing function has an additional caller frame.
Both paths use that closure's real function and the same heap invariant.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318.Concrete.Laws CertiLean.EmitC.GeneratedMain

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {program : CheckedProgram} {rt target : Runtime.Interface} {codes : Name → Value}
  {calls : SourceCalls} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {input : Closing.Input} {file : File input} {value : Name → SourceValue}

/-- The callback may be invoked directly by an external implementation. -/
theorem externalApplications {scalars : Bool}
    (step : KeepsRouteStep scalars ids codes good)
    (keeps : CertiLean.Runtime.KeepInPlace calls)
    (runs : CalleesRunWith program rt ids codes calls [good]) :
    CountedApplicationsRefineWith (ClosureApplicationRuntimeLayer.extend program rt)
      ids codes (MatchedApplyClosure calls) 0 [good] := by
  refine countedApplicationsRefineWith runs
    (fun _ _ _ _ _ called fvarId => ?_) ?_ ?_ ?_
  · simp only [CertiLean.Runtime.State.read, (keeps called).1.1]
  · intro _ found
    obtain rfl := List.mem_singleton.mp found
    exact step.increment
  · intro _ found
    obtain rfl := List.mem_singleton.mp found
    exact step.decrement
  · intro _ found
    obtain rfl := List.mem_singleton.mp found
    exact step.release

/-- Direct calls in a checked body additionally preserve its warm frame. -/
theorem File.ApplicationsAt.ofCalleesWithin
    (step : KeepsRouteStep file.need.scalars ids codes good)
    (read : file.need.closures = true → ∀ ⦃w s m⦄, good w s m →
      EmbeddedClosureHeapRelation w.embedding codes s.heap m)
    (keeps : CertiLean.Runtime.KeepInPlace calls)
    (objects : ∀ ⦃name args s t v⦄, calls name args s t v → v.IsObject)
    (runs : Closing.CalleesRunWithin input.program rt ids codes calls good (file.warm value))
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (lift : ∀ {extra}, CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend input.program rt)
      ids codes (MatchedApplyClosure calls) 0 extra →
      CountedApplicationsRefineWith target ids codes (MatchedApplyClosure calls) 0 extra) :
    file.ApplicationsAt value target (MatchedApplyClosure calls) codes good := by
  intro enabled callee _ eq reserved rootMemory targetLocals rootAllocation
  refine {
    closureHeap := fun _ _ _ held => read enabled held
    codePointers := .directContext callee (eq ▸ pointers)
    applications := lift (CalleesRunWith.applicationsInFrame
      (fun _ _ _ _ _ called => runs called _ reserved rootMemory
        callee.declaration.type targetLocals rootAllocation)
      (fun _ _ _ _ _ called fvarId => by
        simp only [CertiLean.Runtime.State.read, (keeps called).1.1])
      step.increment step.decrement step.release)
    resultsObjects := ?_ }
  intro closure args state later result applied
  obtain ⟨_, _, _, _, called⟩ := applied.called
  exact objects called

/-- Unconditional callee runs also work inside each warm caller frame. -/
theorem File.ApplicationsAt.ofCallees
    (step : KeepsRouteStep file.need.scalars ids codes good)
    (read : file.need.closures = true → ∀ ⦃w s m⦄, good w s m →
      EmbeddedClosureHeapRelation w.embedding codes s.heap m)
    (keeps : CertiLean.Runtime.KeepInPlace calls)
    (objects : ∀ ⦃name args s t v⦄, calls name args s t v → v.IsObject)
    (runs : CalleesRunWith input.program rt ids codes calls [good])
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (lift : ∀ {extra}, CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend input.program rt)
      ids codes (MatchedApplyClosure calls) 0 extra →
      CountedApplicationsRefineWith target ids codes (MatchedApplyClosure calls) 0 extra) :
    file.ApplicationsAt value target (MatchedApplyClosure calls) codes good :=
  ofCalleesWithin step read keeps objects (fun _ _ _ _ _ called _ _ _ _ _ _ =>
    runs.within _ _ _ _ _ called) pointers lift

end CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable
