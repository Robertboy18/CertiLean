/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.HeldApplication
import CertiLean.Simulation.Concrete.Call.Callee
import all CertiLean.Simulation.Concrete.Closure.Application

/-! # Counted simulation of oversaturated applications

One layer splits the arguments, runs the first function, releases the
old closure, then resumes the preceding application contract on the
remaining arguments. The theorem may be applied again to handle further
returned closures. The application contract and the callee run each retain
their own runtime and all the original world premises.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.EmitC
open ClosureApplicationRuntimeLayer

/-- Split related argument lists at a source boundary. -/
theorem BlockAllocation.ArgumentsRelation.splitAt {a : BlockAllocation}
    {xs ys : List SourceValue} {vs : List Value}
    (related : a.ArgumentsRelation (xs ++ ys) vs) :
    ∃ front rest, vs = front ++ rest ∧
      a.ArgumentsRelation xs front ∧ a.ArgumentsRelation ys rest := by
  induction xs generalizing vs with
  | nil => exact ⟨[], vs, rfl, .nil, related⟩
  | cons x xs ih =>
    cases related with
    | cons head tail =>
      obtain ⟨front, rest, rfl, first, more⟩ := ih tail
      exact ⟨_ :: front, rest, rfl, .cons head first, more⟩

variable {program : CheckedProgram} {base prior : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {apply : SourceValue → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}

/-- Extend the counted contract by one call that returns a closure to be
applied immediately. The callee executes before the release, in both
ownership cases. The extra premises are preserved throughout the call. -/
theorem CountedApplicationsRefineWith.over
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (earlier : CountedApplicationsRefineWith prior ids code apply 0 extra)
    (callees : CalleesRunWith program base ids code call extra)
    (reads : ∀ f xs s t v, call f xs s t v → ∀ id, t.read id = s.read id)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise) :
    CountedApplicationsRefineWith (withOverApplications program base prior) ids code
      (fun c xs s t v => apply c xs s t v ∨ CertiLean.Runtime.overApplyClosure call apply c xs s t v)
      0 extra := by
  intro c xs s t v step
  rcases step with old | over
  · obtain ⟨read, run⟩ := earlier _ _ _ _ _ old
    refine ⟨read, ?_⟩
    intro arity n reserved a m ptr vs rel counts closures held valid args
    obtain ⟨w, done, world, called, post⟩ :=
      run arity n reserved a m ptr vs rel counts closures held valid args
    exact ⟨w, done, world, Or.inl called, post⟩
  obtain ⟨address, old, f, saved, first, rest, entered, returned, released, next, rfl, lookup,
    rfl, payload, positive, more, direct, fixed, hold, invoked, resume⟩ := over
  obtain ⟨read, run⟩ := earlier _ _ _ _ _ resume
  refine ⟨fun id => (read id).trans (hold.read id (reads _ _ _ _ _ invoked id)), ?_⟩
  intro arity size reserved a m ptr vs rel counts closures held valid args
  cases args with
  | cons head tail =>
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  obtain ⟨front, suffix, rfl, initial, remaining⟩ := tail.splitAt
  obtain ⟨w, mid, later, callRun, ext, frame, post, ready, cells, kept, value⟩ :=
    heldApplication callees lookup payload positive direct hold invoked rel counts closures
      held valid initial increments decrements releases
  let lower : ClosureApplicationHeaderClight.FixedArity :=
    ⟨rest.length, more, by
      change rest.length ≤ 16
      rw [List.length_append] at fixed
      omega⟩
  obtain ⟨result, done, final, restRun, larger, preserved, finish⟩ :=
    run lower rfl reserved later mid w suffix post ready cells kept
      (fun b h => frame.validBlock (valid b h))
      (.cons value (BlockAllocation.ArgumentsRelation.transport ext remaining))
  have length : (front ++ suffix).length = arity.value :=
    (argumentsRelation_length tail).trans size.symm
  have nonempty : 0 < front.length := by rwa [argumentsRelation_length initial]
  exact ⟨result, done, final, Or.inr
    (.apply length nonempty (argumentsRelation_length remaining) callRun restRun),
    ext.trans larger, frame.trans preserved, finish⟩

/-- A layer with no further premises, including an application layer
obtained by combining exact and proper-prefix applications. -/
theorem CountedApplicationsRefine.over
    (earlier : CountedApplicationsRefine prior ids code apply 0)
    (callees : CalleesRun program base ids code call)
    (reads : ∀ f xs s t v, call f xs s t v → ∀ id, t.read id = s.read id) :
    CountedApplicationsRefine (withOverApplications program base prior) ids code
      (fun c xs s t v => apply c xs s t v ∨ CertiLean.Runtime.overApplyClosure call apply c xs s t v)
      0 :=
  CountedApplicationsRefineWith.over earlier callees reads (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)

end CertiLean.CompCert.V318.Concrete.Runtime
