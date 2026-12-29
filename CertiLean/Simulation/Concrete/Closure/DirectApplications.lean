/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.ApplicationLet
public import CertiLean.Simulation.Concrete.Closure.OverApplication
public import CertiLean.Simulation.Concrete.Closure.SharedPrefix
public import CertiLean.Simulation.Concrete.Layers.ClosureDepth

/-! # Direct closure applications at a bound on the number of returned closures

The bound counts calls followed by application of their result to the
remaining arguments. It is independent of the number of closures that a
callee applies internally. At bound zero the application can still
saturate the closure or extend a closure by a proper prefix. Extending a
shared closure retains its original captures and requires a nonfinal
drop of the old reference.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.EmitC
open ClosureApplicationRuntimeLayer

/-- The source operations supported by the direct calling convention.
Each extra layer permits splitting off the arguments of one more callee. -/
def DirectApplications
    (call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop) :
    Nat → SourceValue → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop
  | 0 => fun c xs s t v =>
    (MatchedApplyClosure call c xs s t v ∨ CertiLean.Runtime.sharedUnderApply c xs s t v) ∨
      CertiLean.Runtime.exclusiveUnderApply c xs s t v
  | n + 1 => fun c xs s t v =>
    DirectApplications call n c xs s t v ∨
      CertiLean.Runtime.overApplyClosure call (DirectApplications call n) c xs s t v

/-- The runtime exposes the same cases, with the callees running over
the base runtime and each remaining suffix running one layer down. -/
def directApplicationRuntime (program : CheckedProgram) (base : Runtime.Interface) :
    Nat → Runtime.Interface
  | 0 => withPrefixes (withSharedPrefixes (extend program base))
  | n + 1 => withOverApplications program base (directApplicationRuntime program base n)

variable {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {n : Nat} {c : SourceValue} {xs : List SourceValue}
    {s t : CertiLean.Runtime.State} {v : SourceValue}

/-- Increasing the bound retains all previous executions. -/
theorem DirectApplications.mono {m : Nat}
    (step : DirectApplications call n c xs s t v) (more : n ≤ m) :
    DirectApplications call m c xs s t v := by
  induction more with
  | refl => exact step
  | step _ ih => exact Or.inl ih

/-- Each application to a returned value consumes at least one of
the original arguments. No chain can need more than one less than
the number supplied, even with an arbitrarily large starting bound. -/
theorem DirectApplications.withBound {bound : Nat}
    (step : DirectApplications call n c xs s t v)
    (enough : min xs.length 16 ≤ bound + 1) :
    DirectApplications call bound c xs s t v := by
  induction n generalizing c xs s bound with
  | zero => exact step.mono (Nat.zero_le _)
  | succ n ih =>
    rcases step with previous | over
    · exact ih previous enough
    obtain ⟨a, old, f, saved, first, rest, entered, returned, released, next, eq, lookup,
      split, payload, positive, more, direct, fixed, hold, invoked, resume⟩ := over
    rw [Nat.min_eq_left fixed, split, List.length_append] at enough
    cases bound with
    | zero => omega
    | succ k =>
      exact Or.inr ⟨a, old, f, saved, first, rest, entered, returned, released, next, eq,
        lookup, split, payload, positive, more, direct, fixed, hold, invoked, ih resume (by omega)⟩

/-- Fifteen returned-closure applications suffice for every direct
application. This says nothing about calls inside the callee. -/
theorem DirectApplications.bounded (step : DirectApplications call n c xs s t v) :
    DirectApplications call 15 c xs s t v :=
  step.withBound (Nat.min_le_right _ _)

/-- At bound zero no application can supply excess arguments. -/
theorem DirectApplications.zero_arity {a : SourceAddress} {old : CertiLean.Runtime.HeapObject}
    {f : Name} {total : Nat} {saved : List SourceValue}
    (step : DirectApplications call 0 (.heap a) xs s t v)
    (lookup : s.heap a = some old) (payload : old.payload = .closure f total saved) :
    saved.length + xs.length ≤ total ∧ total ≤ 16 := by
  rcases step with (matched | shared) | exclusive
  · have saturated : CertiLean.Runtime.saturatingApplyClosure call (.heap a) xs s t v :=
      matched.imp_right And.left
    obtain ⟨same, small⟩ := saturated.arity lookup payload
    exact ⟨Nat.le_of_eq same.symm, small⟩
  · obtain ⟨_, _, _, _, _, _, _, _, eq, found, _, info, _, short, direct, _⟩ := shared
    cases eq
    rw [lookup] at found
    cases found
    rw [payload] at info
    cases info
    exact ⟨Nat.le_of_lt short, direct⟩
  · obtain ⟨_, _, _, _, _, _, eq, found, _, info, _, short, direct, _⟩ := exclusive
    cases eq
    rw [lookup] at found
    cases found
    rw [payload] at info
    cases info
    exact ⟨Nat.le_of_lt short, direct⟩

/-- All the previously supported saturating applications at any bound. -/
theorem MatchedApplyClosure.direct (step : MatchedApplyClosure call c xs s t v) (n : Nat) :
    DirectApplications call n c xs s t v :=
  DirectApplications.mono (n := 0) (Or.inl (Or.inl step)) (Nat.zero_le _)

/-- A proper prefix of a shared closure needs no returned closure calls. -/
theorem DirectApplications.sharedPrefix
    (step : CertiLean.Runtime.sharedUnderApply c xs s t v) :
    DirectApplications call n c xs s t v :=
  DirectApplications.mono (n := 0) (Or.inl (Or.inr step)) (Nat.zero_le _)

/-- A proper prefix of an exclusive closure needs no returned closure calls. -/
theorem DirectApplications.exclusivePrefix
    (step : CertiLean.Runtime.exclusiveUnderApply c xs s t v) :
    DirectApplications call n c xs s t v :=
  DirectApplications.mono (n := 0) (Or.inr step) (Nat.zero_le _)

/-- The proper prefix returns a fresh closure. With excess arguments the
last application supplies the result. -/
theorem DirectApplications.isObject
    (results : ∀ {f args initial final result}, call f args initial final result → result.IsObject)
    (step : DirectApplications call n c xs s t v) : v.IsObject := by
  induction n generalizing c xs s with
  | zero =>
    rcases step with (exactStep | shared) | prefixStep
    · exact MatchedApplyClosure.isObject results exactStep
    · rw [shared.result]
      trivial
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, make, _⟩ := prefixStep
    rw [make.result_eq]
    trivial
  | succ n ih =>
    rcases step with earlier | excess
    · exact ih earlier
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, suffix⟩ := excess
    exact ih suffix

/-- Counted simulation at every bound, retaining the caller predicates
through allocation, reference count changes and release. These are the
only additional laws needed beyond the callee runs and their local reads. -/
theorem countedDirectApplicationsWith
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (callees : CalleesRunWith program base ids code call extra)
    (reads : ∀ f xs s t v, call f xs s t v → ∀ id, t.read id = s.read id)
    (pointers : ∀ f, ∃ b o, code f = .pointer b o)
    (allocations : ∀ premise ∈ extra, KeepsPrefixAllocation code premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (n : Nat) :
    CountedApplicationsRefineWith (directApplicationRuntime program base n) ids code
      (DirectApplications call n) 0 extra := by
  induction n with
  | zero =>
    have matched := countedApplicationsRefineWith callees reads increments decrements releases
    have shared := matched.union (added := SharedPrefixCall _)
      (countedSharedUnderApplicationsWith pointers allocations increments decrements)
    exact shared.union (added := PrefixCall _)
      (countedUnderApplicationsWith pointers allocations releases)
  | succ _ ih => exact ih.over callees reads increments decrements releases

/-- Counted simulation preserves the callee and code premises across
all the layers, including the call of a returned closure. -/
theorem countedDirectApplications
    (callees : CalleesRun program base ids code call)
    (reads : ∀ f xs s t v, call f xs s t v → ∀ id, t.read id = s.read id)
    (pointers : ∀ f, ∃ b o, code f = .pointer b o) (n : Nat) :
    CountedApplicationsRefine (directApplicationRuntime program base n) ids code
      (DirectApplications call n) 0 :=
  countedDirectApplicationsWith callees reads pointers (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) n

/-- Any property preserved when adding external calls is inherited by
the direct application layer. -/
theorem directApplicationRuntime_of_lift {holds : Runtime.Interface → Prop}
    (lift : ∀ {rt : Runtime.Interface} added, holds rt → holds (externalUnion rt added))
    (initial : holds base) (bound : Nat) : holds (directApplicationRuntime program base bound) := by
  induction bound with
  | zero => exact lift _ (lift _ (lift _ initial))
  | succ _ ih => exact lift _ ih

/-- All data operations of the base runtime remain available. -/
theorem DataRuntimeIncludes.directApplications
    (data : DataRuntimeIncludes base program ids) (n : Nat) :
    DataRuntimeIncludes (directApplicationRuntime program base n) program ids :=
  directApplicationRuntime_of_lift (holds := fun rt => DataRuntimeIncludes rt program ids)
    (fun added includes => includes.lift added) data n

/-- All closure allocations and writes of the base runtime remain available. -/
theorem ClosureRuntimeLayer.Includes.directApplications
    (closures : ClosureRuntimeLayer.Includes base) (program : CheckedProgram) (n : Nat) :
    ClosureRuntimeLayer.Includes (directApplicationRuntime program base n) :=
  directApplicationRuntime_of_lift (holds := ClosureRuntimeLayer.Includes)
    (fun added includes => includes.lift added) closures n

end CertiLean.CompCert.V318.Concrete.Runtime
