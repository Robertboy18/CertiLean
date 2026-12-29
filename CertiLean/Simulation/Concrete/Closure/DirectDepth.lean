/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.DirectCalls
public import CertiLean.Simulation.Concrete.Closure.DirectWith

/-! # Counted direct applications at every nesting depth

A layer executes each callee in the preceding runtime, even when the
current application returns another closure. The induction below takes
a family of caller predicates and base runtimes. A member proof can
therefore use the application contract at every caller frame.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.EmitC

/-- At depth zero only the base operations are present. Each additional
layer implements direct applications, at the same return bound. -/
def directDepthRuntime (program : CheckedProgram) (base : Runtime.Interface)
    (bound : Nat) : Nat → Runtime.Interface
  | 0 => base
  | depth + 1 =>
    directApplicationRuntime program (directDepthRuntime program base bound depth) bound

variable {program : CheckedProgram} {base : Runtime.Interface} {bound depth : Nat}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}

/-- The base operations of a body and the executions of external
callees remain available at every depth. -/
theorem directDepthRuntime_of_lift {holds : Runtime.Interface → Prop}
    (lift : ∀ {rt : Runtime.Interface} added, holds rt → holds (externalUnion rt added))
    (initial : holds base) (bound depth : Nat) :
    holds (directDepthRuntime program base bound depth) := by
  induction depth with
  | zero => exact initial
  | succ _ ih => exact directApplicationRuntime_of_lift lift ih bound

/-- A silent base remains silent at every depth. -/
theorem directDepthRuntime_silent (silent : ∀ trace : base.Trace, trace = base.emptyTrace)
    (bound depth : Nat) :
    ∀ trace : (directDepthRuntime program base bound depth).Trace,
      trace = (directDepthRuntime program base bound depth).emptyTrace :=
  directDepthRuntime_of_lift (holds := fun rt => ∀ trace : rt.Trace, trace = rt.emptyTrace)
    (fun _ silent => silent) silent bound depth

/-- An external callee running at the base works at every depth. -/
theorem CalleesRunWith.directDepth
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {call : SourceCalls} (callees : CalleesRunWith program base ids code call extra)
    (bound depth : Nat) :
    CalleesRunWith program (directDepthRuntime program base bound depth) ids code call extra :=
  directDepthRuntime_of_lift (holds := fun rt => CalleesRunWith program rt ids code call extra)
    (fun added runs => runs.externalUnion added) callees bound depth

/-- A data runtime is still a data runtime at every nesting depth. -/
theorem DataRuntimeIncludes.directDepth (data : DataRuntimeIncludes base program ids)
    (bound depth : Nat) :
    DataRuntimeIncludes (directDepthRuntime program base bound depth) program ids :=
  directDepthRuntime_of_lift (holds := fun rt => DataRuntimeIncludes rt program ids)
    (fun added includes => includes.lift added) data bound depth

/-- The runtime still supports closure placement at every nesting depth. -/
theorem ClosureRuntimeLayer.Includes.directDepth (closures : ClosureRuntimeLayer.Includes base)
    (program : CheckedProgram) (bound depth : Nat) :
    ClosureRuntimeLayer.Includes (directDepthRuntime program base bound depth) :=
  directDepthRuntime_of_lift (holds := ClosureRuntimeLayer.Includes)
    (fun added includes => includes.lift added) closures bound depth

/-- Close direct closure applications at a given depth. The runs of
external callees are given at every lower depth. For module callees the
induction supplies the entire application contract of the preceding
depth, at every index. The index can select an entry world, heap and
caller frame, with their associated runtime and further premises. -/
theorem countedNestedDirectApplications
    {primitives : CertiLean.Runtime.Primitives} {globals : GlobalInfo}
    {P : List (Decl .impure)} {built : List Name} {calls : Nat → SourceCalls}
    {ι : Sort _} {bases : ι → Runtime.Interface}
    {extra : ι → List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (reads : ∀ below ≤ depth, ∀ f xs s t v, calls below f xs s t v →
      ∀ id, t.read id = s.read id)
    (pointers : ∀ f, ∃ b o, code f = .pointer b o)
    (allocations : ∀ i, ∀ premise ∈ extra i, KeepsPrefixAllocation code premise)
    (increments : ∀ i, ∀ premise ∈ extra i, KeepsIncrementZero premise)
    (decrements : ∀ i, ∀ premise ∈ extra i, KeepsDecrement premise)
    (releases : ∀ i, ∀ premise ∈ extra i, KeepsRelease premise)
    (outside : ∀ below ≤ depth, ∀ i,
      CalleesRunWith program (directDepthRuntime program (bases i) bound below) ids code
        (fun f xs s t v => f ∉ built ∧ calls below f xs s t v) (extra i))
    (members : ∀ below < depth,
      (∀ i, CountedApplicationsRefineWith
        (directDepthRuntime program (bases i) bound (below + 1)) ids code
        (DirectApplications (directCalls primitives globals P built calls bound below) bound)
        0 (extra i)) →
      ∀ i, CalleesRunWith program (directDepthRuntime program (bases i) bound (below + 1)) ids code
        (DirectMemberCalls primitives globals P built
          (directCalls primitives globals P built calls bound below) bound) (extra i)) :
    ∀ i, CountedApplicationsRefineWith
      (directDepthRuntime program (bases i) bound (depth + 1)) ids code
      (DirectApplications (directCalls primitives globals P built calls bound depth) bound)
      0 (extra i) := by
  induction depth with
  | zero =>
    intro i
    exact countedDirectApplicationsWith
      (call := directCalls primitives globals P built calls bound 0)
      (outside 0 (Nat.le_refl _) i) (directCalls_reads (reads 0 (Nat.le_refl _))) pointers
      (allocations i) (increments i) (decrements i) (releases i) bound
  | succ depth ih =>
    have previous := ih
      (fun d le => reads d (Nat.le_succ_of_le le))
      (fun d le => outside d (Nat.le_succ_of_le le))
      (fun d lt => members d (Nat.lt_succ_of_lt lt))
    intro i
    refine countedDirectApplicationsWith
      (call := directCalls primitives globals P built calls bound (depth + 1))
      ?_ (directCalls_reads (reads _ (Nat.le_refl _))) pointers
      (allocations i) (increments i) (decrements i) (releases i) bound
    intro f xs s t v run
    exact run.elim (outside _ (Nat.le_refl _) i f xs s t v)
      (members depth (Nat.lt_succ_self _) previous i f xs s t v)

end CertiLean.CompCert.V318.Concrete.Runtime
