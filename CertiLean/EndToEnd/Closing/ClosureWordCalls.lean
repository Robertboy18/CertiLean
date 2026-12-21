/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureSharedReached
import CertiLean.Simulation.Concrete.Closure.ObjTagFacts
import CertiLean.Simulation.Concrete.Closure.SpineApply

/-!
# Predicates and comparisons at bounded source heaps

A callback may inspect its arguments, release them and return a tagged word.
The evaluator can reject unknown names and unsupported argument lists.
The count bound is on entry to the callee, after any increments of captured
arguments. A reached heap with a known increment history supplies that bound.
The source relation does not provide the Clight callee or its code pointer.
Releases keep the bound, so an application leaves the counts the room below
`2 ^ 31` that the bound leaves (`BoundedWordCall.returnsRoom`).
-/

namespace CertiLean.EndToEnd.Closing

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- A partial predicate or comparator with tagged results. It consumes its
arguments by the runtime's synchronous release, including any freed children. -/
def WordCallback
    (evaluate : Name → List Runtime.Value → Runtime.State → Option UInt32)
    (name : Name) (args : List Runtime.Value) (state later : Runtime.State)
    (result : Runtime.Value) : Prop :=
  Runtime.SynchronousRelease args state [] later ∧
    ∃ word, evaluate name args state = some word ∧ result = .tagged word.toNat

/-- Restrict the same callback to heaps whose counts lie below its input bound. -/
def BoundedWordCall (bound : Nat)
    (evaluate : Name → List Runtime.Value → Runtime.State → Option UInt32)
    (name : Name) (args : List Runtime.Value) (state later : Runtime.State)
    (result : Runtime.Value) : Prop :=
  HeapCountsAtMost bound state ∧ WordCallback evaluate name args state later result

namespace BoundedWordCall

variable {bound : Nat} {evaluate : Name → List Runtime.Value → Runtime.State → Option UInt32}

/-- An exclusive call uses the current state. A shared call can first
increment each captured argument once. The arity cap leaves at most
`16 - args.length` captured arguments. -/
private theorem transfer
    {call other : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    {closure result : Runtime.Value} {args : List Runtime.Value} {state later : Runtime.State}
    (same : ∀ start, HeapBudget (16 - args.length) state start →
      ∀ f values stop out, call f values start stop out ↔ other f values start stop out)
    (applied : MatchedApplyClosure call closure args state later result) :
    MatchedApplyClosure other closure args state later result := by
  rcases applied with ⟨exclusive, kept⟩ | ⟨shared, kept⟩
  · obtain ⟨a, obj, f, fixed, stop, eq, found, one, payload, pos, size, called, erased⟩ := exclusive
    have sameHere := same state ((HeapBudget.of_heap rfl rfl).mono (Nat.zero_le _))
    exact .inl ⟨⟨a, obj, f, fixed, stop, eq, found, one, payload, pos, size,
      (sameHere _ _ _ _).mp called, erased⟩,
      fun a f vs t v h run => kept a f vs t v h ((sameHere _ _ _ _).mpr run)⟩
  · obtain ⟨a, obj, f, fixed, start, stop, eq, found, many, payload, pos, size, inc, called,
      release⟩ := shared
    have sameThere := same start (inc.heapBudget.mono (by omega))
    exact .inr ⟨⟨a, obj, f, fixed, start, stop, eq, found, many, payload, pos, size,
      inc, (sameThere _ _ _ _).mp called, release⟩, kept⟩

/-- At a reached caller with room for the captured arguments, adding the
input bound does not exclude or introduce any matched application. -/
theorem of_shared {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
    {code : Name → Value} {closures : Bool} {increments : Nat} {allocation : BlockAllocation}
    {memory : Memory.State} {roots args : List Runtime.Value} {state later : Runtime.State}
    {closure result : Runtime.Value}
    (reached : ClosureSharedReached ids program code closures increments allocation state memory roots)
    (small : bound < 2 ^ 31) (within : 1 + increments + (16 - args.length) ≤ bound) :
    MatchedApplyClosure (BoundedWordCall bound evaluate) closure args state later result ↔
      MatchedApplyClosure (WordCallback evaluate) closure args state later result := by
  have same : ∀ start, HeapBudget (16 - args.length) state start → ∀ f values stop out,
      BoundedWordCall bound evaluate f values start stop out ↔
        WordCallback evaluate f values start stop out := by
    intro start budget _ _ _ _
    have bounded := budget (1 + increments) (by omega) (by omega) (reached.counts (by omega))
    exact ⟨And.right, fun called => ⟨bounded.mono within, called⟩⟩
  exact ⟨transfer same, transfer fun s h f vs t v => (same s h f vs t v).symm⟩

/-- Bounded word calls release their arguments and return a tagged word. This gives the
hypotheses of the release lemmas for readiness, counts, unreached objects and frame shapes. -/
theorem releasing : ReleasingWordCalls (BoundedWordCall bound evaluate) := by
  rintro _ _ _ _ _ ⟨_, release, word, _, rfl⟩
  exact ⟨release, word.toNat, rfl⟩

/-- A tagged result of the evaluator fits the object-tag branch. -/
theorem constructors :
    ApplicationsReturnConstructors (MatchedApplyClosure (BoundedWordCall bound evaluate)) := by
  apply MatchedApplyClosure.returnsConstructors
  rintro _ _ _ _ _ ⟨_, _, word, _, rfl⟩
  exact .tagged word.toNat word.toNat_lt

private theorem afterApplication {closure result : Runtime.Value} {args : List Runtime.Value}
    {state later : Runtime.State}
    (applied : MatchedApplyClosure (BoundedWordCall bound evaluate) closure args state later result) :
    HeapCountsAtMost bound later := by
  rcases applied with ⟨exclusive, _⟩ | ⟨shared, _⟩
  · obtain ⟨address, _, _, _, _, _, _, _, _, _, _, called, rfl⟩ := exclusive
    exact (called.2.1.heapCountsAtMost called.1).erase address
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, called, release⟩ := shared
    exact release.heapCountsAtMost (called.2.1.heapCountsAtMost called.1)

/-- Releases preserve the input count bound. The same budget is available
after either an exclusive or a shared closure application. -/
theorem returnsRoom {budget : Nat} (small : bound + budget < 2 ^ 31) :
    ∀ ⦃fn : CertiLean.Runtime.Value⦄ ⦃values : List CertiLean.Runtime.Value⦄
      ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
      MatchedApplyClosure (BoundedWordCall bound evaluate) fn values state later result →
        CountsFit budget later := by
  intro _ _ _ _ _ applied address object lookup
  obtain ⟨refs, single, le, _⟩ := afterApplication applied address object lookup
  rw [single]
  show refs + budget < 2 ^ 31
  omega

/-- Return to the caller with its original increment history. The temporary
increments of captured values in a shared application are paid back by
argument release. The world extension and the returned memory still come
from the target execution. -/
theorem shared {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
    {code : Name → Value} {increments : Nat} {allocation later : BlockAllocation}
    {memory laterMemory : Memory.State} {args rest : List Runtime.Value}
    {closure result : Runtime.Value} {state returnState : Runtime.State}
    (reached : ClosureSharedReached ids program code true increments allocation state
      memory (closure :: args ++ rest))
    (applied : MatchedApplyClosure (BoundedWordCall bound evaluate) closure args state
      returnState result)
    (small : bound < 2 ^ 31)
    (grown : allocation.Extends later)
    (ready : ClosureCallerReady ids code later returnState laterMemory) :
    ClosureSharedReached ids program code true increments later returnState laterMemory
      (result :: rest) := by
  refine reached.applied (extra := 0)
    (MatchedApplyClosure.keepsReady releasing.keepsReady)
    applied ?_ grown ready
  intro before address object found
  obtain ⟨n, count, le, below⟩ := afterApplication applied address object found
  refine ⟨n, count, ?_, below⟩
  rcases MatchedApplyClosure.keepsCounts releasing.keepsCounts applied address object found with
    ⟨old, lookup, keeps⟩ | ⟨_, one⟩
  · obtain ⟨oldCount, oldEq, oldLe, _⟩ := before address old lookup
    rw [oldEq, count] at keeps
    change ∀ extra, oldCount + extra < 2 ^ 31 → n + extra < 2 ^ 31 at keeps
    by_cases fits : oldCount < 2 ^ 31
    · have := keeps (2 ^ 31 - 1 - oldCount) (by omega)
      omega
    · omega
  · rw [count] at one
    cases one
    omega

end BoundedWordCall
end CertiLean.EndToEnd.Closing
