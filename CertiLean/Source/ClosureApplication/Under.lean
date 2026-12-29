/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Closure
public import CertiLean.Source.ClosureApplication.Shared

/-! # Supplying a proper prefix of a closure's arguments

The exclusive branch of `fix_args` in Lean 4.37 copies the captured values
into a fresh closure, frees the old block and stores the newly supplied
values. The source allocation records the entire new prefix at once.
No call of the function takes place until a later application.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- Every execution in the saturating model uses exactly the missing arguments.
This also rules out excess arguments, independently of the callee relation. -/
theorem saturatingApplyClosure.arity {call} {address : Address}
    {args : List Value} {s t : State} {result : Value} {old : HeapObject}
    {f : Name} {n : Nat} {saved : List Value}
    (step : saturatingApplyClosure call (.heap address) args s t result)
    (lookup : s.heap address = some old) (payload : old.payload = .closure f n saved) :
    n = saved.length + args.length ∧ n ≤ 16 := by
  rcases step with exclusive | shared
  · obtain ⟨a, o, g, xs, eq, atOld, _, info, _, bound, _⟩ := exclusive
    cases eq
    rw [lookup] at atOld
    cases atOld
    rw [payload] at info
    cases info
    exact ⟨rfl, bound⟩
  · obtain ⟨a, o, g, xs, _, _, eq, atOld, _, info, _, bound, _⟩ := shared
    cases eq
    rw [lookup] at atOld
    cases atOld
    rw [payload] at info
    cases info
    exact ⟨rfl, bound⟩

/-- An exclusive closure of direct arity receives some arguments and still
needs more. Ownership of the old prefix is transferred without incrementing it. -/
def exclusiveUnderApply (closure : Value) (args : List Value) (s t : State)
    (result : Value) : Prop :=
  ∃ address old f n saved allocated,
    closure = .heap address ∧
    s.heap address = some old ∧
    old.header.references = .singleThreaded 1 ∧
    old.payload = .closure f n saved ∧
    0 < args.length ∧ saved.length + args.length < n ∧ n ≤ 16 ∧
    PartialApplication f n (saved ++ args) s allocated result ∧
    t = allocated.eraseObject address

theorem exclusiveUnderApply.read {closure args s t result}
    (step : exclusiveUnderApply closure args s t result) (id : FVarId) :
    t.read id = s.read id := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, make, rfl⟩ := step
  rw [make.state_eq]
  rfl

/-- The fresh address, the exact captured prefix in source order, and the
absence of the old block are consequences of the step. -/
theorem exclusiveUnderApply.result {address args s t result}
    {old : HeapObject} {f : Name} {n : Nat} {saved : List Value}
    (step : exclusiveUnderApply (.heap address) args s t result)
    (valid : s.HeapBelowNext) (lookup : s.heap address = some old)
    (payload : old.payload = .closure f n saved) :
    result = .heap s.next ∧ t.heap address = none ∧
      t.heap s.next = some (HeapObject.initialClosure f n (saved ++ args)) := by
  obtain ⟨_, _, _, _, _, _, eq, atOld, _, info, _, _, _, make, rfl⟩ := step
  cases eq
  rw [lookup] at atOld
  cases atOld
  rw [payload] at info
  cases info
  have ne : s.next ≠ address := Nat.ne_of_gt (valid _ _ lookup)
  rw [make.state_eq]
  exact ⟨make.result_eq, by simp [State.eraseObject, Heap.erase],
    by simp [State.eraseObject, Heap.erase, ne]⟩

/-- A second call supplying all the missing arguments runs the original
function on the captured values, then both groups of arguments in order. -/
theorem exclusiveUnderApply.finish {call} {address args s t result}
    {old : HeapObject} {f : Name} {n : Nat} {saved rest : List Value}
    {u : State} {value : Value}
    (step : exclusiveUnderApply (.heap address) args s t result)
    (valid : s.HeapBelowNext) (lookup : s.heap address = some old)
    (payload : old.payload = .closure f n saved)
    (length : (saved ++ args).length + rest.length = n)
    (run : call f (saved ++ args ++ rest) (t.eraseObject s.next) u value) :
    exclusiveApplyClosure call result rest t u value := by
  obtain ⟨rfl, _, fresh⟩ := step.result valid lookup payload
  obtain ⟨_, _, _, _, _, _, eq, atOld, _, info, _, short, bound, _⟩ := step
  cases eq
  rw [lookup] at atOld
  cases atOld
  rw [payload] at info
  cases info
  refine ⟨s.next, _, f, saved ++ args, rfl, fresh, rfl, ?_, ?_, ?_, run⟩
  · rw [length]
    rfl
  · rw [List.length_append] at length
    omega
  · omega

end CertiLean.Runtime
