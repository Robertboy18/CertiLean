/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.ClosureApplication
public import CertiLean.Source.Ownership.Reuse

/-!
# The shared saturating closure application

`sharedApplyClosure call` is an `applyClosure` primitive of the concrete heap model for the
other saturating case of `lean_apply_n` of the pinned runtime (`src/runtime/apply.cpp`):
the closure is a heap object whose count is not the single-threaded count one, so
`lean_is_exclusive` fails (a single-threaded count other than one, a thread-shared, persistent
or stuck count). Its payload `.closure function arity fixedArgs` is saturated by the applied
arguments (`arity = fixedArgs.length + arguments.length`), and the arity is at most 16
(`LEAN_CLOSURE_MAX_ARGS`, `lean.h:48`).

The application has three parts:

1. It increments each fixed argument with `lean_inc` (`Increments`, the counted checked
   increments of `Source/Ownership/Reuse.lean`: a tagged value is skipped, and the count of a
   heap object goes up by one through `RefCount.increment`, which stops counting at `stuck`).
2. It releases its reference to the closure with `lean_dec_ref`
   (`ReferenceDecrement (.heap address) 1 false false none`: the synchronous release worklist from
   the closure). This release is final, and frees the closure, only at the thread-shared count one.
3. It calls `function` on `fixedArgs ++ arguments` with the call relation `call` from the
   released state.

This is the order of `lean_apply_n` in Lean 4.37 (`src/runtime/apply.cpp`). The callee sees the
count of the closure already decremented, so a callee that also holds the closure through one of
its arguments can find it exclusive. The Clight counterpart is the rule `shared` of
`ClosureApplicationRuntimeLayer.Call` (`Simulation/Concrete/Layers/ClosureApplication.lean`), with
the same order.

`exclusiveApplyClosure` (`Runtime/ClosureApplication.lean`) is the other case. An application
that does not saturate the closure or saturates it with
arguments to spare, an arity above 16 and a closure value that is not a heap object have no
transition in either rule.

* `sharedApplyClosure`: the shared case;
* `Increments.keepsNonfinal`, `SynchronousRelease.heap_of_nonfinal`: a closure whose count a
  decrement leaves nonzero stays allocated through the increments and the release;
* `saturatingApplyClosure`: the exclusive or the shared case, the saturating applications of
  `lean_apply_n` at an arity of at most 16;
* `Primitives.withApplyClosure`: primitives with their closure applications replaced. The
  compiler IR → C refinement claim `EndToEnd.EntryCountedRefinesWith` reads its source model through it;
  `EndToEnd.EntryCountedRefines` takes the closure applications of `Source.Model.prims` (none),
  and a claim about bodies that apply a closure takes `saturatingApplyClosure call`, where the
  source application has runs.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/--
The shared saturating application of `closure` to `arguments` with the call relation `call`. It
holds when:
* `closure` is the address of an object whose count is not the single-threaded count one;
* the object's payload is the closure `.closure function (fixedArgs.length + arguments.length)
  fixedArgs`;
* `arguments` is nonempty and the arity is at most 16;
* the increments `Increments fixedArgs` go from `state` to `incremented`;
* the generic decrement of the closure (`ReferenceDecrement (.heap address) 1 false false none`)
  goes from `incremented` to `released`;
* the call of `function` on `fixedArgs ++ arguments` goes from `released` to `state'` with result
  `result`.
-/
def sharedApplyClosure (call : Name → List Value → State → State → Value → Prop)
    (closure : Value) (arguments : List Value) (state state' : State) (result : Value) : Prop :=
  ∃ address object function fixedArgs incremented released,
    closure = .heap address ∧
      state.heap address = some object ∧
      object.header.references ≠ .singleThreaded 1 ∧
      object.payload = .closure function (fixedArgs.length + arguments.length) fixedArgs ∧
      0 < arguments.length ∧
      fixedArgs.length + arguments.length ≤ 16 ∧
      Increments fixedArgs state incremented ∧
      SynchronousRelease [.heap address] incremented [] released ∧
      call function (fixedArgs ++ arguments) released state' result

/-- The release before the call keeps the closure `closure`: a decrement of its count in `state`
leaves it nonzero. This holds for a persistent or stopped count and for a count of at least two. Of
the live counts of a shared closure it leaves out only the thread-shared count one
(`sharedClosureKept_iff`), the C count word `-1`. -/
abbrev SharedClosureKept (closure : Value) (state : State) : Prop :=
  ∀ address object, closure = .heap address → state.heap address = some object →
    object.header.references.decrementNonfinal.isSome

/-- **The one live count that `SharedClosureKept` leaves out.** For an allocated closure whose count
is nonzero (`RefCount.Live`) and not the single-threaded count one, the release keeps the closure
exactly when the count is not the thread-shared count one. -/
theorem sharedClosureKept_iff {address : Address} {object : HeapObject} {state : State}
    (lookup : state.heap address = some object) (live : object.header.references.Live)
    (shared : object.header.references ≠ .singleThreaded 1) :
    SharedClosureKept (.heap address) state ↔
      object.header.references ≠ .multiThreaded 1 := by
  have only : SharedClosureKept (.heap address) state ↔
      object.header.references.decrementNonfinal.isSome := by
    constructor
    · exact fun kept => kept address object rfl lookup
    · intro kept _ _ same found
      cases same
      cases lookup.symm.trans found
      exact kept
  rw [only]
  generalize object.header.references = references at live shared
  match references with
  | .uncounted | .stuck => exact ⟨nofun, fun _ => rfl⟩
  | .singleThreaded 0 | .multiThreaded 0 => exact absurd live (Nat.lt_irrefl 0)
  | .singleThreaded 1 => exact absurd rfl shared
  | .multiThreaded 1 => exact ⟨nofun, fun other => absurd rfl other⟩
  | .singleThreaded (_ + 2) | .multiThreaded (_ + 2) => exact ⟨nofun, fun _ => rfl⟩

/-- Increments keep an object whose count a decrement leaves nonzero: a persistent or stopped count
stays one, and a count of at least two stays one or stops. -/
theorem Increments.keepsNonfinal {values : List Value} {state incremented : State}
    (steps : Increments values state incremented) {address : Address} {object : HeapObject}
    (lookup : state.heap address = some object)
    (nonfinal : object.header.references.decrementNonfinal.isSome) :
    ∃ later, incremented.heap address = some later ∧ later.payload = object.payload ∧
      later.header.references.decrementNonfinal.isSome := by
  have step : ∀ references : RefCount, references.decrementNonfinal.isSome →
      (references.increment 1).decrementNonfinal.isSome := by
    intro references some
    cases references with
    | uncounted | stuck => rfl
    | singleThreaded count | multiThreaded count =>
        rcases count with _ | _ | count
        · cases some
        · cases some
        · simp only [RefCount.increment]
          split <;> rfl
  induction steps generalizing object with
  | nil => exact ⟨object, lookup, rfl, nonfinal⟩
  | @cons value values state middle final first _ ih =>
    cases value with
    | tagged => cases first; exact ih lookup nonfinal
    | heap holder =>
      cases first with
      | heap found =>
        by_cases same : address = holder
        · subst same
          rw [lookup] at found
          cases found
          obtain ⟨later, laterLookup, payload, kept⟩ :=
            ih (Heap.insert_self _ _ _) (step _ nonfinal)
          exact ⟨later, laterLookup, payload, kept⟩
        · exact ih (by simpa [State.replaceObject, Heap.insert, same] using lookup) nonfinal
    | scalar => cases first

/-- The release of one object whose count a decrement leaves nonzero keeps the object allocated and
changes no other object. -/
theorem SynchronousRelease.heap_of_nonfinal {address : Address} {object : HeapObject}
    {state later : State} (release : SynchronousRelease [.heap address] state [] later)
    (lookup : state.heap address = some object)
    (nonfinal : object.header.references.decrementNonfinal.isSome) :
    (later.heap address).isSome ∧
      ∀ target, target ≠ address → later.heap target = state.heap target := by
  have empty : ∀ {worklist : List Value} {state later : State},
      SynchronousRelease worklist state [] later → worklist = [] → later = state := by
    intro _ _ _ release nil
    cases release with
    | refl => rfl
    | tail step _ =>
      subst nil
      cases step
  cases release with
  | tail step rest =>
    cases step with
    | uncounted found =>
      rw [empty rest rfl]
      exact ⟨by rw [found]; rfl, fun _ _ => rfl⟩
    | nonfinal =>
      rw [empty rest rfl]
      exact ⟨by simp [State.replaceObject], fun target different => by
        simp [State.replaceObject, Heap.insert, different]⟩
    | final found final =>
      rw [lookup] at found
      cases found
      generalize object.header.references = references at final nonfinal
      cases final <;> cases nonfinal

/-- Without a known layout, the heap decrement runs exactly its synchronous release worklist. -/
theorem ReferenceDecrement.genericHeap_iff {address : Address} {check : Bool} {before after : State} :
    ReferenceDecrement (.heap address) 1 check false none before after ↔
      SynchronousRelease [.heap address] before [] after := by
  constructor
  · intro step
    cases step with
    | genericHeap _ release => exact release
  · exact fun release => .genericHeap rfl release

/-- The shared application with its release as a reference decrement, for any callee. -/
theorem sharedApplyClosure_iff_referenceDecrement {call : Name → List Value → State → State → Value → Prop}
    {closure : Value} {arguments : List Value} {state state' : State} {result : Value} :
    sharedApplyClosure call closure arguments state state' result ↔
      ∃ address object function fixedArgs incremented released,
        closure = .heap address ∧ state.heap address = some object ∧
        object.header.references ≠ .singleThreaded 1 ∧
        object.payload = .closure function (fixedArgs.length + arguments.length) fixedArgs ∧
        0 < arguments.length ∧ fixedArgs.length + arguments.length ≤ 16 ∧
        Increments fixedArgs state incremented ∧
        ReferenceDecrement (.heap address) 1 false false none incremented released ∧
        call function (fixedArgs ++ arguments) released state' result := by
  simp only [sharedApplyClosure, ReferenceDecrement.genericHeap_iff]

/--
The saturating application of `closure` to `arguments` with the call relation `call`: the
exclusive application (`exclusiveApplyClosure`) or the shared one (`sharedApplyClosure`). The
two exclude each other by the count of the closure object.
-/
def saturatingApplyClosure (call : Name → List Value → State → State → Value → Prop)
    (closure : Value) (arguments : List Value) (state state' : State) (result : Value) : Prop :=
  exclusiveApplyClosure call closure arguments state state' result ∨
    sharedApplyClosure call closure arguments state state' result

/-- `primitives` with `applyClosure` replaced by `applyClosure`, for instance by the saturating
applications `saturatingApplyClosure call` of `lean_apply_n`. -/
def Primitives.withApplyClosure (primitives : Primitives)
    (applyClosure : Value → List Value → State → State → Value → Prop) : Primitives :=
  { primitives with applyClosure := applyClosure }

end CertiLean.Runtime
