/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.ClosureApplication
import CertiLean.Source.Ownership.Reuse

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
2. It calls `function` on `fixedArgs ++ arguments` with the call relation `call` from the
   incremented state.
3. After the callee returns (the order of Lean 4.35, below), it releases its reference to the
   closure with `lean_dec_ref` (`ReferenceDecrement (.heap address) 1 false false none`: the synchronous release worklist from
   the closure). This release reads the count again, so it is final and frees a counted closure
   when the callee has released the other references.

This is the order of `lean_apply_n` in Lean 4.35. Lean 4.37 runs `lean_dec_ref` on the closure before
the call (`Runtime/Concrete/ClosureApply.lean`), so there the callee runs without the caller's reference to
the closure. The Clight counterpart is the rule `shared` of
`ClosureApplicationRuntimeLayer.Call` (`Simulation/Concrete/Layers/ClosureApplication.lean`).

`exclusiveApplyClosure` (`Runtime/ClosureApplication.lean`) is unchanged. An application
that does not saturate the closure or saturates it with
arguments to spare, an arity above 16 and a closure value that is not a heap object have no
transition in either rule.

* `sharedApplyClosure`: the shared case;
* `saturatingApplyClosure`: the exclusive or the shared case, the saturating applications of
  `lean_apply_n` at an arity of at most 16;
* `Primitives.withApplyClosure`: primitives with their closure applications replaced. The
  level-(1) claim `EndToEnd.EntryCountedRefinesWith` reads its source model through it;
  `EndToEnd.EntryCountedRefines` takes the closure applications of `Source.Model.prims` (none),
  and a claim about bodies that apply a closure takes `saturatingApplyClosure call`, where the
  source application has runs.
-/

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
* the call of `function` on `fixedArgs ++ arguments` goes from `incremented` to `returnState`
  with result `result`;
* `state'` is `returnState` after the generic decrement of the closure
  (`ReferenceDecrement (.heap address) 1 false false none`).
-/
def sharedApplyClosure (call : Name → List Value → State → State → Value → Prop)
    (closure : Value) (arguments : List Value) (state state' : State) (result : Value) : Prop :=
  ∃ address object function fixedArgs incremented returnState,
    closure = .heap address ∧
      state.heap address = some object ∧
      object.header.references ≠ .singleThreaded 1 ∧
      object.payload = .closure function (fixedArgs.length + arguments.length) fixedArgs ∧
      0 < arguments.length ∧
      fixedArgs.length + arguments.length ≤ 16 ∧
      Increments fixedArgs state incremented ∧
      call function (fixedArgs ++ arguments) incremented returnState result ∧
      SynchronousRelease [.heap address] returnState [] state'

/-- Without a known layout, the heap decrement runs exactly its synchronous release worklist. -/
theorem ReferenceDecrement.genericHeap_iff {address : Address} {check : Bool} {before after : State} :
    ReferenceDecrement (.heap address) 1 check false none before after ↔
      SynchronousRelease [.heap address] before [] after := by
  constructor
  · intro step
    cases step with
    | genericHeap _ release => exact release
  · exact fun release => .genericHeap rfl release

/-- The shared application with the original post-call reference decrement, for any callee. -/
theorem sharedApplyClosure_iff_referenceDecrement {call : Name → List Value → State → State → Value → Prop}
    {closure : Value} {arguments : List Value} {state state' : State} {result : Value} :
    sharedApplyClosure call closure arguments state state' result ↔
      ∃ address object function fixedArgs incremented returnState,
        closure = .heap address ∧ state.heap address = some object ∧
        object.header.references ≠ .singleThreaded 1 ∧
        object.payload = .closure function (fixedArgs.length + arguments.length) fixedArgs ∧
        0 < arguments.length ∧ fixedArgs.length + arguments.length ≤ 16 ∧
        Increments fixedArgs state incremented ∧ call function (fixedArgs ++ arguments) incremented returnState result ∧
        ReferenceDecrement (.heap address) 1 false false none returnState state' := by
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
