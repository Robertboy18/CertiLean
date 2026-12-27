/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount

/-!
# Closures

Closure allocation in the source runtime model. The source semantics observes a partial
application as one allocation of a closure that already contains its complete fixed-argument
prefix:

* `HeapObject.initialClosure`: the live closure object, reference count one, tag 245.
* `State.allocateClosure`: the allocation of that object at `state.next`.
* `PartialApplication`: the source transition of a partial application at a known arity.

The generated C allocates the closure with `lean_alloc_closure` and fills it with
`lean_closure_set`; `Runtime/Concrete/ClosureBlock.lean` relates the memory after those calls to
`HeapObject.initialClosure` directly.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- A live Lean closure containing its initialized fixed-argument prefix. -/
def HeapObject.initialClosure
    (function : Name) (arity : Nat) (fixedArgs : List Value) :
    HeapObject where
  header := {
    references := .singleThreaded 1
    tag := SpecialTag.closure.encode
    other := 0
  }
  payload := .closure function arity fixedArgs

/-- The initial closure is valid under any `limits` when it has fewer fixed arguments than its
arity and every fixed argument is an object value. -/
theorem HeapObject.initialClosure_valid
    (function : Name) (arity : Nat) (fixedArgs : List Value)
    (harity : fixedArgs.length < arity)
    (hobjects : allObjectValues fixedArgs) :
    (HeapObject.initialClosure function arity fixedArgs).Valid limits := by
  simp [HeapObject.Valid, HeapObject.initialClosure, RefCount.Live,
    Nat.zero_lt_of_lt harity, harity, hobjects]

/-- Allocate a closure whose semantic fixed-argument prefix is initialized. -/
def State.allocateClosure
    (state : State) (function : Name) (arity : Nat)
    (fixedArgs : List Value) :
    State × Value :=
  state.allocate (HeapObject.initialClosure function arity fixedArgs)

/-- After `State.allocateClosure`, the old `state.next` holds the initial closure. -/
@[simp]
theorem State.allocateClosure_lookup
    (state : State) (function : Name) (arity : Nat)
    (fixedArgs : List Value) :
    (state.allocateClosure function arity fixedArgs).1.heap state.next =
      some (HeapObject.initialClosure function arity fixedArgs) := by
  simp [State.allocateClosure]

/--
The source transition of a partial application of `function` at arity `arity`: the state
allocates `HeapObject.initialClosure function arity fixedArgs` at `state.next` and the result is
that heap address.

In impure LCNF a partial application follows explicit boxing, so every fixed argument is an
object value (`allObjectValues`), the representation a closure payload stores.
-/
structure PartialApplication
    (function : Name) (arity : Nat) (fixedArgs : List Value)
    (state state' : State) (result : Value) : Prop where
  allocation :
    state.allocateClosure function arity fixedArgs = (state', result)
  argumentsObjectValues :
    allObjectValues fixedArgs

/-- The state after a partial application is the state of `State.allocateClosure`. -/
theorem PartialApplication.state_eq
    (application :
      PartialApplication function arity fixedArgs state state' result) :
    state' = (state.allocateClosure function arity fixedArgs).1 := by
  exact congrArg Prod.fst application.allocation.symm

/-- The result of a partial application is the heap address `state.next` of the new closure. -/
theorem PartialApplication.result_eq
    (application :
      PartialApplication function arity fixedArgs state state' result) :
    result = .heap state.next := by
  calc
    result = (state.allocateClosure function arity fixedArgs).2 :=
      congrArg Prod.snd application.allocation.symm
    _ = .heap state.next := by
      simp [State.allocateClosure]

end CertiLean.Runtime
