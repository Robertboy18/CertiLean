/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.ObjTagHeader
public import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# Discriminants of any kind from the heap-shape invariant

The run of the `lean_obj_tag` callee from the header relation (`ObjectTagCalleeRuns.of_headers`,
`ObjectTagCalleeRuns.of_others`) asks that every value of the local inspected by an object
`cases` be a discriminant of any kind (`ObjectHeaderDiscriminant`): a tagged payload below `2^32`
or the address of a heap object of any kind. This module proves that premise from the heap-shape
invariant (`HeapInvariant`) of the routes:

* `ObjectShape.Holds.headerDiscriminant`: a value of every shape other than `live` is a
  discriminant of any kind (a constructor, tree or fields shape bounds the tagged payloads by
  `UInt32.size`, and an address of every shape is the address of a heap object);
* `HeapInvariant.headerDiscriminants`: in every state with the invariant, the value of a local
  whose claimed shape implies a shape other than `live` is a discriminant of any kind.

Unlike `HeapInvariant.discriminantShape`, nothing is asked of the payload of the object: a
`fields` shape holds at the address of a string, a big number, an array or an object of every
other kind. Both results hold for every shape witness, state, local and value.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open CertiLean

/-- A value of a shape other than `live` is a discriminant of any kind
(`ObjectHeaderDiscriminant`): a tagged payload below `UInt32.size` or the address of an object of
the heap. The proof names no case of `ObjectShape.Holds`: each case other than `live` is a tagged
payload below `UInt32.size`, the address of an object of the heap, or a relation (as `TreeHolds`)
whose cases are. -/
theorem ObjectShape.Holds.headerDiscriminant {state : CertiLean.Runtime.State}
    {shape : ObjectShape} {value : CertiLean.Runtime.Value}
    (holds : shape.Holds state.heap value) (notLive : shape ≠ .live) :
    CertiLean.CompCert.V318.Concrete.Runtime.ObjectHeaderDiscriminant state value := by
  cases holds
  all_goals first
    | exact absurd rfl notLive
    | exact .tagged _ ‹_›
    | exact .heap _ _ ‹_›
    | rename_i inner
      cases inner <;> first
        | exact .tagged _ ‹_›
        | exact .heap _ _ ‹_›

/-- **The premise `discriminants` of `ObjectTagCalleeRuns.of_headers` and `.of_others`**
(`Body/ObjTagCallee.lean`, `Heap/HeaderKeeps.lean`) over the states with the invariant: when the
shape the witness claims for `discriminant` implies a shape other than `live`, every state with
the invariant that reads a value from `discriminant` satisfies `ObjectHeaderDiscriminant` for
it. -/
theorem HeapInvariant.headerDiscriminants {shapes : ShapeContext} {discriminant : FVarId}
    {shape : ObjectShape} (implies : ShapeImplies (shapes discriminant) (some shape) = true)
    (notLive : shape ≠ .live) :
    ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
      HeapInvariant shapes sourceState → sourceState.read discriminant = some value →
        CertiLean.CompCert.V318.Concrete.Runtime.ObjectHeaderDiscriminant sourceState value :=
  fun _ _ invariant read =>
    (Shaped.implies implies (invariant.localsShaped read) shape rfl).headerDiscriminant notLive

end CertiLean.Simulation.Concrete.Heap
