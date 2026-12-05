/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Literal
import LeanCodegen.Runtime.RefCount.Encoding

/-!
# Ground statics and `lean_mark_persistent`

The source rules of `LeanCodegen/Runtime/Literal.lean` for the static objects of Lean 4.35, on
small concrete heaps:

* `pair_markPersistent`: `lean_mark_persistent` on the pair `("lean", 3)` marks the pair, pops the
  boxed `3` and marks the string, so both end uncounted and the string is the ground static
  string `HeapObject.groundString "lean"` (`persistentState_heap`);
* `persistent_markPersistent`: marking the result again changes nothing;
* `literal_markPersistent`: the literal `"lean"` from the empty state, marked persistent, is the
  ground static string at address 0;
* `groundString_encodes`: the count of the ground string is encoded by `m_rc = 0`;
* `greeting_call`: under `Primitives.withGroundStatics`, the call of the ground declaration
  `greeting` returns the address of its static string and leaves the state unchanged;
* `closed_reads`: a closed term whose initializer is the literal `"lean"`: the first read through
  `lean_obj_once` allocates the string and marks it persistent, a second read returns the stored
  address and changes nothing.
-/

namespace LeanCodegenTest.Heap.Persistent

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Runtime

/-- The constructor information of a pair of two boxed fields. -/
def pairInfo : CtorInfo := ⟨`Prod.mk, 0, 2, 0, 0⟩

/-- The pair `("lean", 3)` with the string at address 0, count 1. -/
def pairObject : HeapObject :=
  HeapObject.initialConstructor pairInfo [.heap 0, .tagged 3]

/-- The string `"lean"` at address 0 and the pair at address 1, both with count 1. -/
def pairState : State :=
  ((State.empty.allocate (HeapObject.initialString "lean")).1.allocate pairObject).1

/-- `pairState` with both objects uncounted. -/
def persistentState : State :=
  (pairState.replaceObject 1 (pairObject.withReferences .uncounted)).replaceObject 0
    (HeapObject.groundString "lean")

/--
`lean_mark_persistent` on the pair marks the pair, pushes `3` and the string (the string first, so
`3` is on top), pops `3` and marks the string.
-/
theorem pair_markPersistent : MarkPersistent (.heap 1) pairState persistentState :=
  .tail (.mark (object := pairObject) rfl
      (by simp [pairObject, HeapObject.initialConstructor]) rfl) <|
    .tail (.tagged 3 _ _) <|
    .tail (.mark (object := HeapObject.initialString "lean") rfl
      (by simp [HeapObject.initialString]) rfl) <|
    .refl _ _

/-- After marking, the string is the ground static string and the pair is uncounted. -/
theorem persistentState_heap :
    persistentState.heap 0 = some (HeapObject.groundString "lean") ∧
      persistentState.heap 1 = some (pairObject.withReferences .uncounted) :=
  ⟨rfl, rfl⟩

/-- Marking the pair again stops at the pair, which is already uncounted. -/
theorem persistent_markPersistent :
    MarkPersistent (.heap 1) persistentState persistentState :=
  .tail (.persistent (object := pairObject.withReferences .uncounted) rfl rfl) (.refl _ _)

/--
The literal `"lean"` from the empty state allocates at address 0, and marking the result persistent
leaves the ground static string there.
-/
theorem literal_markPersistent (limits : RuntimeLimits) :
    ∃ state' result, LiteralEvaluation limits (.str "lean") State.empty state' result ∧
      result = .heap 0 ∧
      MarkPersistent result state' (state'.replaceObject 0 (HeapObject.groundString "lean")) :=
  have evaluation : LiteralEvaluation limits (.str "lean") State.empty _ _ := .string
  ⟨_, _, evaluation, (LiteralEvaluation.markPersistent_string evaluation).1,
    (LiteralEvaluation.markPersistent_string evaluation).2⟩

/-- The count of a ground static string is encoded by `m_rc = 0`. -/
theorem groundString_encodes (text : String) :
    RefCount.Encodes (HeapObject.groundString text).header.references 0 := by
  simp [RefCount.Encodes]

/-- One ground declaration, `greeting`, whose static object is at address 0. -/
def statics : Name → Option Address :=
  fun name => if name = `greeting then some 0 else none

theorem greeting_static : statics `greeting = some 0 := by
  simp [statics]

/-- The ground static string `"lean"` at address 0. -/
def staticState : State :=
  (State.empty.allocate (HeapObject.groundString "lean")).1

/-- The reference `((lean_object*)(greeting))` reads address 0 and changes nothing. -/
theorem greeting_read : GroundStaticRead statics `greeting [] staticState staticState (.heap 0) :=
  .read greeting_static rfl rfl

/--
For all primitives, the call of `greeting` under `withGroundStatics statics` returns address 0 from
`staticState` and leaves it unchanged, and that is its only result.
-/
theorem greeting_call (primitives : Primitives) :
    (primitives.withGroundStatics statics).call `greeting [] staticState staticState (.heap 0) ∧
      ∀ state' result,
        (primitives.withGroundStatics statics).call `greeting [] staticState state' result →
          state' = staticState ∧ result = .heap 0 := by
  refine ⟨by simpa [Primitives.withGroundStatics, greeting_static] using greeting_read, ?_⟩
  intro state' result call
  have read : GroundStaticRead statics `greeting [] staticState state' result := by
    simpa [Primitives.withGroundStatics, greeting_static] using call
  obtain ⟨equal, equal'⟩ := read.deterministic greeting_read
  exact ⟨equal, equal'⟩

/-- The initializer of a closed term whose value is the string literal `"lean"`. -/
def leanInit (limits : RuntimeLimits) : State → State → Value → Prop :=
  LiteralEvaluation limits (.str "lean")

/--
From the empty state, the first read of the closed term stores address 0, which holds the ground
static string and is persistent; a second read returns address 0 and changes nothing.
-/
theorem closed_reads (limits : RuntimeLimits) :
    ∃ state', ClosedConstantRead (leanInit limits) none State.empty (some (.heap 0)) state'
        (.heap 0) ∧
      state'.heap 0 = some (HeapObject.groundString "lean") ∧ state'.Persistent (.heap 0) ∧
      ClosedConstantRead (leanInit limits) (some (.heap 0)) state' (some (.heap 0)) state'
        (.heap 0) :=
  have evaluation : LiteralEvaluation limits (.str "lean") State.empty _ _ := .string
  have first : ClosedConstantRead (leanInit limits) none State.empty (some (.heap 0)) _ (.heap 0) :=
    .initial evaluation (LiteralEvaluation.markPersistent_string evaluation).2
  ⟨_, first, rfl, (first.persistent fun _ none => nomatch none).2, .stored _ _⟩

/--
The statement of the retired `Primitives.withGroundStatics_call_static`:
a call of a simple ground declaration under `withGroundStatics` is exactly its static read, by
unfolding `withGroundStatics` at a name with a static address.
-/
example {primitives : Primitives}
    {statics : Name → Option Address} {name : Name} {address : Address}
    (static : statics name = some address) (arguments : List Value) (state state' : State)
    (result : Value) :
    (primitives.withGroundStatics statics).call name arguments state state' result ↔
      GroundStaticRead statics name arguments state state' result := by
  simp [Primitives.withGroundStatics, static]

end LeanCodegenTest.Heap.Persistent
