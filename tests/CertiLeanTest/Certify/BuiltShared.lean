/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Built.Objects
import CertiLean.Tactic.Certify.Certify

/-!
# A held heap whose objects are all shared

The example of the independent review of the claims at built memories: from the initial memory of a
program, with no reserved block, a caller makes four objects and gives each of them two references:

* the array `#[5, 7]` with capacity 4;
* a constructor object with one object field, which is the array, one `size_t` field 9 and one scalar
  byte 42;
* the string `"Lean"`;
* a closure with a chosen C function, the arity 3 and the constructor object and the string as fixed
  arguments.

`exists_shared` says that such a memory exists and that its heap is held in every part
(`HeapHeld .all`), so the condition of the claims `EndToEnd.BuiltRuns` is met by a heap in which no
object has the count 1. It holds from every held heap of every program; `initial_shared` is the
instance at the initial memory of the program of `keep`.
-/

namespace CertiLeanTest.Certify.BuiltShared

open Lean
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime (State HeapObject)
open CertiLean.Source.Model (arrayObject)

/-- A constructor with one object field, one `size_t` field and one scalar byte. -/
def mixed : Lean.Compiler.LCNF.CtorInfo :=
  { name := `Mixed.mk, cidx := 0, size := 1, usize := 1, ssize := 1 }

/-- The object with two references. -/
abbrev twice (object : HeapObject) : HeapObject := object.withReferences (.singleThreaded 2)

variable {code : Name → Value} {reserved : Block → Prop} {allocation : BlockAllocation}
  {state : State} {memory : Memory.State}

/-- **From every held heap a later one has four more objects with two references each**: an array, a
constructor object with an object field, a `size_t` field and a scalar byte, a string and a closure.
Every older object is kept. -/
theorem exists_shared (held : HeapHeld .all code True reserved allocation state memory)
    {function : Name} {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code function = .pointer functionBlock functionOffset) :
    ∃ later laterState laterMemory,
      HeapHeld .all code True reserved later laterState laterMemory ∧
      laterState.heap state.next = some (twice (arrayObject 4 [.tagged 5, .tagged 7])) ∧
      laterState.heap (state.next + 1) =
        some (twice (constructorWith mixed [.heap state.next] [9] [42])) ∧
      laterState.heap (state.next + 2) = some (twice (.initialString "Lean")) ∧
      laterState.heap (state.next + 3) =
        some (twice (.initialClosure function 3
          [.heap (state.next + 1), .heap (state.next + 2)])) ∧
      ∀ address object, state.heap address = some object →
        laterState.heap address = some object := by
  have boxed (world : BlockAllocation) {n : Nat} (small : n < 2 ^ 63) :
      world.ValueRelation (.tagged n) (.long (taggedWord n)) := ⟨.tagged _ small, trivial⟩
  have heap (values : List CertiLean.Runtime.Value)
      (each : ∀ value ∈ values, value.IsObject) : CertiLean.Runtime.allObjectValues values := each
  -- The array.
  obtain ⟨_, -, array⟩ := held.exists_array (capacity := 4) (elements := [.tagged 5, .tagged 7])
    (by unfold Source.Model.CapacityFits; decide) (by decide)
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject]))
    (.cons (boxed _ (by decide)) (.cons (boxed _ (by decide)) .nil))
  obtain ⟨_, -, arrayTwice⟩ := array.exists_count (address := state.next)
    (object := arrayObject 4 [.tagged 5, .tagged 7]) (by
      simp [State.allocate, CertiLean.Runtime.Heap.insert]) rfl Nat.two_pos (by decide)
  -- The constructor object, whose object field is the array.
  obtain ⟨_, -, mixedOne⟩ := arrayTwice.exists_constructor (info := mixed)
    (fields := [.heap state.next]) (by unfold CertiLean.CtorReady; decide) rfl
    (.cons (arrayTwice.pointer (object := twice (arrayObject 4 [.tagged 5, .tagged 7])) (by
      simp [State.allocate, State.replaceObject, CertiLean.Runtime.Heap.insert])) .nil)
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject])) (words := [9]) (bytes := [42]) rfl rfl
  obtain ⟨_, -, mixedTwice⟩ := mixedOne.exists_count (address := state.next + 1)
    (object := constructorWith mixed [.heap state.next] [9] [42]) (by
      simp [State.allocate, State.replaceObject, CertiLean.Runtime.Heap.insert]) rfl Nat.two_pos
    (by decide)
  -- The string.
  obtain ⟨_, _, -, -, -, string⟩ := mixedTwice.exists_string "Lean" (by decide)
  obtain ⟨_, -, stringTwice⟩ := string.exists_count (address := state.next + 2)
    (object := .initialString "Lean") (by
      simp [State.allocate, State.replaceObject, CertiLean.Runtime.Heap.insert]) rfl Nat.two_pos
    (by decide)
  -- The closure, with the last two as fixed arguments.
  obtain ⟨_, -, closure⟩ := stringTwice.exists_closure (function := function) (arity := 3)
    (fixedArgs := [.heap (state.next + 1), .heap (state.next + 2)]) (by decide) (by simp)
    codePointer
    (.cons (stringTwice.pointer
        (object := twice (constructorWith mixed [.heap state.next] [9] [42])) (by
          simp [State.allocate, State.replaceObject, CertiLean.Runtime.Heap.insert]))
      (.cons (stringTwice.pointer (object := twice (.initialString "Lean")) (by
        simp [State.allocate, State.replaceObject, CertiLean.Runtime.Heap.insert])) .nil))
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject]))
  obtain ⟨_, -, last⟩ := closure.exists_count (address := state.next + 3)
    (object := .initialClosure function 3 [.heap (state.next + 1), .heap (state.next + 2)]) (by
      simp [State.allocate, State.allocateClosure, State.replaceObject,
        CertiLean.Runtime.Heap.insert]) rfl Nat.two_pos (by decide)
  refine ⟨_, _, _, last, ?_, ?_, ?_, ?_, fun address object found => ?_⟩
  case refine_5 =>
    have below := held.wellFormed.heapBelowNext address object found
    have other (offset : Nat) : address ≠ state.next + offset :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le below (Nat.le_add_right _ _))
    simp [State.allocate, State.allocateClosure, State.replaceObject,
      CertiLean.Runtime.Heap.insert, Nat.add_assoc, other, Nat.ne_of_lt below, found]
  all_goals
    simp [State.allocate, State.allocateClosure, State.replaceObject,
      CertiLean.Runtime.Heap.insert, Nat.add_assoc]

/-- Returns its argument. -/
def keep (xs : List Nat) : List Nat := xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keep

/-- **The example from the initial memory of a program**, with no reserved block: a later heap has the
four objects, and it is held in every part. -/
theorem initial_shared {function : Name} {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code function = .pointer functionBlock functionOffset) :
    ∃ initial allocation state memory later laterState laterMemory,
      Global.initialMemory keep.certified.program.input = some initial ∧ initial = memory ∧
      StaticStart keep.certified.program (fun _ => False) allocation state memory ∧
      HeapHeld .all code True (fun _ => False) later laterState laterMemory ∧
      laterState.heap state.next = some (twice (arrayObject 4 [.tagged 5, .tagged 7])) ∧
      laterState.heap (state.next + 1) =
        some (twice (constructorWith mixed [.heap state.next] [9] [42])) ∧
      laterState.heap (state.next + 2) = some (twice (.initialString "Lean")) ∧
      laterState.heap (state.next + 3) =
        some (twice (.initialClosure function 3
          [.heap (state.next + 1), .heap (state.next + 2)])) := by
  obtain ⟨initial, found, address, first, objects, world⟩ :=
    keep.certified.input.emptyInitialWorld
  have started : StaticStart keep.certified.program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, found, world, fun _ => False.elim, rfl⟩
  obtain ⟨later, laterState, laterMemory, held, array, mixed, string, closure, -⟩ :=
    exists_shared (started.heapHeld (need := .all) (strings := True)) codePointer
  exact ⟨initial, first, _, initial, later, laterState, laterMemory, found, rfl, started, held, array,
    mixed, string, closure⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_shared initial_shared

end CertiLeanTest.Certify.BuiltShared
