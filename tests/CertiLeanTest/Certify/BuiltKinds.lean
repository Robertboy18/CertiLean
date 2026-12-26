/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Built.Bytes
import CertiLean.Tactic.Certify.Certify

/-!
# One held heap with an object of every kind

`exists_kinds` applies the existence theorems of `BuiltObjects.lean` and `BuiltScalarArrays.lean`
one after the other: from every held heap of every program a later one has a string, a big number, a
constructor object with both, a closure, a thunk and a reference to it, an array of the last two
that has two references, and a byte array. So the memories of `EndToEnd.BuiltRuns` hold data whose
parts are counted objects, and the theorems fit together: each takes the memory that the one before
it gives.
-/

namespace CertiLeanTest.Certify.BuiltKinds

open Lean
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime (State HeapObject)
open CertiLean.Source.Model (arrayObject intObject)

variable {need : RouteNeeds} {strings : Prop} {code : Name → Value} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state : State} {memory : Memory.State}

/-- The constructor `Prod.mk`. -/
def pair : Lean.Compiler.LCNF.CtorInfo :=
  { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

/-- **From every held heap a later one has an object of every kind**: at the addresses from the
next one on, the string `"Lean"`, the big number `2 ^ 64`, the pair of the
two, a closure of `function` with the pair as its fixed argument, a thunk with the closure as its
value, a reference to the thunk, an array with the reference, the thunk and the number 7, which has
two references, and the byte array of 1, 2 and 3. -/
theorem exists_kinds (held : HeapHeld need code strings reserved allocation state memory)
    {function : Name} {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code function = .pointer functionBlock functionOffset) :
    ∃ later laterState laterMemory,
      HeapHeld need code strings reserved later laterState laterMemory ∧
      laterState.heap state.next = some (.initialString "Lean") ∧
      laterState.heap (state.next + 1) = some (intObject (2 ^ 64)) ∧
      laterState.heap (state.next + 2) =
        some (constructorWith pair [.heap state.next, .heap (state.next + 1)] [] []) ∧
      laterState.heap (state.next + 3) =
        some (.initialClosure function 2 [.heap (state.next + 2)]) ∧
      laterState.heap (state.next + 4) =
        some ⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.heap (state.next + 3))) none⟩ ∧
      laterState.heap (state.next + 5) =
        some ⟨⟨.singleThreaded 1, 253, 0⟩, .ref (some (.heap (state.next + 4)))⟩ ∧
      laterState.heap (state.next + 6) =
        some ((arrayObject 3 [.heap (state.next + 5), .heap (state.next + 4), .tagged 7])
          |>.withReferences (.singleThreaded 2)) ∧
      laterState.heap (state.next + 7) =
        some ⟨⟨.singleThreaded 1, 248, 1⟩, .scalarArray 1 3 3 [1, 2, 3]⟩ := by
  have heap (values : List CertiLean.Runtime.Value)
      (each : ∀ value ∈ values, value.IsObject) : CertiLean.Runtime.allObjectValues values := each
  obtain ⟨_, _, -, -, -, first⟩ := held.exists_string "Lean" (by decide)
  obtain ⟨_, -, second⟩ := first.exists_bigNumber (2 ^ 64)
  obtain ⟨_, -, third⟩ := second.exists_constructor (info := pair)
    (fields := [.heap state.next, .heap (state.next + 1)])
    (by unfold CertiLean.CtorReady; decide) rfl
    (.cons (second.pointer (object := .initialString "Lean") (by
        simp [State.allocate, CertiLean.Runtime.Heap.insert]))
      (.cons (second.pointer (object := intObject (2 ^ 64)) (by
        simp [State.allocate, CertiLean.Runtime.Heap.insert])) .nil))
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject])) (words := []) (bytes := []) rfl rfl
  obtain ⟨_, -, fourth⟩ := third.exists_closure (function := function) (arity := 2)
    (fixedArgs := [.heap (state.next + 2)]) (by decide) Nat.one_lt_two codePointer
    (.cons (third.pointer (object := constructorWith pair
      [.heap state.next, .heap (state.next + 1)] [] []) (by
        simp [State.allocate, CertiLean.Runtime.Heap.insert])) .nil)
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject]))
  obtain ⟨_, -, fifth⟩ := fourth.exists_cell
    (object := ⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.heap (state.next + 3))) none⟩)
    ⟨Nat.one_pos, rfl, rfl, trivial, trivial⟩ rfl rfl
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject])) (by
      intro child member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, fourth.pointer (object := .initialClosure function 2 [.heap (state.next + 2)]) (by
        simp [State.allocate, State.allocateClosure, CertiLean.Runtime.Heap.insert])⟩)
  obtain ⟨_, -, sixth⟩ := fifth.exists_cell
    (object := ⟨⟨.singleThreaded 1, 253, 0⟩, .ref (some (.heap (state.next + 4)))⟩)
    ⟨Nat.one_pos, rfl, rfl, trivial⟩ rfl rfl
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject])) (by
      intro child member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, fifth.pointer
        (object := ⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.heap (state.next + 3))) none⟩) (by
          simp [State.allocate, State.allocateClosure, CertiLean.Runtime.Heap.insert])⟩)
  obtain ⟨_, -, seventh⟩ := sixth.exists_array (capacity := 3)
    (elements := [.heap (state.next + 5), .heap (state.next + 4), .tagged 7])
    (by unfold Source.Model.CapacityFits; decide) (Nat.le_refl 3)
    (heap _ (by simp [CertiLean.Runtime.Value.IsObject]))
    (.cons (sixth.pointer
        (object := ⟨⟨.singleThreaded 1, 253, 0⟩, .ref (some (.heap (state.next + 4)))⟩) (by
          simp [State.allocate, State.allocateClosure, CertiLean.Runtime.Heap.insert]))
      (.cons (sixth.pointer
        (object := ⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.heap (state.next + 3))) none⟩) (by
          simp [State.allocate, State.allocateClosure, CertiLean.Runtime.Heap.insert]))
        (.cons ⟨.tagged 7 (by decide), trivial⟩ .nil)))
  obtain ⟨_, -, eighth⟩ := seventh.exists_count (address := state.next + 6)
    (object := arrayObject 3 [.heap (state.next + 5), .heap (state.next + 4), .tagged 7])
    (by simp [State.allocate, State.allocateClosure, CertiLean.Runtime.Heap.insert]) rfl
    Nat.two_pos (by decide)
  obtain ⟨_, -, last⟩ := eighth.exists_scalarArray (elementBytes := 1) (size := 3) (capacity := 3)
    (bytes := [1, 2, 3]) (by decide) rfl (Nat.le_refl 3) (by decide)
  refine ⟨_, _, _, last, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [State.allocate, State.allocateClosure, State.replaceObject,
      CertiLean.Runtime.Heap.insert, Nat.add_assoc]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_kinds

/-- A new object keeps the storage of the byte arrays (`ByteStorage`) when its own byte array, if it
is one, has it. These are the instances of `ScalarFact.allocate` at `byteSpace_fact` and
`byteOwner_fact`: nothing is asked of a scalar array of another width. -/
example (before : ByteStorage allocation state memory)
    (held : HeapHeld need code strings reserved allocation state memory)
    {later : BlockAllocation} {laterMemory : Memory.State} {object : HeapObject}
    (_after : HeapHeld need code strings reserved later (state.allocate object).1 laterMemory)
    (ext : allocation.Extends later) (keep : memory.PreservesExistingBlocks laterMemory)
    (fresh : ∀ n cap xs, object.payload = .scalarArray 1 n cap xs →
      ByteSpace laterMemory (later.embedding state.next) cap ∧
        ByteOwner laterMemory (later.embedding state.next) cap) :
    ByteStorage later (state.allocate object).1 laterMemory :=
  ⟨byteSpace_fact.allocate before.1 held ext keep fun n cap xs eq => (fresh n cap xs eq).1,
    byteOwner_fact.allocate before.2 held ext keep fun n cap xs eq => (fresh n cap xs eq).2⟩

end CertiLeanTest.Certify.BuiltKinds
