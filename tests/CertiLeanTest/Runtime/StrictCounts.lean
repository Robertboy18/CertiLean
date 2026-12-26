/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.Reached
import CertiLean.EndToEnd.Closing.Closure.SharedReached
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls

/-!
# The statements about single-threaded counts

Each example states one theorem about single-threaded (not saturated) counts with the type it had
before the reference count invariants admitted saturated counts, and proves it by the theorem of
that name or by the general theorem over a predicate on counts
(`State.ShapesWith` through `singleThreaded_of_shapes`, `OwnedCounts`). Where a predicate of that type was
broadened since (`State.ShapesOf`, `State.CountedHeap`), the example states the old body of the
predicate. `OwnedSingleThreaded` meets its old body exactly when it holds.

The old statements of `Increment.reaches_of` and `Increments.reaches_of`, without
`RefCount.KeepsKind`, are false since `Reaches` passes saturated holders: an increment by one of a
multi-threaded object without room saturates it, and its fields are reached after the increment and
not before (`multiThreadedHolder`).
-/

namespace CertiLeanTest.Runtime.StrictCounts

open Lean
open CertiLean.Runtime
open CertiLean.EndToEnd

section
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

example {program : CheckedProgram} {code : Name → Concrete.Value} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) :
    state.SingleThreadedHeap ∧ state.HeapBelowNext :=
  reached.singleThreaded_below

end

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The shapes of single-threaded counts carry a heap of single-threaded objects over. -/
private theorem singleThreaded_of_shapes {state later : State} (single : state.SingleThreadedHeap)
    (shapes : later.ShapesWith (∃ references, · = .singleThreaded references) state) :
    later.SingleThreadedHeap := fun address object lookup =>
  have ⟨_, before, _, kind⟩ := shapes address object lookup
  kind.mpr (single _ _ before)

example {state : State} {address : Address} {replacement : HeapObject}
    (single : state.SingleThreadedHeap) (references : Nat)
    (counted : replacement.header.references = .singleThreaded references) :
    (state.replaceObject address replacement).SingleThreadedHeap :=
  single.replaceObject references counted

example {worklist worklist' : List Value} {state state' : State}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (single : state.SingleThreadedHeap) : state'.SingleThreadedHeap :=
  singleThreaded_of_shapes single (step.shapesWith fun _ _ => RefCount.decrementNonfinal_singleThreaded)

example {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state')
    (single : state.SingleThreadedHeap) : state'.SingleThreadedHeap :=
  singleThreaded_of_shapes single (release.shapesWith fun _ _ => RefCount.decrementNonfinal_singleThreaded)

example {value : Value} {count : Nat} {check : Bool} {state later : State}
    (step : Increment value count check false state later) (single : state.SingleThreadedHeap)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    later.SingleThreadedHeap :=
  singleThreaded_of_shapes single (step.shapesWith fun address object same lookup =>
    RefCount.increment_singleThreaded (room address object · same lookup))

-- `State.CountedHeap` admits saturated counts now; the old body admits single-threaded ones.
example {state : State} (single : state.SingleThreadedHeap) : state.CountedHeap :=
  single.singleOrStuck.countedHeap

example {state : State} (single : state.SingleThreadedHeap) :
    ∀ address object, state.heap address = some object →
      object.header.references = .uncounted ∨
        ∃ references, object.header.references = .singleThreaded references :=
  fun address object lookup => .inr (single address object lookup)

example {bound : Nat} {state : CertiLean.Runtime.State} (bounded : HeapCountsAtMost bound state) :
    state.SingleThreadedHeap :=
  bounded.singleThreaded

-- The old body of `OwnedSingleThreaded`.
example {owned : List Lean.FVarId} {state : State} :
    OwnedSingleThreaded owned state ↔
      ∀ address, Reaches state (owned.filterMap state.read) address →
        ∃ object references, state.heap address = some object ∧
          object.header.references = .singleThreaded references :=
  ⟨fun single address reaches =>
      have ⟨object, lookup, references, counted⟩ := single address reaches
      ⟨object, references, lookup, counted⟩,
    fun single address reaches =>
      have ⟨object, references, lookup, counted⟩ := single address reaches
      ⟨object, lookup, references, counted⟩⟩

example {owned borrowed : List Lean.FVarId} {state : State}
    (ready : OwnedLocalsReady owned borrowed state) (strict : state.SingleThreadedHeap) :
    OwnedSingleThreaded owned state :=
  ready.ownedSingleThreaded strict

-- `State.ShapesOf` keeps single-threaded or saturated counts now; the old body keeps
-- single-threaded ones.
example {owned owned' : List Lean.FVarId} {state later : State}
    (single : OwnedSingleThreaded owned state)
    (shapes : ∀ address object', later.heap address = some object' →
      ∃ object, state.heap address = some object ∧ object'.payload = object.payload ∧
        ((∃ references, object'.header.references = .singleThreaded references) ↔
          ∃ references, object.header.references = .singleThreaded references))
    (ready : LocalsReady later owned')
    (roots : ∀ address, Value.heap address ∈ owned'.filterMap later.read →
      Reaches state (owned.filterMap state.read) address) :
    OwnedSingleThreaded owned' later :=
  OwnedCounts.of_shapesOf (fun _ held => .inr held) single shapes ready roots

example {owned : List Lean.FVarId} {state later : State} {objectId : Lean.FVarId}
    {value : Value} (single : OwnedSingleThreaded (objectId :: owned) state)
    (ready : LocalsReady state (objectId :: owned)) (bounded : state.HeapBelowNext)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state [] later) :
    OwnedSingleThreaded owned later :=
  single.release ready bounded read release

example {owned : List Lean.FVarId} {state : State} {writtenId : Lean.FVarId} {value : Value}
    (single : OwnedSingleThreaded owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name) :
    OwnedSingleThreaded owned (state.write writtenId value) :=
  single.write fresh

example {owned : List Lean.FVarId} {state later : State} {objectId : Lean.FVarId}
    {value : Value} {count : Nat} {check : Bool}
    (single : OwnedSingleThreaded owned state) (read : state.read objectId = some value)
    (reached : ∀ address, value = .heap address →
      Reaches state (owned.filterMap state.read) address)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : Increment value count check false state later)
    (ready : LocalsReady later (List.replicate count objectId ++ owned)) :
    OwnedSingleThreaded (List.replicate count objectId ++ owned) later :=
  single.increment read reached room step ready

example {arguments owned : List Lean.FVarId} {state : State} {objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo} {objectId : Lean.FVarId}
    (single : OwnedSingleThreaded (arguments ++ owned) state) (bounded : state.HeapBelowNext)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name) :
    OwnedSingleThreaded (objectId :: owned)
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) :=
  OwnedCounts.allocateConstructor (counts := (∃ references, · = .singleThreaded references))
    ⟨1, rfl⟩ single bounded values fresh

-- `CallsTakeCounted` with its old body, and tagged-word calls meet it.
example (call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    CallsTakeCounted call =
      ∀ ⦃function arguments state returnState result⦄,
        call function arguments state returnState result →
        ∀ address object, CertiLean.Runtime.Value.heap address ∈ arguments →
          state.heap address = some object → object.header.references ≠ .stuck :=
  rfl

example {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (tagged : TaggedWordCalls call) : CallsTakeCounted call :=
  tagged.takesCounted

/-- A constructor with the field `.heap 1` and a multi-threaded count without room for one more
increment. -/
def multiThreadedObject : HeapObject :=
  ⟨⟨.multiThreaded (0x60000000 - 1), 0, 0⟩, .constructor [.heap 1] [] []⟩

/-- A state whose one object, at `0`, is `multiThreadedObject`. -/
def multiThreadedHolder : State where
  locals := fun _ => none
  heap := Heap.empty.insert 0 multiThreadedObject
  next := 2

/-- `[.heap 0]` reaches no object of `multiThreadedHolder` but `0`: its holder is multi-threaded. -/
theorem multiThreadedHolder_reaches {target : Address}
    (reaches : Reaches multiThreadedHolder [.heap 0] target) : target = 0 := by
  cases reaches with
  | root member => simpa using member
  | field _ lookup single _ _ | closureField _ lookup single _ _ =>
    simp only [multiThreadedHolder, Heap.insert, Heap.empty] at lookup
    split at lookup
    · cases lookup
      rcases single with stuck | ⟨_, single⟩
      · cases stuck
      · cases single
    · cases lookup
  | element _ _ _ held => cases held

/-- An increment by one of the object of `multiThreadedHolder` saturates its count, and the
saturated holder passes its field: `[.heap 0]` reaches `1` after it. -/
theorem multiThreadedHolder_increment (check : Bool) :
    ∃ later, Increment (.heap 0) 1 check false multiThreadedHolder later ∧
      Reaches later [.heap 0] 1 := by
  refine ⟨_, .heap (object := multiThreadedObject) rfl, ?_⟩
  exact .field (object := multiThreadedObject.withReferences .stuck)
    (.root (List.mem_singleton_self _)) rfl (.inl rfl) rfl (List.mem_singleton_self _)

-- The statement of `Increment.reaches_of` without `RefCount.KeepsKind` is false.
example : ¬ ∀ {value : Value} {count : Nat} {check : Bool} {state later : State},
    Increment value count check false state later → ∀ {worklist : List Value} {target : Address},
      Reaches later worklist target → Reaches state worklist target := fun old =>
  have ⟨_, step, reaches⟩ := multiThreadedHolder_increment false
  nomatch multiThreadedHolder_reaches (old step reaches)

-- The statement of `Increments.reaches_of` without `RefCount.KeepsKind` is false.
example : ¬ ∀ {values worklist : List Value} {state final : State},
    Increments values state final → ∀ {target : Address},
      Reaches final worklist target → Reaches state worklist target := fun old =>
  have ⟨_, step, reaches⟩ := multiThreadedHolder_increment true
  nomatch multiThreadedHolder_reaches (old (.cons step (.nil _)) reaches)

end CertiLeanTest.Runtime.StrictCounts
