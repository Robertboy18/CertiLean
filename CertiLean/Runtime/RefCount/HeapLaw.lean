/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.PartialApply
public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Simulation.Concrete.Body.Once.Read
public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Source.Ownership.CasesLayoutSteps

/-!
# Relations that hold along every run of the counted model

A run of the counted model changes the heap in five ways: it allocates an object, changes the
count of one, replaces a constructor by a constructor, erases an object, or leaves the heap alone.
A relation between states that composes and holds along these changes (`HeapLaw`) holds along every
step, every run and every closed call, for every program:

* `HeapLaw.release`, `HeapLaw.decrement`, `HeapLaw.delete`: a release, a reference decrement of
  every kind and a deletion;
* `Primitives.KeepsAll primitives rel`: every transition of `primitives` is a step of `rel`, the
  calls, decrements and deletions too. `HeapLaw.prims`: those of the source model are;
  `Primitives.KeepsAll.withPartialApply`, `.withWarmCells` and `.closedCall`: so are the concrete
  partial applications, the warm reads of once cells and the closed calls of a module;
* `HeapLaw.evalLet`, `HeapLaw.exec`: a `let` and a run.

The instance here is `State.KeepsConstructors`: below the heap frontier an address is not used
again, and a constructor stays one. It is what a deletion needs from the calls between the read
that shows the object to be a constructor and the `del`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `object.IsConstructor`: the payload of `object` is that of a constructor. -/
def HeapObject.IsConstructor (object : HeapObject) : Prop :=
  ∃ objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes

/-- `HeapLaw rel`: the relation `rel` between states composes and holds along the basic changes of
the heap: to a state with the same heap and frontier, along an allocation, along a change of the
count of an object, along the replacement of a constructor by a constructor, and along an
erasure. -/
structure HeapLaw (rel : State → State → Prop) : Prop where
  ofHeap : ∀ {state later : State}, later.heap = state.heap → later.next = state.next →
    rel state later
  trans : ∀ {first second third : State}, rel first second → rel second third → rel first third
  allocate : ∀ (state : State) (object : HeapObject), rel state (state.allocate object).1
  references : ∀ {state : State} {address : Address} {object : HeapObject}
    (references : RefCount), state.heap address = some object →
      rel state (state.replaceObject address (object.withReferences references))
  constructor : ∀ {state : State} {address : Address} {object replacement : HeapObject},
    state.heap address = some object → object.IsConstructor → replacement.IsConstructor →
      rel state (state.replaceObject address replacement)
  erase : ∀ (state : State) (address : Address), rel state (state.eraseObject address)

/-- `primitives.KeepsAll rel`: every transition of `primitives` is a step of `rel`: those of
`Primitives.Keeps`, the calls, the decrements and the deletions. -/
structure Primitives.KeepsAll (primitives : Primitives) (rel : State → State → Prop) : Prop
    extends primitives.Keeps rel where
  call : ∀ {name : Name} {arguments : List Value} {state later : State} {result : Value},
    primitives.call name arguments state later result → rel state later
  decrement : ∀ {value : Value} {count : Nat} {check persistent : Bool} {objects : Option Nat}
    {state later : State},
    primitives.decrement value count check persistent objects state later → rel state later
  delete : ∀ {value : Value} {state later : State},
    primitives.delete value state later → rel state later

variable {rel : State → State → Prop}

/-- A relation of `HeapLaw` holds from every state to itself. -/
theorem HeapLaw.refl (law : HeapLaw rel) (state : State) : rel state state :=
  law.ofHeap rfl rfl

/-- A release is a step of every relation of `HeapLaw`: each of its steps keeps the state, changes
a count or erases an object. -/
theorem HeapLaw.release (law : HeapLaw rel) {worklist worklist' : List Value} {state later : State}
    (release : SynchronousRelease worklist state worklist' later) : rel state later := by
  induction release with
  | refl => exact law.refl _
  | tail step _ rest =>
      refine law.trans ?_ rest
      cases step with
      | tagged | uncounted => exact law.refl _
      | nonfinal lookup _ => exact law.references _ lookup
      | final => exact law.erase _ _

/-- The release of a prefix of the fields of a constructor is a step of every relation of
`HeapLaw`: each field releases its child and is then replaced in the constructor. -/
theorem HeapLaw.releaseFields (law : HeapLaw rel) {address : Address} {start count : Nat}
    {state later : State} (fields : ConstructorReleaseFields address start count state later) :
    rel state later := by
  induction fields with
  | zero => exact law.refl _
  | succ field _ next =>
      refine law.trans ?_ next
      cases field with
      | intro _ _ _ release lookup payload _ =>
          exact law.trans (law.release release) (law.constructor lookup ⟨_, _, _, payload⟩
            ⟨_, _, _, by rw [HeapObject.withObjectField, payload]⟩)

/-- A reference decrement of every kind is a step of every relation of `HeapLaw`. -/
theorem HeapLaw.decrement (law : HeapLaw rel) {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state later : State}
    (step : ReferenceDecrement value count check persistent objects state later) :
    rel state later := by
  cases step with
  | persistent | taggedChecked => exact law.refl _
  | genericHeap _ release | knownShared _ _ _ release => exact law.release release
  | knownExclusive _ _ _ _ _ fields => exact law.trans (law.releaseFields fields) (law.erase _ _)

/-- A deletion is a step of every relation of `HeapLaw`. -/
theorem HeapLaw.delete (law : HeapLaw rel) {value : Value} {state later : State}
    (step : DeleteObject value state later) : rel state later := by
  cases step with
  | tagged | scalar => exact law.refl _
  | heap => exact law.erase _ _

/-- **Every transition of the source primitives is a step of every relation of `HeapLaw`.** -/
theorem HeapLaw.prims (law : HeapLaw rel) : Source.Model.prims.KeepsAll rel :=
  { Source.Ownership.Invariant.prims_keeps law.refl law.allocate with
    call := fun step =>
      Source.Model.Prim.keeps law.refl law.trans law.allocate law.references step
    decrement := fun step => law.decrement step
    delete := fun step => law.delete step }

/-- The concrete partial applications are steps of every relation of `HeapLaw`: each allocates a
closure. -/
theorem Primitives.KeepsAll.withPartialApply {primitives : Primitives}
    (keeps : primitives.KeepsAll rel) (law : HeapLaw rel) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).KeepsAll rel :=
  { keeps with
    partialApply := fun step => by
      obtain ⟨_, _, _, _, rfl, _⟩ := closurePartialApply_iff.mp step
      exact law.allocate _ _ }

/-- The warm reads of the once cells `cells` are steps of every relation of `HeapLaw`: a warm read
keeps the state. -/
theorem Primitives.KeepsAll.withWarmCells {primitives : Primitives}
    (keeps : primitives.KeepsAll rel) (law : HeapLaw rel) (cells : Name → Option Value) :
    (primitives.withWarmCells cells).KeepsAll rel :=
  { keeps with
    call := fun step => by
      dsimp only [Primitives.withWarmCells] at step
      split at step
      · cases step
        exact law.refl _
      · exact keeps.call step }

/-- A `let` evaluation is a step of every relation of `HeapLaw` that the transitions of the
primitives are steps of. -/
theorem HeapLaw.evalLet (law : HeapLaw rel) {primitives : Primitives}
    (keeps : primitives.KeepsAll rel) {state evaluated : (model primitives).State} {type : Expr}
    {value : LetValue .impure} {result : (model primitives).Value}
    (evaluation : EvalLet (model primitives) state type value evaluated result) :
    rel state evaluated := by
  cases evaluation with
  | literal step => exact keeps.literal step
  | erased => exact law.refl _
  | closureApply _ _ step => exact keeps.applyClosure step
  | constructor _ allocation =>
      change ConstructorAllocation _ _ _ _ _ at allocation
      unfold ConstructorAllocation at allocation
      split at allocation
      · rw [allocation.1]
        exact law.refl _
      · have equal : (state.allocateConstructor _ _).1 = evaluated := congrArg Prod.fst allocation
        rw [← equal]
        exact law.allocate _ _
  | objectProjection _ step => exact (ObjectProjection.preservesState step) ▸ law.refl _
  | usizeProjection _ step => exact (USizeProjection.preservesState step) ▸ law.refl _
  | scalarProjection _ step => exact (ScalarProjection.preservesState step) ▸ law.refl _
  | fullApply _ step => exact keeps.call step
  | partialApply _ step => exact keeps.partialApply step
  | reset _ step => exact keeps.reset step
  | reuse _ _ step => exact keeps.reuse step
  | box _ step => exact keeps.box step
  | unbox _ step => exact keeps.unbox step
  | isShared _ step => exact (IsShared.preservesState step) ▸ law.refl _

/-- An object field store is a step of every relation of `HeapLaw`. -/
theorem HeapLaw.objectSet (law : HeapLaw rel) {object value : Value} {index : Nat}
    {state later : State} (set : ObjectSet object index value state later) : rel state later := by
  cases set with
  | constructor lookup payload =>
      exact law.constructor lookup ⟨_, _, _, payload⟩
        ⟨_, _, _, by rw [HeapObject.withObjectField, payload]⟩

/-- A `size_t` field store is a step of every relation of `HeapLaw`. -/
theorem HeapLaw.usizeSet (law : HeapLaw rel) {object value : Value} {index : Nat}
    {state later : State} (set : USizeSet object index value state later) : rel state later := by
  cases set with
  | constructor lookup payload =>
      exact law.constructor lookup ⟨_, _, _, payload⟩
        ⟨_, _, _, by rw [HeapObject.withUSizeField, payload]⟩

/-- A scalar field store is a step of every relation of `HeapLaw`. -/
theorem HeapLaw.scalarSet (law : HeapLaw rel) {byteOrder : ByteOrder} {object value : Value}
    {wordIndex offset : Nat} {type : Expr} {state later : State}
    (set : ScalarSet byteOrder object wordIndex offset value type state later) :
    rel state later := by
  cases set with
  | constructor lookup payload =>
      exact law.constructor lookup ⟨_, _, _, payload⟩
        ⟨_, _, _, by rw [HeapObject.withScalarBytes, payload]⟩

/-- A tag store is a step of every relation of `HeapLaw`. -/
theorem HeapLaw.setTag (law : HeapLaw rel) {object : Value} {tag : Nat} {state later : State}
    (set : SetTag object tag state later) : rel state later := by
  cases set with
  | constructor lookup payload =>
      exact law.constructor lookup ⟨_, _, _, payload⟩ ⟨_, _, _, payload⟩

/-- **Every run is a step of every relation of `HeapLaw`** that the transitions of the primitives
are steps of (`Exec.keeps`). -/
theorem HeapLaw.exec (law : HeapLaw rel) {primitives : Primitives}
    (keeps : primitives.KeepsAll rel) {joins : JoinEnv} {state : State} {code : Code .impure}
    {result : ExecResult (model primitives)}
    (execution : Exec (model primitives) joins state code result) : rel state result.state :=
  (CertiLean.Exec.keeps (rt := model primitives) (fun _ => True) rel law.refl law.trans
    (fun _ _ _ => ⟨trivial, law.ofHeap rfl rfl⟩)
    (fun evaluation _ => ⟨trivial, law.evalLet keeps evaluation⟩)
    (fun set _ => ⟨trivial, law.objectSet set⟩) (fun set _ => ⟨trivial, law.usizeSet set⟩)
    (fun set _ => ⟨trivial, law.scalarSet set⟩) (fun set _ => ⟨trivial, law.setTag set⟩)
    (fun step _ => ⟨trivial, Increment.keeps law.refl law.references step⟩)
    (fun step _ => ⟨trivial, keeps.decrement step⟩)
    execution (.inl fun step _ => ⟨trivial, keeps.delete step⟩) trivial).1.2

/-- **Every closed call of a module is a step of every relation of `HeapLaw`** that the
transitions of the primitives are steps of: a call binds its parameters on the heap of the caller,
runs the body, whose calls are steps by induction (`Source.closedCall_induction`), and returns to
the locals of the caller. -/
theorem Primitives.KeepsAll.closedCall {primitives : Primitives}
    (keeps : primitives.KeepsAll rel) (law : HeapLaw rel) {P : List (Decl .impure)}
    {R : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state later result, R name arguments state later result →
        Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state later result) :
    Primitives.KeepsAll { primitives with call := R } rel :=
  { keeps with
    call := fun called => by
      refine Source.closedCall_induction (rt := model primitives)
        (T := fun _ _ state later _ => rel state later) (fun _ _ _ _ _ step => keeps.call step) ?_
        (closed _ _ _ _ _ called)
      intro inner _ innerKeeps _ _ _ _ _ _ _ _ _ binding execution
      have entry := State.heap_next_of_bindParams binding
      exact law.trans (law.ofHeap entry.1 entry.2) (law.trans
        (law.exec (primitives := { primitives with call := inner })
          { keeps with call := fun call => innerKeeps _ _ _ _ _ call } execution)
        (law.ofHeap rfl rfl)) }

/-- `state.KeepsConstructors later`: from a state below its heap frontier, `later` is below its
frontier, which is not lower, and every object of `later` at an address below the frontier of
`state` is at an address of an object of `state`, and is a constructor when that one is. -/
def State.KeepsConstructors (state later : State) : Prop :=
  state.HeapBelowNext → later.HeapBelowNext ∧ state.next ≤ later.next ∧
    ∀ address, address < state.next → ∀ found, later.heap address = some found →
      ∃ before, state.heap address = some before ∧ (before.IsConstructor → found.IsConstructor)

/-- The replacement of an object by one that is a constructor when the old one is keeps the
constructors. -/
theorem State.KeepsConstructors.replaceObject {state : State} {address : Address}
    {object replacement : HeapObject} (lookup : state.heap address = some object)
    (stays : object.IsConstructor → replacement.IsConstructor) :
    state.KeepsConstructors (state.replaceObject address replacement) := by
  refine fun bounded => ⟨state.replaceObject_heapBelowNext address object replacement bounded
    lookup, Nat.le_refl _, fun other _ found foundLookup => ?_⟩
  by_cases same : other = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at foundLookup
    exact ⟨object, lookup, foundLookup ▸ stays⟩
  · simp only [State.replaceObject, Heap.insert_other _ _ _ _ same] at foundLookup
    exact ⟨found, foundLookup, id⟩

/-- **The counted model keeps the constructors below the heap frontier**, along every step, run and
closed call: an allocation takes the frontier as its address, and no step but a deletion or a last
decrement removes a constructor. -/
theorem State.keepsConstructors_law : HeapLaw State.KeepsConstructors where
  ofHeap heap next bounded :=
    ⟨fun address object lookup => by
        rw [heap] at lookup
        rw [next]
        exact bounded address object lookup,
      Nat.le_of_eq next.symm, fun _ _ found lookup => ⟨found, heap ▸ lookup, id⟩⟩
  trans first second bounded :=
    have kept := first bounded
    have next := second kept.1
    ⟨next.1, Nat.le_trans kept.2.1 next.2.1, fun address below _ lookup =>
      have ⟨_, middleLookup, last⟩ :=
        next.2.2 address (Nat.lt_of_lt_of_le below kept.2.1) _ lookup
      have ⟨before, beforeLookup, start⟩ := kept.2.2 address below _ middleLookup
      ⟨before, beforeLookup, last ∘ start⟩⟩
  allocate state object bounded :=
    ⟨state.allocate_heapBelowNext object bounded, Nat.le_succ _, fun address below found lookup =>
      ⟨found, (state.allocate_preserves_lookup object address (Nat.ne_of_lt below)).symm.trans
        lookup, id⟩⟩
  references _ lookup := .replaceObject lookup id
  constructor lookup _ after := .replaceObject lookup fun _ => after
  erase state address bounded :=
    ⟨state.eraseObject_heapBelowNext address bounded, Nat.le_refl _, fun _ _ found lookup =>
      ⟨found, (State.eraseObject_heap_some lookup).2, id⟩⟩

end CertiLean.Runtime
