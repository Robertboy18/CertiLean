/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.NestedCalls
public import CertiLean.Simulation.Concrete.Heap.TableKeeping

/-!
# Calls never change a fixed object

A persistent object has no count: it is a static object of the C file, or `lean_mark_persistent`
marked it, as it does with the value of a closed term. A constructor object, a closure, an array, a
string or a big number is written in place only when it has exactly one reference, and the value of a
finished task is never written. So when such an object is persistent it never changes, and nothing
frees it. It is a fixed object here (`HeapObject.Fixed`). A reference is different: `ST.Ref.set`
writes to a persistent one too, and `Thunk.get` to a persistent thunk. This module proves for the
runs of checked bodies that they change no fixed object:

* `State.KeepsFixed state later`: every fixed object of `state` is in `later` the same object, with
  its header and its payload;
* the steps of the model: allocations, counts, releases, setters of a counted object
  (`State.KeepsFixed.replaceObject`) and the calls of the tables of standard externs
  (`State.TableStep.keepsFixed`);
* `Primitives.KeepsFixed`: every step of the primitives keeps them, a deletion when its object
  is counted. The primitives of the counted route do (`Source.Model.routePrims_keepsFixed`);
* `Exec.keepsFixed`: **a run of code that passes the checks of the setters and the deletions
  (`InPlaceAtWith`) keeps every fixed object**, for these checks say that a setter and a deletion
  act on a counted object;
* `State.KeepsObjects`: the same with what the checks need after a call: no other object is persistent,
  and a constructor object is still one. `KeepObjects` says this of the calls of a function;
* `BodyCall.keepsObjects`, `SourceFunction.InPlace.call`, `keepObjects_worldCalls`: **so does every
  call of a function of a checked module, with the closures that it applies at every nesting depth**,
  when the calls of the other functions do.

All results hold for every module, every heap below its frontier and every run. They are about the
source model alone.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-! ## The steps of the model -/

/-- **A fixed object**: it is persistent, and it is of a kind that `lean_mark_persistent` marks with
all that it refers to in the model (`Payload.persistentChildren?`): a constructor object, a closure,
an array, a scalar array, a string, a big number or a task that has finished. Lean's runtime and its
compiled code write to an object of the first six kinds only when it has exactly one reference, so
never to a fixed one, and they never change the value of a finished task. A persistent reference,
thunk or promise can change, and so can a task without a value. -/
structure HeapObject.Fixed (object : HeapObject) : Prop where
  uncounted : object.header.references = .uncounted
  kind : object.payload.persistentChildren?.isSome = true

/-- **Every fixed object of `state` is in `later` the same object**, with its header and its
payload. -/
def State.KeepsFixed (state later : State) : Prop :=
  ∀ ⦃address object⦄, state.heap address = some object → object.Fixed →
    later.heap address = some object

namespace State.KeepsFixed

variable {first second third state : State} {address : Address} {object : HeapObject}

theorem refl (state : State) : state.KeepsFixed state := fun _ _ lookup _ => lookup

theorem trans (one : first.KeepsFixed second) (two : second.KeepsFixed third) :
    first.KeepsFixed third := fun _ _ lookup fixed => two (one lookup fixed) fixed

/-- A state with the same heap has the same fixed objects. -/
theorem of_heap (same : second.heap = first.heap) : first.KeepsFixed second :=
  fun _ _ lookup _ => same ▸ lookup

/-- An allocation writes only the frontier. -/
theorem allocate (state : State) (object : HeapObject) (bounded : state.HeapBelowNext) :
    state.KeepsFixed (state.allocate object).1 := fun _ _ lookup _ => by
  rw [state.allocate_preserves_lookup object _ (Nat.ne_of_lt (bounded _ _ lookup))]
  exact lookup

/-- The replacement of a counted object keeps the fixed objects. -/
theorem replaceObject (lookup : state.heap address = some object)
    (counted : object.header.references ≠ .uncounted) (replacement : HeapObject) :
    state.KeepsFixed (state.replaceObject address replacement) := by
  intro other found there fixed
  have different : other ≠ address := by
    rintro rfl
    cases lookup.symm.trans there
    exact counted fixed.uncounted
  simpa [State.replaceObject, Heap.insert, different] using there

/-- The free of a counted object keeps the fixed objects. -/
theorem eraseObject (lookup : state.heap address = some object)
    (counted : object.header.references ≠ .uncounted) :
    state.KeepsFixed (state.eraseObject address) := by
  intro other found there fixed
  have different : other ≠ address := by
    rintro rfl
    cases lookup.symm.trans there
    exact counted fixed.uncounted
  simpa [State.eraseObject, Heap.erase, different] using there

/-- A change of the count of an object keeps the fixed objects when it leaves a persistent count as
it is. -/
theorem references (lookup : state.heap address = some object) {references : RefCount}
    (stays : object.header.references = .uncounted → references = .uncounted) :
    state.KeepsFixed (state.replaceObject address (object.withReferences references)) := by
  by_cases counted : object.header.references = .uncounted
  · intro other found there _
    by_cases same : other = address
    · subst same
      cases lookup.symm.trans there
      simp only [State.replaceObject, Heap.insert_self, Option.some.injEq]
      rw [stays counted, HeapObject.withReferences, ← counted]
    · simpa [State.replaceObject, Heap.insert, same] using there
  · exact replaceObject lookup counted _

end State.KeepsFixed

/-- An increment keeps the fixed objects: it leaves a persistent count as it is. -/
theorem Increment.keepsFixed {value : Value} {count : Nat} {check persistent : Bool}
    {state later : State} (step : Increment value count check persistent state later) :
    state.KeepsFixed later := by
  cases step with
  | persistent | taggedChecked => exact .refl _
  | heap lookup => exact .references lookup fun uncounted => by rw [uncounted]; rfl

/-- The increments of a list of values keep the fixed objects. -/
theorem Increments.keepsFixed {values : List Value} {state later : State}
    (increments : Increments values state later) : state.KeepsFixed later := by
  induction increments with
  | nil => exact .refl _
  | cons first _ rest => exact first.keepsFixed.trans rest

/-- A decrement that frees nothing keeps the fixed objects. -/
theorem DecrementNonfinal.keepsFixed {value : Value} {check persistent : Bool}
    {objects : Option Nat} {state later : State}
    (step : DecrementNonfinal value check persistent objects state later) :
    state.KeepsFixed later := by
  cases step with
  | persistent | taggedChecked => exact .refl _
  | heap lookup decrement =>
      exact .references lookup fun uncounted => by
        rw [uncounted] at decrement
        cases decrement
        rfl

/-- A release keeps the fixed objects, with everything that it frees. -/
theorem SynchronousRelease.keepsFixed {worklist worklist' : List Value} {state later : State}
    (release : SynchronousRelease worklist state worklist' later) : state.KeepsFixed later :=
  fun _ _ lookup fixed => release.heap_uncounted lookup fixed.uncounted

/-- The release of the fields of a constructor keeps every fixed object at another address. -/
theorem ConstructorReleaseFields.heap_uncounted {address other : Address} {start count : Nat}
    {state later : State} {object : HeapObject}
    (fields : ConstructorReleaseFields address start count state later)
    (different : other ≠ address)
    (lookup : state.heap other = some object) (uncounted : object.header.references = .uncounted) :
    later.heap other = some object := by
  induction fields with
  | zero => exact lookup
  | succ field _ next =>
      refine next ?_
      cases field with
      | intro _ _ _ release _ _ _ =>
          simpa [State.replaceObject, Heap.insert, different] using
            release.heap_uncounted lookup uncounted

/-- The release of the fields of a counted constructor and its free keep the fixed objects. -/
theorem ConstructorReleaseFields.keepsFixed {address : Address} {start count : Nat}
    {state later : State} {object : HeapObject}
    (fields : ConstructorReleaseFields address start count state later)
    (lookup : state.heap address = some object)
    (counted : object.header.references ≠ .uncounted) :
    state.KeepsFixed (later.eraseObject address) := by
  intro other found there fixed
  have different : other ≠ address := by
    rintro rfl
    cases lookup.symm.trans there
    exact counted fixed.uncounted
  simpa [State.eraseObject, Heap.erase, different] using
    fields.heap_uncounted different there fixed.uncounted

/-- **A reference decrement keeps the fixed objects**, with everything that it frees. -/
theorem ReferenceDecrement.keepsFixed {value : Value} {count : Nat} {check persistent : Bool}
    {objects : Option Nat} {state later : State}
    (step : ReferenceDecrement value count check persistent objects state later) :
    state.KeepsFixed later := by
  intro other object lookup fixed
  cases step with
  | persistent | taggedChecked => exact lookup
  | genericHeap _ release | knownShared _ _ _ release =>
      exact release.heap_uncounted lookup fixed.uncounted
  | knownExclusive _ exclusive _ single _ fields =>
      exact fields.keepsFixed exclusive (by rw [single]; exact nofun) lookup fixed

/-- **The heap changes of a call of the tables keep the fixed objects.** -/
theorem State.TableStep.keepsFixed {state later : State} (step : state.TableStep later)
    (bounded : state.HeapBelowNext) : state.KeepsFixed later := by
  induction step with
  | refl => exact .refl _
  | trans one _ first second => exact (first bounded).trans (second (one.keepsBelow bounded).1)
  | allocate state object _ => exact .allocate state object bounded
  | increment step => exact step.keepsFixed
  | decrement step => exact step.keepsFixed
  | erase lookup counted => exact .eraseObject lookup counted
  | payload _ lookup counted => exact .replaceObject lookup counted _
  | count lookup counted _ => exact .replaceObject lookup counted _

/-! ## The primitives -/

/-- The calls of `call` from a state below its heap frontier keep the fixed objects. -/
def KeepFixed (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃name : Name⦄ ⦃arguments : List Value⦄ ⦃state later : State⦄ ⦃result : Value⦄,
    call name arguments state later result → state.HeapBelowNext → state.KeepsFixed later

/-- **`later` has the objects of `state` as Lean's own code leaves them**: from a state below its heap
frontier every fixed object is the same object (`KeepsFixed`), only an object that was persistent
before is persistent (`KeepsCounted`), and a constructor object that is still there is one
(`KeepsConstructors`). -/
def State.KeepsObjects (state later : State) : Prop :=
  (state.HeapBelowNext → state.KeepsFixed later) ∧
    state.KeepsCounted later ∧ state.KeepsConstructors later

/-- The calls of `call` keep the objects (`State.KeepsObjects`). This is what the results about the
states of a program ask of a function without a certificate. -/
def KeepObjects (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃name : Name⦄ ⦃arguments : List Value⦄ ⦃state later : State⦄ ⦃result : Value⦄,
    call name arguments state later result → state.KeepsObjects later

theorem KeepObjects.fixed {call : Name → List Value → State → State → Value → Prop}
    (keeps : KeepObjects call) : KeepFixed call := fun _ _ _ _ _ called => (keeps called).1

theorem KeepObjects.inPlace {call : Name → List Value → State → State → Value → Prop}
    (keeps : KeepObjects call) : KeepInPlace call := fun _ _ _ _ _ called => (keeps called).2

/-- **Every step of `primitives` keeps the fixed objects**, from a state below its heap frontier, and
a deletion when its object is counted. -/
structure Primitives.KeepsFixed (primitives : Primitives) : Prop where
  literal : ∀ {literal state later value}, primitives.literal literal state later value →
    state.HeapBelowNext → state.KeepsFixed later
  call : KeepFixed primitives.call
  partialApply : KeepFixed primitives.partialApply
  applyClosure : ∀ {closure arguments state later result},
    primitives.applyClosure closure arguments state later result →
      state.HeapBelowNext → state.KeepsFixed later
  reset : ∀ {fields object state later result},
    primitives.reset fields object state later result →
      state.HeapBelowNext → state.KeepsFixed later
  reuse : ∀ {object info updateHeader arguments state later result},
    primitives.reuse object info updateHeader arguments state later result →
      state.HeapBelowNext → state.KeepsFixed later
  box : ∀ {type value state later result}, primitives.box type value state later result →
    state.HeapBelowNext → state.KeepsFixed later
  unbox : ∀ {type value state later result}, primitives.unbox type value state later result →
    state.HeapBelowNext → state.KeepsFixed later
  decrement : ∀ {value count check persistent objects state later},
    primitives.decrement value count check persistent objects state later →
      state.HeapBelowNext → state.KeepsFixed later
  delete : ∀ {value state later}, primitives.delete value state later →
    (∀ address object, value = .heap address → state.heap address = some object →
      object.header.references ≠ .uncounted) → state.KeepsFixed later

/-- The primitives of the source model keep the fixed objects. -/
theorem _root_.CertiLean.Source.Model.prims_keepsFixed :
    Source.Model.prims.KeepsFixed where
  literal step bounded := by
    cases step with
    | natMPZ | string => exact .allocate _ _ bounded
    | _ => exact .refl _
  call _ _ _ _ _ step bounded := by
    obtain ⟨grows | increment | ⟨_, _, _, increment, drop, grows⟩, -, -⟩ :=
      Source.Model.Prim.frame bounded step
    · exact fun _ _ lookup _ => grows.2 _ _ lookup
    · exact increment.keepsFixed
    · exact (increment.keepsFixed.trans drop.keepsFixed).trans
        fun _ _ lookup _ => grows.2 _ _ lookup
  partialApply _ _ _ _ _ step := False.elim step
  applyClosure step := False.elim step
  reset step := False.elim step
  reuse step := False.elim step
  box step bounded := by
    cases step with
    | uint8 | uint16 | uint32 => exact .refl _
    | _ => exact .allocate _ _ bounded
  unbox step _ := by
    rw [UnboxEvaluation.preservesState step]
    exact .refl _
  decrement step _ := step.keepsFixed
  delete step counted := by
    cases step with
    | tagged | scalar => exact .refl _
    | heap lookup => exact .eraseObject lookup (counted _ _ rfl lookup)

namespace Primitives.KeepsFixed

variable {primitives : Primitives}

/-- The bound on the tags of a `cases` changes no step. -/
theorem withSmallTags (keeps : primitives.KeepsFixed) (small : Bool) :
    (primitives.withSmallTags small).KeepsFixed :=
  { keeps with }

/-- The calls of all tables, when they are there, keep the fixed objects. -/
theorem withTablesIf (keeps : primitives.KeepsFixed)
    (externs : Source.Model.Externs) :
    (primitives.withTablesIf externs).KeepsFixed := by
  cases externs
  · exact keeps
  · exact { keeps with
      call := fun _ _ _ _ _ called bounded => (Primitives.withTables_call called).elim
        (keeps.call · bounded) (·.keepsFixed bounded) }

/-- The concrete partial applications allocate their closure. -/
theorem withPartialApply (keeps : primitives.KeepsFixed) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).KeepsFixed :=
  { keeps with
    partialApply := fun _ _ _ _ _ step bounded => by
      obtain ⟨_, _, _, _, rfl, _⟩ := closurePartialApply_iff.mp step
      exact .allocate _ _ bounded }

/-- The warm reads of once cells keep the state. -/
theorem withWarmCells (keeps : primitives.KeepsFixed) (cells : Name → Option Value) :
    (primitives.withWarmCells cells).KeepsFixed :=
  { keeps with
    call := fun _ _ _ _ _ called bounded => by
      dsimp only [Primitives.withWarmCells] at called
      split at called
      · cases called
        exact .refl _
      · exact keeps.call called bounded }

end Primitives.KeepsFixed

/-- The source primitives of the counted route keep the fixed objects. -/
theorem _root_.CertiLean.Source.Model.routePrims_keepsFixed
    (externs : Source.Model.Externs) (smallTags : Bool) :
    (Source.Model.routePrims externs smallTags).KeepsFixed :=
  (Source.Model.prims_keepsFixed.withSmallTags smallTags).withTablesIf externs

/-! ## Runs -/

section Runs

variable {primitives : Primitives} {fieldReads : Bool}

/-- A `let` keeps the fixed objects. -/
theorem EvalLet.keepsFixed (keeps : primitives.KeepsFixed)
    {state later : (model primitives).State} {type : Expr} {value : LetValue .impure}
    {result : (model primitives).Value}
    (evaluated : EvalLet (model primitives) state type value later result)
    (bounded : State.HeapBelowNext state) : State.KeepsFixed state later := by
  have same : State.KeepsFixed state state := .refl _
  cases evaluated with
  | literal step => exact keeps.literal step bounded
  | erased => exact same
  | closureApply _ _ step => exact keeps.applyClosure step bounded
  | constructor _ allocation =>
      change ConstructorAllocation _ _ _ _ _ at allocation
      unfold ConstructorAllocation at allocation
      split at allocation
      · rw [allocation.1]
        exact same
      · have equal : (State.allocateConstructor state _ _).1 = later :=
          congrArg Prod.fst allocation
        rw [← equal]
        exact .allocate _ _ bounded
  | objectProjection _ projection => rw [ObjectProjection.preservesState projection]; exact same
  | usizeProjection _ projection => rw [USizeProjection.preservesState projection]; exact same
  | scalarProjection _ projection => rw [ScalarProjection.preservesState projection]; exact same
  | fullApply _ step => exact keeps.call step bounded
  | partialApply _ step => exact keeps.partialApply step bounded
  | reset _ step => exact keeps.reset step bounded
  | reuse _ _ step => exact keeps.reuse step bounded
  | box _ step => exact keeps.box step bounded
  | unbox _ step => exact keeps.unbox step bounded
  | isShared _ step => rw [IsShared.preservesState step]; exact same

/-- **A run of checked code keeps every fixed object.** Under the invariant of the checks of
the setters and the deletions (`InPlaceAtWith`) each setter and each deletion acts on a counted
object. So a terminating run of the code over primitives that keep the fixed objects keeps
them, and its last state is below its heap frontier. -/
theorem _root_.CertiLean.Exec.keepsFixed (keeps : primitives.KeepsFixed)
    (inPlace : primitives.KeepsInPlace) {joins : JoinEnv} {state : (model primitives).State}
    {code : Code .impure} {result : ExecResult (model primitives)}
    (execution : Exec (model primitives) joins state code result) :
    InPlaceAtWith fieldReads joins state code →
      State.HeapBelowNext result.state ∧ State.KeepsFixed state result.state := by
  have counted {state : State} {fvarId : FVarId} {value : Value}
      (at_ : state.CountedAt fvarId) (read : state.read fvarId = some value) :
      ∀ address object, value = .heap address → state.heap address = some object →
        object.header.references ≠ .uncounted :=
    fun address object same lookup => at_ address (same ▸ read) object lookup
  induction execution with
  | letStep evaluated _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.letStep inPlace evaluated)
      exact ⟨bounded, (EvalLet.keepsFixed keeps evaluated held.2.1).trans
        (.trans (.of_heap rfl) rest)⟩
  | joinPoint _ next => exact fun held => next held.joinPoint
  | jump join arguments bound _ body =>
      intro held
      have ⟨bounded, rest⟩ := body (held.jump join arguments bound)
      exact ⟨bounded, .trans (.of_heap (State.heap_next_of_bindParams bound).1) rest⟩
  | «cases» discr tag select _ body =>
      exact fun held => body (held.cases discr (Value.caseTag?_of_readTag? tag) select)
  | «return» | unreachable => exact fun held => ⟨held.2.1, .refl _⟩
  | objectSet object value set _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.objectSet set)
      refine ⟨bounded, .trans ?_ rest⟩
      have here := counted (held.1.objectSet set).1 object
      cases set with
      | constructor lookup => exact .replaceObject lookup (here _ _ rfl lookup) _
  | usizeSet object value set _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.usizeSet set)
      refine ⟨bounded, .trans ?_ rest⟩
      have here := counted (held.1.usizeSet set).1 object
      cases set with
      | constructor lookup => exact .replaceObject lookup (here _ _ rfl lookup) _
  | scalarSet object value set _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.scalarSet set)
      refine ⟨bounded, .trans ?_ rest⟩
      have here := counted (held.1.scalarSet set).1 object
      cases set with
      | constructor lookup => exact .replaceObject lookup (here _ _ rfl lookup) _
  | setTag object set _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.setTag set)
      refine ⟨bounded, .trans ?_ rest⟩
      have here := counted (held.1.setTag set).1 object
      cases set with
      | constructor lookup => exact .replaceObject lookup (here _ _ rfl lookup) _
  | increment read step _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.increment step)
      exact ⟨bounded, (Increment.keepsFixed step).trans rest⟩
  | decrement read step _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.decrement inPlace step)
      exact ⟨bounded, (keeps.decrement step held.2.1).trans rest⟩
  | delete read step _ next =>
      intro held
      have ⟨bounded, rest⟩ := next (held.delete inPlace step)
      refine ⟨bounded, (keeps.delete step ?_).trans rest⟩
      intro address object same lookup
      exact (held.live (same ▸ read) lookup).1

/-- **The closed calls of a checked module keep the fixed objects** when the primitives do. -/
theorem Primitives.KeepsFixed.closedCall (keeps : primitives.KeepsFixed)
    (inPlace : primitives.KeepsInPlace) {P : List (Decl .impure)}
    (checked : declsInPlaceWith fieldReads P = true) :
    KeepFixed
      (Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) := by
  intro name arguments state later result called
  refine Source.closedCall_induction (rt := model primitives)
    (T := fun _ _ state later _ => State.HeapBelowNext state → State.KeepsFixed state later)
    (fun _ _ _ _ _ primitive => keeps.call primitive) ?_ called
  intro R closed inner declaration declared body value _ state entryState _ bodyState binding run
    bounded
  have entry := State.heap_next_of_bindParams binding
  have below : State.HeapBelowNext entryState := fun address object lookup => by
    rw [entry.1] at lookup
    rw [entry.2]
    exact bounded address object lookup
  have bodyKeeps : Primitives.KeepsFixed { primitives with call := R } :=
    { keeps with call := fun _ _ _ _ _ call => inner _ _ _ _ _ call }
  exact .trans (.of_heap entry.1)
    (.trans (Exec.keepsFixed bodyKeeps (inPlace.closedCall closed) run
      (InPlaceAtWith.entry checked declared value below)).2 (.of_heap rfl))

/-- The primitives of the closed calls of a checked module keep the fixed objects. -/
theorem Primitives.KeepsFixed.closeCallsAt (keeps : primitives.KeepsFixed)
    (inPlace : primitives.KeepsInPlace) {P : List (Decl .impure)}
    (checked : declsInPlaceWith fieldReads P = true) (globals : GlobalInfo) :
    (primitives.closeCallsAt globals P).KeepsFixed :=
  { keeps.withPartialApply globals with
    call := (keeps.withPartialApply globals).closedCall (inPlace.withPartialApply globals) checked }

/-- The primitives of the closed calls of a module keep the facts of the checks. -/
theorem Primitives.KeepsInPlace.closeCallsAt (keeps : primitives.KeepsInPlace)
    (globals : GlobalInfo) (P : List (Decl .impure)) :
    (primitives.closeCallsAt globals P).KeepsInPlace :=
  (keeps.withPartialApply globals).closedCall fun _ _ _ _ _ called => called

/-- A part of a module that passes the checks of the setters and the deletions passes them. -/
theorem declsInPlaceWith_of_subset {P Q : List (Decl .impure)} (part : P ⊆ Q)
    (checked : declsInPlaceWith fieldReads Q = true) : declsInPlaceWith fieldReads P = true := by
  rw [declsInPlaceWith, declsGuarded, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    at checked ⊢
  exact ⟨fun declaration member => checked.1 declaration (part member),
    fun declaration member => checked.2 declaration (part member)⟩

end Runs

end CertiLean.Runtime

/-! ## Calls at every nesting depth -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean.EmitC
open CertiLean.Runtime
  (KeepFixed KeepObjects Primitives State declsInPlaceWith)

/-- The matched applications of closures keep the fixed objects when the calls of their
functions do: `lean_apply_n` frees only a closure with one reference. -/
theorem _root_.CertiLean.Runtime.Primitives.KeepsFixed.withApplyClosure
    {primitives : Primitives}
    (keeps : primitives.KeepsFixed) {call : SourceCalls} (calls : KeepFixed call) :
    (primitives.withApplyClosure (MatchedApplyClosure call)).KeepsFixed :=
  { keeps with
    applyClosure := fun {_ _ state _ _} applied bounded => by
      rcases applied with
        ⟨address, _, _, _, _, lookup, single, _, _, _, run⟩ |
          ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, incremented, released, run⟩, -⟩
      · exact (State.KeepsFixed.eraseObject lookup (by rw [single]; exact nofun)).trans
          (calls run (state.eraseObject_heapBelowNext address bounded))
      · have law := State.keepsConstructors_law
        have one := (law.increments incremented bounded).1
        exact incremented.keepsFixed.trans
          (released.keepsFixed.trans (calls run (law.release released one).1)) }

section Calls

variable {primitives : Primitives} {globals : GlobalInfo} {P : List (Decl .impure)}
  {built : List Name} {fieldReads : Bool}

/-- **A call that runs the body of a function of a checked module keeps the objects**
(`State.KeepsObjects`) when the primitives and the calls of the applied closures do. -/
theorem BodyCall.keepsObjects (keeps : primitives.KeepsFixed)
    (inPlace : primitives.KeepsInPlace) (checked : declsInPlaceWith fieldReads P = true)
    {applied : SourceCalls} (calls : KeepObjects applied)
    {declaration : Decl .impure} (declared : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {arguments : List SourceValue} {state later : State}
    {result : SourceValue}
    (run : BodyCall primitives globals P declaration code applied arguments state later result) :
    state.KeepsObjects later := by
  refine ⟨fun bounded => ?_, run.keepInPlace inPlace calls.inPlace declared value⟩
  obtain ⟨-, _, _, bound, execution, rfl⟩ := run
  exact ((keeps.withApplyClosure calls.fixed).closeCallsAt (inPlace.withApplyClosure calls.inPlace)
    checked globals).call
    (CertiLean.Runtime.Primitives.closeCallsAt_call declared value bound execution) bounded

/-- **The calls of closures at every nesting depth keep the objects**, for a checked module, when the
primitives and the calls of the other functions up to this depth do. -/
theorem keepObjects_gradedCalls (keeps : primitives.KeepsFixed)
    (inPlace : primitives.KeepsInPlace) (checked : declsInPlaceWith fieldReads P = true)
    {calls : Nat → SourceCalls} {depth : Nat}
    (given : ∀ below ≤ depth, KeepObjects (calls below)) :
    KeepObjects (gradedCalls primitives globals P built calls depth) :=
  gradedCalls_induction (holds := fun _ _ _ state later _ => state.KeepsObjects later)
    (fun below le _ _ _ _ _ _ called => given below le called)
    fun _ _ applied _ declared _ _ value _ _ _ _ _ run =>
      run.keepsObjects keeps inPlace checked applied declared value

end Calls

/-- **The runs of the source function `f` write only to counted objects**: its primitives keep the
fixed objects, it runs the body of a declaration of its module, and the setters and the deletions of
this module act on counted objects (`declsInPlaceWith`). -/
structure SourceFunction.InPlace (f : SourceFunction) : Prop where
  keeps : f.primitives.KeepsFixed
  places : f.primitives.KeepsInPlace
  declared : f.declaration ∈ f.P
  isCode : f.declaration.value = .code f.code
  checked : ∃ fieldReads : Bool, declsInPlaceWith fieldReads f.P = true

/-- **Every call of such a function keeps the objects**, with the closures that it applies at every
nesting depth, when the calls of the other functions up to this depth do. -/
theorem SourceFunction.InPlace.call {f : SourceFunction} (inPlace : f.InPlace)
    {calls : Nat → SourceCalls} {depth : Nat} (given : ∀ below ≤ depth, KeepObjects (calls below))
    {arguments : List SourceValue} {state later : State} {result : SourceValue}
    (called : f.Call calls depth arguments state later result) : state.KeepsObjects later :=
  have ⟨_, checked⟩ := inPlace.checked
  called.2.keepsObjects inPlace.keeps inPlace.places checked
    (keepObjects_gradedCalls inPlace.keeps inPlace.places checked given) inPlace.declared
    inPlace.isCode

/-- **Every call of a set of such functions keeps the objects**, with the closures that it applies at
every nesting depth, when the calls `foreign` of the other functions do. -/
theorem keepObjects_worldCalls {functions : SourceFunction → Prop} {foreign : Nat → SourceCalls}
    (inPlace : ∀ ⦃f⦄, functions f → f.InPlace) (given : ∀ depth, KeepObjects (foreign depth))
    (depth : Nat) : KeepObjects (worldCalls functions foreign depth) :=
  worldCalls_induction (holds := fun _ _ _ state later _ => state.KeepsObjects later)
    (fun depth _ _ _ _ _ called => given depth called)
    (fun _ before _ member _ _ _ _ run => (inPlace member).call before run) depth

end CertiLean.CompCert.V318.Concrete.Runtime
