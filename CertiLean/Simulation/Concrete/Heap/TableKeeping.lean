/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.DeleteGuard
public import CertiLean.Source.Claim.TableHeap

/-!
# The calls of the tables keep counted objects and constructors in place

A write in place, a `del` and a decrement of a counted body rely on facts that hold from the point
where they are read to the point where they are used: an object that is counted stays counted, and a
constructor stays one. The calls between the two points must keep them
(`Primitives.KeepsInPlace`). The calls of the tables of standard externs do:

* `State.TableStep.keepsCounted`, `State.TableStep.keepsConstructors`: the heap changes of a table
  call keep both facts.
* `Primitives.KeepsInPlace.withTables`: primitives that keep the facts keep them with the calls of
  all tables.

The marks of a once cell rely on a third fact: an uncounted object stays uncounted
(`Primitives.KeepsUncounted`). The table calls keep it too (`State.TableStep.keepsBelow`,
`Primitives.KeepsUncounted.withTables`).

The bound on the tags of a `cases` (`Primitives.withSmallTags`) is no step of the primitives, so it
keeps all these facts.

All results hold for all states and primitives.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean CertiLean.Source.Model

/-- The heap changes of a table call keep counted objects counted. -/
theorem State.TableStep.keepsCounted {state later : State} (step : state.TableStep later) :
    state.KeepsCounted later := by
  induction step with
  | refl => exact .refl _
  | trans _ _ one two => exact one.trans two
  | allocate state _ counted => exact .allocate state counted
  | increment step => exact step.keepsCounted
  | decrement step => exact step.keepsCounted
  | erase => exact ⟨rfl, fun _ found lookup uncounted =>
      ⟨found, (State.eraseObject_heap_some lookup).2, uncounted⟩⟩
  | count lookup _ still => exact .replaceObject lookup fun same => (still same).elim
  | payload _ lookup => exact .replaceObject lookup id

/-- The heap changes of a table call keep the constructors below the heap frontier
constructors. -/
theorem State.TableStep.keepsConstructors {state later : State} (step : state.TableStep later) :
    state.KeepsConstructors later := by
  have law := State.keepsConstructors_law
  induction step with
  | refl state => exact law.refl state
  | trans _ _ one two => exact law.trans one two
  | allocate state object => exact law.allocate state object
  | increment step => exact Increment.keeps law.refl law.references step
  | decrement step => exact law.decrement step
  | erase => exact law.erase _ _
  | count lookup => exact .replaceObject lookup fun held => held
  | payload _ lookup _ notConstructor =>
      exact .replaceObject lookup fun ⟨_, _, _, same⟩ => (notConstructor _ _ _ same).elim

/-- **The calls of all tables keep the facts of `InPlaceAt`.** -/
theorem Primitives.KeepsInPlace.withTables {primitives : Primitives}
    (keeps : primitives.KeepsInPlace) (gives : ForeignAnswers) :
    (primitives.withTables gives).KeepsInPlace :=
  ⟨{ keeps.counted with
      call := fun call => (Primitives.withTables_call call).elim keeps.counted.call
        (·.keepsCounted) },
    { keeps.constructors with
      call := fun call => (Primitives.withTables_call call).elim keeps.constructors.call
        (·.keepsConstructors) }⟩

/-- The calls of all tables, when they are there, keep the facts of `InPlaceAt`. -/
theorem Primitives.KeepsInPlace.withTablesIf {primitives : Primitives}
    (keeps : primitives.KeepsInPlace) (externs : Externs) :
    (primitives.withTablesIf externs).KeepsInPlace := by
  cases externs
  · exact keeps
  · exact keeps.withTables _

/-- The bound on the tags of a `cases` changes no step of the primitives, so they keep the facts of
`InPlaceAt` with it. -/
theorem Primitives.KeepsInPlace.withSmallTags {primitives : Primitives}
    (keeps : primitives.KeepsInPlace) (small : Bool) :
    (primitives.withSmallTags small).KeepsInPlace :=
  ⟨{ keeps.counted with }, { keeps.constructors with }⟩

/-- The source primitives of the counted route keep the facts of `InPlaceAt`. -/
theorem _root_.CertiLean.Source.Model.routePrims_keepsInPlace (externs : Externs) (smallTags : Bool) :
    (routePrims externs smallTags).KeepsInPlace :=
  (prims_keepsInPlace.withSmallTags smallTags).withTablesIf externs

/-- The heap changes of a table call keep the heap below its frontier and every uncounted object
uncounted. -/
theorem State.TableStep.keepsBelow {state later : State} (step : state.TableStep later) :
    state.KeepsBelow later := by
  induction step with
  | refl => exact State.keepsBelow_refl _
  | trans _ _ one two =>
      intro bounded
      have ⟨middle, first⟩ := one bounded
      have ⟨last, second⟩ := two middle
      refine ⟨last, fun address object lookup uncounted => ?_⟩
      have ⟨_, found, still⟩ := first address object lookup uncounted
      exact second address _ found still
  | allocate state object _ => exact state.allocate_keepsBelow object
  | increment step =>
      exact fun bounded => ⟨by
        cases step with
        | persistent | taggedChecked => exact bounded
        | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ bounded lookup,
        step.keepsUncounted⟩
  | decrement step =>
      exact fun bounded => ⟨step.preserves_heapBelowNext bounded, step.keepsUncounted⟩
  | @erase state address _ lookup counted =>
      exact fun bounded => ⟨state.eraseObject_heapBelowNext address bounded,
        fun other object found uncounted => by
          have different : other ≠ address := by
            rintro rfl
            cases lookup.symm.trans found
            exact counted uncounted
          exact ⟨object, by simpa [State.eraseObject, Heap.erase, different] using found,
            uncounted⟩⟩
  | @count state address object _ lookup counted =>
      exact fun bounded => ⟨state.replaceObject_heapBelowNext address object _ bounded lookup,
        fun other before found uncounted => by
          have different : other ≠ address := by
            rintro rfl
            cases lookup.symm.trans found
            exact counted uncounted
          exact ⟨before, by simpa [State.replaceObject, Heap.insert, different] using found,
            uncounted⟩⟩
  | payload _ lookup => exact State.replaceObject_keepsBelow lookup rfl

/-- **The calls of all tables keep uncounted objects.** -/
theorem Primitives.KeepsUncounted.withTables {primitives : Primitives}
    (keeps : primitives.KeepsUncounted) (gives : ForeignAnswers) :
    (primitives.withTables gives).KeepsUncounted :=
  { keeps with
    call := fun call => (Primitives.withTables_call call).elim keeps.call (·.keepsBelow) }

/-- The calls of all tables, when they are there, keep uncounted objects. -/
theorem Primitives.KeepsUncounted.withTablesIf {primitives : Primitives}
    (keeps : primitives.KeepsUncounted) (externs : Externs) :
    (primitives.withTablesIf externs).KeepsUncounted := by
  cases externs
  · exact keeps
  · exact keeps.withTables _

/-- The bound on the tags of a `cases` changes no step of the primitives, so they keep uncounted
objects with it. -/
theorem Primitives.KeepsUncounted.withSmallTags {primitives : Primitives}
    (keeps : primitives.KeepsUncounted) (small : Bool) :
    (primitives.withSmallTags small).KeepsUncounted :=
  { keeps with }

end CertiLean.Runtime
