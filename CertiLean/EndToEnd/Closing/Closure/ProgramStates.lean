/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ClosedTerms
public import CertiLean.EndToEnd.Closing.Route.RunStatic
public import CertiLean.Simulation.Concrete.Closure.FixedCalls

/-!
# The claims in the states of a program

The claim of a function over every closed world with its closed terms as the program computes them
(`RouteFunction.RefinesOverEveryCaller`) has the premise that these terms have their contents in the
heap of the caller (`ClosedTerms.Computed`). This module proves the premise for the states that a
program reaches:

* `State.AllFixed`: all that some values reach is fixed, so no step of Lean's runtime or of its
  compiled code changes it (`HeapObject.Fixed`). The static objects of a C file are so in the initial
  heap (`StaticPlan.allFixed`), and the value of a once cell is so after `lean_mark_persistent`
  (`MarkCell.allFixed`);
* `World.keepObjects`, `World.keepObjects_beside`: **every call of a certified function keeps the fixed
  objects**, with the closures that it applies at every nesting depth, when the calls of the functions
  without a certificate do (`State.KeepsObjects`);
* `ClosedTerms.ReachedBy`: the states of a program. It starts with the static objects of the C file,
  and the initializers run at the cold reads of their cells, with the mark. After anything else that
  happens the objects that the closed terms reach are the same as before. After the calls above they
  are (`ReachedBy.keeps`), and after the marks of other cells too (`ReachedBy.mark`);
* `ClosedTerms.Reached`: the states of a program after all initializers. **In each of them the closed
  terms hold what the program computes** (`Reached.computed`), and every call of a certified function
  leads from one of them to another one (`Reached.call`). The program is in one after it ran the
  initializers one after another from the initial heap (`Reached.initialized`), and there is one when
  the initializers terminate, which the kernel can evaluate (`Reached.of_replay`);
* `RouteFunction.RefinesOverEveryState`: **the claim of a function over every closed world in every
  state that the program reaches**. It follows from the claim with the premise
  (`RefinesOverEveryCaller.everyState`), and after the call the program is in such a state again
  (`RefinesOverEveryState.next`);
* `World.Reached`: the same states for all functions of a world at once. A function of a closed world
  refines in them from all arguments that reach only closures of functions of the world
  (`World.refines_program`), and after the call the program is in such a state again, with a result
  that reaches only such closures (`World.Reached.call`). So a program that calls only certified
  functions, on values that it has from such calls, assumes nothing about closures and closed terms
  after its start.

What the definition of the states asks of the other code of the program is that after it the objects
that these closed terms reach are the same as before. All of them are constructor objects, closures,
arrays, strings, big numbers and finished tasks without a count. Code that Lean compiles writes to an
object of the first five kinds only when its count is one, and nothing changes the value of a
finished task. A program may change its persistent references, as `ST.Ref.set` does with one from an
`initialize`: no closed term here reaches a reference, a thunk, a task without a value, a promise or
an external object, for the model of `lean_mark_persistent` has no run on a value that does.

All results are for every program and every closed world.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

variable {state later : State} {roots : Value → Prop}

/-! ## Values that reach only fixed objects -/

/-- **Two states with the same objects for the values `roots`**: at every address that they reach in
`state` the heap of `later` is the same, with its counts. -/
def State.SameObjects (state later : State) (roots : Value → Prop) : Prop :=
  ∀ ⦃address⦄, state.Reaches roots address → later.heap address = state.heap address

/-- Values with the same objects have the same contents. -/
theorem State.SameObjects.sameContents (same : state.SameObjects later roots) :
    state.SameContents later roots :=
  fun _ reached => congrArg (Option.map (·.payload)) (same reached).symm

/-- **All that the values `roots` reach in `state` is fixed** (`HeapObject.Fixed`). -/
def State.AllFixed (state : State) (roots : Value → Prop) : Prop :=
  ∀ ⦃address⦄, state.Reaches roots address →
    ∃ object, state.heap address = some object ∧ object.Fixed

/-- A step that keeps the fixed objects keeps all that such values reach. -/
theorem State.AllFixed.sameObjects (fixed : state.AllFixed roots)
    (keeps : state.KeepsFixed later) : state.SameObjects later roots := fun _ reached =>
  have ⟨_, lookup, fixed⟩ := fixed reached
  (keeps lookup fixed).trans lookup.symm

/-- While their objects are the same, all that such values reach stays fixed. -/
theorem State.AllFixed.stays (fixed : state.AllFixed roots)
    (same : state.SameObjects later roots) : later.AllFixed roots := fun _ reached =>
  have before := same.sameContents.reaches reached
  have ⟨object, lookup, fixed⟩ := fixed before
  ⟨object, (same before).trans lookup, fixed⟩

/-- What the values of a family reach, those of one member reach. -/
theorem State.Reaches.of_exists {ι : Sort _} {holds : ι → Prop} {family : ι → Value → Prop}
    {address : Address}
    (reached : state.Reaches (fun value => ∃ i, holds i ∧ family i value) address) :
    ∃ i, holds i ∧ state.Reaches (family i) address := by
  induction reached with
  | root root =>
      obtain ⟨i, here, root⟩ := root
      exact ⟨i, here, .root root⟩
  | value _ lookup held ih =>
      obtain ⟨i, here, reached⟩ := ih
      exact ⟨i, here, .value reached lookup held⟩

/-! ## The mark of the value of a once cell -/

/-- `value` is no address, or the address of a fixed object. -/
def State.FixedAt (state : State) (value : Value) : Prop :=
  ∀ address, value = .heap address → ∃ object, state.heap address = some object ∧ object.Fixed

/-- The walk of `lean_mark_persistent` changes no fixed object. -/
theorem MarkPersistentRun.keepsFixed {worklist worklist' : List Value}
    (run : MarkPersistentRun worklist state worklist' later) : state.KeepsFixed later := by
  induction run with
  | refl => exact .refl _
  | tail step _ ih =>
      refine .trans ?_ ih
      cases step with
      | tagged | persistent => exact .refl _
      | mark lookup counted _ => exact .replaceObject lookup counted _

/-- The values of an object that the walk marks are those that it puts on its list. -/
theorem Payload.values_of_persistentChildren? {payload : Payload} {children : List Value}
    (pushed : payload.persistentChildren? = some children) : payload.values = children := by
  cases payload with
  | task state => cases state <;> cases pushed <;> rfl
  | _ => cases pushed <;> rfl

/-- **The walk of `lean_mark_persistent` in a part `S` of the heap**, with a list of values of `S`,
where the objects of `S` hold only values of `S`. When before it every persistent object of `S` is
fixed and refers only to fixed objects and to values on the list, then so after it, with the list
that is left. -/
theorem MarkPersistentRun.fixed {S : Address → Prop} {worklist worklist' : List Value}
    (run : MarkPersistentRun worklist state worklist' later)
    (inside : ∀ value ∈ worklist, value.In S)
    (closed : ∀ ⦃address object⦄, S address → state.heap address = some object →
      ∀ value ∈ object.payload.values, value.In S)
    (fixed : ∀ ⦃address object⦄, S address → state.heap address = some object →
      object.header.references = .uncounted →
        object.Fixed ∧ ∀ value ∈ object.payload.values, state.FixedAt value ∨ value ∈ worklist) :
    ∀ ⦃address object⦄, S address → later.heap address = some object →
      object.header.references = .uncounted →
        object.Fixed ∧ ∀ value ∈ object.payload.values, later.FixedAt value ∨ value ∈ worklist' := by
  induction run with
  | refl => exact fixed
  | @tail _ _ _ first _ _ step _ ih =>
      cases step with
      | tagged =>
          refine ih (fun value member => inside value (List.mem_cons_of_mem _ member)) closed
            fun address object member lookup uncounted => ?_
          obtain ⟨here, values⟩ := fixed member lookup uncounted
          refine ⟨here, fun value held => (values value held).elim .inl fun listed => ?_⟩
          rcases List.mem_cons.mp listed with rfl | listed
          · exact .inl nofun
          · exact .inr listed
      | persistent there persistent =>
          refine ih (fun value member => inside value (List.mem_cons_of_mem _ member)) closed
            fun address object member lookup uncounted => ?_
          obtain ⟨here, values⟩ := fixed member lookup uncounted
          refine ⟨here, fun value held => (values value held).elim .inl fun listed => ?_⟩
          rcases List.mem_cons.mp listed with rfl | listed
          · refine .inl fun _ same => ?_
            cases same
            exact ⟨_, there, (fixed (inside _ List.mem_cons_self) there persistent).1⟩
          · exact .inr listed
      | @mark marked _ _ _ found there counted pushed =>
          have own := Payload.values_of_persistentChildren? pushed
          have stays {value : Value} (held : first.FixedAt value) :
              (first.replaceObject marked (found.withReferences .uncounted)).FixedAt value :=
            fun other same => by
            obtain ⟨object, lookup, fixed⟩ := held other same
            have different : other ≠ marked := by
              rintro rfl
              cases lookup.symm.trans there
              exact counted fixed.uncounted
            exact ⟨object, (Heap.insert_other _ _ _ _ different).trans lookup, fixed⟩
          have new : (found.withReferences .uncounted).Fixed := ⟨rfl, by
            show found.payload.persistentChildren?.isSome = true
            rw [pushed]
            rfl⟩
          refine ih (fun value member => ?_) (fun address object member lookup value held => ?_)
            fun address object member lookup uncounted => ?_
          · rcases List.mem_append.mp member with child | listed
            · exact closed (inside _ List.mem_cons_self) there value
                (own ▸ List.mem_reverse.mp child)
            · exact inside value (List.mem_cons_of_mem _ listed)
          · by_cases same : address = marked
            · subst same
              cases (Heap.insert_self _ _ _).symm.trans lookup
              exact closed member there value held
            · exact closed member ((Heap.insert_other _ _ _ _ same).symm.trans lookup) value held
          · by_cases same : address = marked
            · subst same
              cases (Heap.insert_self _ _ _).symm.trans lookup
              exact ⟨new, fun value held =>
                .inr (List.mem_append_left _ (List.mem_reverse.mpr (own ▸ held)))⟩
            · obtain ⟨here, values⟩ :=
                fixed member ((Heap.insert_other _ _ _ _ same).symm.trans lookup) uncounted
              refine ⟨here, fun value held => (values value held).elim (.inl <| stays ·)
                fun listed => ?_⟩
              rcases List.mem_cons.mp listed with rfl | listed
              · refine .inl fun _ equal => ?_
                cases equal
                exact ⟨_, Heap.insert_self _ _ _, new⟩
              · exact .inr (List.mem_append_right _ listed)

/-- The step of the cold read of a cell changes no fixed object. -/
theorem MarkCell.keepsFixed {value : Value} (mark : MarkCell value state later) :
    state.KeepsFixed later := by
  cases value with
  | scalar =>
      obtain rfl : later = state := mark
      exact .refl _
  | tagged | heap => exact MarkPersistentRun.keepsFixed mark

/-- **After the step of the cold read of a cell all that its value reaches is fixed.** The value is
in a part `S` of the heap whose objects hold only values of `S`, and before the step every
persistent object of `S` is fixed and refers only to fixed objects. -/
theorem MarkCell.allFixed {value : Value} (mark : MarkCell value state later)
    {S : Address → Prop} (inside : value.In S)
    (closed : ∀ ⦃address object⦄, S address → state.heap address = some object →
      ∀ value ∈ object.payload.values, value.In S)
    (fixed : ∀ ⦃address object⦄, S address → state.heap address = some object →
      object.header.references = .uncounted →
        object.Fixed ∧ ∀ value ∈ object.payload.values, state.FixedAt value) :
    later.AllFixed (· = value) := by
  have after : ∀ ⦃address object⦄, S address → later.heap address = some object →
      object.header.references = .uncounted →
        object.Fixed ∧ ∀ value ∈ object.payload.values, later.FixedAt value := by
    cases value with
    | scalar =>
        obtain rfl : later = state := mark
        exact fixed
    | tagged | heap =>
        intro address object member lookup uncounted
        have walked := MarkPersistentRun.fixed mark
          (fun value listed => List.mem_singleton.mp listed ▸ inside) closed
          (fun _ _ member lookup uncounted => (fixed member lookup uncounted).imp_right
            fun values value held => .inl (values value held)) member lookup uncounted
        exact ⟨walked.1, fun value held => (walked.2 value held).resolve_right List.not_mem_nil⟩
  have all {address : Address} (reached : later.Reaches (· = value) address) :
      S address ∧ ∃ object, later.heap address = some object ∧ object.Fixed := by
    induction reached with
    | root root =>
        subst root
        obtain ⟨object, lookup, uncounted⟩ := mark.persistent _ rfl
        exact ⟨inside, object, lookup, (after inside lookup uncounted).1⟩
    | @value address _ _ _ lookup held ih =>
        obtain ⟨member, _, there, fixed⟩ := ih
        cases there.symm.trans lookup
        have contents := mark.sameContents (fun _ => True) (.root (address := address) trivial)
        rw [lookup] at contents
        obtain ⟨first, before, payload⟩ := Option.map_eq_some_iff.mp contents
        have payload : first.payload = _ := payload
        exact ⟨closed member before (.heap _) (payload.symm ▸ held),
          (after member lookup fixed.uncounted).2 _ held _ rfl⟩
  exact fun _ reached => (all reached).2

end CertiLean.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.ToClight
open CertiLean.Tactic.Header
open CertiLean.Runtime (KeepObjects MarkCell declsInPlaceWith)

/-! ## Calls of certified functions -/

/-- **The runs of a function of the counted route write only to counted objects**
(`SourceFunction.InPlace`) when its body is that of a declaration of its module and this module passes
the check of its setters and deletions: the primitives of the route keep the fixed objects. -/
theorem RouteFunction.source_inPlace (f : RouteFunction) (declared : f.declaration ∈ f.P)
    (isCode : f.declaration.value = .code f.code)
    (checked : CertiLean.Runtime.declsInPlace f.P = true) : f.source.InPlace where
  keeps := (Source.Model.routePrims_keepsFixed f.externs f.smallTags).withWarmCells _
  places := (Source.Model.routePrims_keepsInPlace f.externs f.smallTags).withWarmCells _
  declared := declared
  isCode := isCode
  checked := ⟨false, checked⟩

section World

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers} {f : RouteFunction}

/-- The runs of a certified function write only to counted objects. -/
theorem RouteFunction.Certified.source_inPlace
    (certified : f.Certified need base program projectionIds) : f.source.InPlace :=
  f.source_inPlace certified.declared certified.isCode certified.inPlace

/-- **Every call of a function of a world keeps the objects** (`State.KeepsObjects`), with the closures
that it applies at every nesting depth, when the calls `foreign` of the other functions do. So it
changes no fixed object. -/
theorem World.keepObjects (w : World need base program projectionIds) {foreign : Nat → SourceCalls}
    (others : ∀ depth, KeepObjects (foreign depth)) (depth : Nat) :
    KeepObjects (w.callsWith foreign depth) :=
  keepObjects_worldCalls
    (fun _ ⟨_, member, same⟩ => same ▸ (w.certified member).source_inPlace) others depth

/-- **So does every call of a function of a world and of the functions `names` of the module of `f`
beside it** (`World.callsBeside`), which the claims over every closed world have. -/
theorem World.keepObjects_beside (w : World need base program projectionIds)
    (inPlace : f.source.InPlace) (names : List Name) {foreign : Nat → SourceCalls}
    (others : ∀ depth, KeepObjects (foreign depth)) (depth : Nat) :
    KeepObjects (w.callsBeside f foreign names depth) := by
  refine keepObjects_worldCalls ?_ others depth
  rintro _ (⟨_, member, rfl⟩ | ⟨_, declared, -, _, isCode, rfl⟩)
  · exact (w.certified member).source_inPlace
  · exact ⟨inPlace.keeps, inPlace.places, declared, isCode, inPlace.checked⟩

end World

/-- **The setters and the deletions of an initializer and of the functions of its module act on
counted objects** (`declsInPlaceWith`). -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.CellUnit.InPlace (unit : CellUnit) : Prop :=
  ∃ fieldReads : Bool, ∃ declaration : Decl .impure, declaration.value = .code unit.code ∧
    declsInPlaceWith fieldReads (declaration :: unit.calls) = true

/-- The run of an initializer keeps the fixed objects, and every object that is persistent after it
was so before. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CellUnit.InPlace.keepsFixed
    {unit : CellUnit} (inPlace : unit.InPlace) {externs : Source.Model.Externs} {smallTags : Bool}
    {globals : GlobalInfo} {cells : Name → Option SourceValue}
    {state last : CertiLean.Runtime.State} {result : SourceValue}
    (execution : Exec (CertiLean.Runtime.model
        (((Source.Model.routePrims externs smallTags).withWarmCells cells).closeCallsAt globals
          unit.calls))
      .empty (Source.Model.enter state) unit.code (.returned result last))
    (bounded : state.HeapBelowNext) :
    state.KeepsFixed (Source.Model.leave state last) ∧
      (∀ ⦃address object⦄, last.heap address = some object →
        object.header.references = .uncounted →
          ∃ before, state.heap address = some before ∧ before.header.references = .uncounted) ∧
        (Source.Model.leave state last).HeapBelowNext := by
  obtain ⟨_, _, value, checked⟩ := inPlace
  have places := (Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells cells
  have fixed := ((Source.Model.routePrims_keepsFixed externs smallTags).withWarmCells
    cells).closeCallsAt places
      (CertiLean.Runtime.declsInPlaceWith_of_subset (List.subset_cons_self _ _) checked) globals
  have run := Exec.keepsFixed fixed (places.closeCallsAt globals unit.calls) execution
    (CertiLean.Runtime.InPlaceAtWith.entry checked List.mem_cons_self value bounded)
  exact ⟨run.2, (Exec.keepsCounted (places.closeCallsAt globals unit.calls).counted execution).2,
    run.1⟩

namespace ClosedTerms

/-- Whether the declarations at `positions` pass the check of the setters and the deletions, and those of
the initializers and of the functions of their modules are among them. So the check of a declaration
is evaluated once, also when many initializers call it. -/
def placesCheck (fieldReads : Bool) (declarations : List (Decl .impure)) (positions : List Nat)
    (initializers : List Initializer) : Bool :=
  (initializers.all fun initializer =>
    (initializer.own :: initializer.calls).all positions.contains) &&
    declsInPlaceWith fieldReads (positions.filterMap (declarations[·]?))

/-- **The setters and the deletions of the initializers of `ofTables` act on counted objects**, by one
check of the declarations at the positions `places` of the program (`placesCheck`). -/
theorem inPlace_ofTables {input : Closing.Input} {positions : List Nat}
    {splits : List (Nat × Nat × Nat)} {functions : List (String × Name)}
    {statics : List (Name × String)} {initializers : List Initializer} {held : List Name}
    {terms : ClosedTerms}
    (tables : terms = ofTables input positions splits functions statics initializers held)
    (fieldReads : Bool) (places : List Nat)
    (checked :
      placesCheck fieldReads input.resolved.internalized.declarations.toList places initializers =
        true) :
    ∀ unit ∈ terms.units, unit.InPlace := by
  subst tables
  intro unit member
  obtain ⟨initializer, listed, found⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨declaration, here, -, value⟩, calls⟩ := Initializer.of_unit? found
  obtain ⟨inside, passes⟩ := Bool.and_eq_true_iff.mp checked
  have place {position : Nat} (at_ : position ∈ initializer.own :: initializer.calls) :
      position ∈ places :=
    List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp inside initializer listed) position at_)
  refine ⟨fieldReads, declaration, value, CertiLean.Runtime.declsInPlaceWith_of_subset
    (List.cons_subset.mpr ⟨?_, fun other called => ?_⟩) passes⟩
  · exact List.mem_filterMap.mpr ⟨_, place List.mem_cons_self, here⟩
  · rw [calls] at called
    obtain ⟨position, at_, there⟩ := List.mem_filterMap.mp called
    exact List.mem_filterMap.mpr ⟨position, place (List.mem_cons_of_mem _ at_), there⟩

end ClosedTerms

/-! ## The initial heap -/

/-- The initial heap of the static objects is below its frontier. -/
theorem StaticPlan.heapBelowNext (plan : StaticPlan) : plan.state.HeapBelowNext := by
  intro address object found
  by_cases below : address < plan.positions.length
  · exact below
  · simp only [StaticPlan.state, GroundStatics.initialSourceOf, below, ↓reduceIte,
      reduceCtorEq] at found

/-- **In the initial heap of the program all that its static objects reach is fixed.** -/
theorem StaticPlan.allFixed {plan : StaticPlan} {items : List Surface.ExternalItem}
    (sound : plan.Sound items) :
    plan.state.AllFixed fun value =>
      ∃ position ∈ plan.positions, .heap (plan.address position) = value := by
  have inside {address : SourceAddress}
      (reached : plan.state.Reaches (fun value =>
        ∃ position ∈ plan.positions, .heap (plan.address position) = value) address) :
      ∃ position ∈ plan.positions, plan.address position = address := by
    induction reached with
    | root root =>
        obtain ⟨position, member, same⟩ := root
        exact ⟨position, member, CertiLean.Runtime.Value.heap.inj same⟩
    | value _ lookup held ih =>
        obtain ⟨position, member, rfl⟩ := ih
        obtain ⟨_, shape, static⟩ := sound.statics position member
        cases (StaticPlan.heap_address member static.shape_eq).symm.trans lookup
        exact (static.sound.payload_in (function := plan.function) (N := fun _ => True)
          (S := fun address => ∃ position ∈ plan.positions, plan.address position = address)
          (fun other member => ⟨other, member, rfl⟩) fun _ _ _ _ => trivial).1 _ held
  intro address reached
  obtain ⟨position, member, rfl⟩ := inside reached
  obtain ⟨_, shape, static⟩ := sound.statics position member
  exact ⟨_, StaticPlan.heap_address member static.shape_eq, by cases shape <;> exact ⟨rfl, rfl⟩⟩

/-! ## The states of a program -/

namespace ClosedTerms

/-- **The source states of a program with the closed terms `terms`**, where the initializers `done`
ran:

* `start`: the static objects are as the C file lays them out (`StaticPlan.LaidOut`), and all that
  they reach is fixed, as in the initial heap of the program (`ReachedBy.initial`);
* `run`: the cold read of the cell of `unit`. Its initializer runs, reads static objects and results
  of `done`, and returns the value of the cell, and `lean_mark_persistent` marks this value. Other
  threads may run beside it. A value that they store is new, or the closed terms before it reach it
  (`others`);
* `step`: anything else that happens, when after it the objects that these closed terms reach are the
  same as before (`State.SameObjects`). Every call of a certified function is such a step
  (`ReachedBy.keeps`, `World.keepObjects`), and so is the mark of any other value (`ReachedBy.mark`).

The initializers run one after another here. In C the cold read of a cell can be inside the run of
another initializer. -/
inductive ReachedBy (terms : ClosedTerms) (items : List Surface.ExternalItem)
    (value : Name → SourceValue) : List CellUnit → CertiLean.Runtime.State → Prop
  | start {state : CertiLean.Runtime.State}
      (laidOut : terms.plan.LaidOut items terms.statics value state)
      (fixed : state.AllFixed fun found => ∃ entry ∈ terms.statics, value entry.1 = found)
      (bounded : state.HeapBelowNext) :
      ReachedBy terms items value [] state
  | run {done : List CellUnit} {unit : CellUnit} {state last later : CertiLean.Runtime.State}
      {externs : Source.Model.Externs} {smallTags : Bool} {globals : GlobalInfo}
      (before : ReachedBy terms items value done state) (listed : unit ∈ terms.units)
      (reads : ∀ name ∈ unit.reads, (∃ entry ∈ terms.statics, entry.1 = name) ∨
        ∃ earlier ∈ done, earlier.cell.1 = name)
      (others : ∀ found, externs.gives.Stores found → found.In fun address =>
        state.Reaches (terms.Values value done) address ∨ state.next ≤ address)
      (execution : Exec (CertiLean.Runtime.model
          (((Source.Model.routePrims externs smallTags).withWarmCells
            (Closing.tablesStored unit.pointers unit.cells value)).closeCallsAt globals unit.calls))
          .empty (Source.Model.enter state) unit.code (.returned (value unit.cell.1) last))
      (mark : MarkCell (value unit.cell.1) (Source.Model.leave state last) later) :
      ReachedBy terms items value (unit :: done) later
  | step {done : List CellUnit} {state later : CertiLean.Runtime.State}
      (before : ReachedBy terms items value done state)
      (same : state.SameObjects later (terms.Values value done)) (bounded : later.HeapBelowNext) :
      ReachedBy terms items value done later

variable {terms : ClosedTerms} {items : List Surface.ExternalItem} {value : Name → SourceValue}
  {done : List CellUnit} {state later : CertiLean.Runtime.State}

/-- **The program starts in such a state**: in its initial heap with the static objects, for all
values of the once cells. -/
theorem ReachedBy.initial (sound : terms.plan.Sound items)
    (reads : terms.plan.readsCheck items terms.statics = true)
    (statics : ∀ entry ∈ terms.statics,
      value entry.1 = terms.plan.value items terms.statics entry.1) :
    terms.ReachedBy items value [] terms.plan.state := by
  obtain ⟨place, contents, places⟩ := StaticPlan.laidOut_state reads
  refine .start ⟨place, contents, fun entry member position found =>
    (statics entry member).trans (places entry member position found)⟩
    (fun _ reached => StaticPlan.allFixed sound (reached.mono ?_)) terms.plan.heapBelowNext
  rintro _ ⟨entry, member, rfl⟩
  obtain ⟨position, listed, _, same⟩ := StaticPlan.of_readsCheck reads member
  exact ⟨position, listed,
    ((statics entry member).trans (congrArg CertiLean.Runtime.Value.heap same)).symm⟩

/-- **In every state of the program the closed terms have the contents that it computes, and all
that they reach is fixed**, by induction on how it gets there. The run of an initializer keeps the
fixed objects and makes no other object persistent. Its value reaches only what the closed terms
reach that it reads and what it allocated (`within_run`), so after the mark all of that is fixed. -/
theorem ReachedBy.computedBy (inPlace : ∀ unit ∈ terms.units, unit.InPlace)
    (reached : terms.ReachedBy items value done state) :
    terms.ComputedBy items value done state ∧ state.HeapBelowNext ∧
      state.AllFixed (terms.Values value done) := by
  induction reached with
  | start laidOut fixed bounded =>
      exact ⟨.start laidOut, bounded, fun _ reached => fixed (reached.mono fun _ found =>
        found.resolve_right fun ⟨_, member, _⟩ => List.not_mem_nil member)⟩
  | step _ same bounded ih =>
      exact ⟨ih.1.keep same.sameContents, bounded, ih.2.2.stays same⟩
  | @run done unit state last later _ _ _ _ listed reads others execution mark ih =>
      obtain ⟨computed, bounded, fixed⟩ := ih
      obtain ⟨keeps, old, after⟩ := (inPlace _ listed).keepsFixed execution bounded
      have within := within_run (N := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
        (fun _ _ => trivial) (fun _ _ => trivial) reads bounded others execution
      have marked : later.AllFixed (· = value unit.cell.1) := mark.allFixed within.2
        (fun _ _ member lookup => (within.1.objects member lookup).values)
        fun address object member lookup uncounted => by
          obtain ⟨_, found, _⟩ := old lookup uncounted
          have reached := member.resolve_right (Nat.not_le_of_lt (bounded _ _ found))
          obtain ⟨_, there, here⟩ := fixed reached
          cases (keeps there here).symm.trans lookup
          refine ⟨here, fun child held other same => ?_⟩
          subst same
          obtain ⟨object, lookup, here⟩ := fixed (.value reached there held)
          exact ⟨object, keeps lookup here, here⟩
      have same := fixed.sameObjects (keeps.trans mark.keepsFixed)
      refine ⟨(computed.run listed reads bounded others execution).keep (mark.sameContents _),
        mark.heapBelowNext after, fun address reached => ?_⟩
      refine (reached.mono (roots := fun found =>
        terms.Values value done found ∨ found = value unit.cell.1) ?_).or.elim
          (fixed.stays same ·) (marked ·)
      rintro found (member | ⟨other, member, rfl⟩)
      · exact .inl (.inl member)
      · rcases List.mem_cons.mp member with rfl | member
        · exact .inr rfl
        · exact .inl (.inr ⟨other, member, rfl⟩)

/-- **A step that keeps the fixed objects leads to a state of the program**, as every call of a
certified function (`World.keepObjects`). -/
theorem ReachedBy.keeps (reached : terms.ReachedBy items value done state)
    (inPlace : ∀ unit ∈ terms.units, unit.InPlace) (keeps : state.KeepsFixed later)
    (bounded : later.HeapBelowNext) : terms.ReachedBy items value done later :=
  reached.step ((reached.computedBy inPlace).2.2.sameObjects keeps) bounded

/-- **The mark of any value**, as in the cold read of a cell of another module, leads to a state of
the program. -/
theorem ReachedBy.mark (reached : terms.ReachedBy items value done state)
    (inPlace : ∀ unit ∈ terms.units, unit.InPlace) {other : SourceValue}
    (mark : MarkCell other state later) : terms.ReachedBy items value done later :=
  reached.keeps inPlace mark.keepsFixed (mark.heapBelowNext (reached.computedBy inPlace).2.1)

/-- Every initializer that ran is one of these closed terms. -/
theorem ReachedBy.subset (reached : terms.ReachedBy items value done state) :
    done ⊆ terms.units := by
  induction reached with
  | start => exact List.nil_subset _
  | run _ listed _ _ _ _ ih => exact List.cons_subset.mpr ⟨listed, ih⟩
  | step _ _ _ ih => exact ih

/-- The initializer with the switches `switches` for the primitives of its module: its calls of the
tables of standard externs with their answers, and the bound on the tags that it reads. The states of
a program have the runs at all switches (`ReachedBy.run`). -/
abbrev _root_.CertiLean.CompCert.V318.Concrete.Runtime.CellUnit.switched
    (switches : CellUnit → Source.Model.Externs × Bool) (unit : CellUnit) : CellUnit :=
  { unit with externs := (switches unit).1, smallTags := (switches unit).2 }

/-- **The runs of the initializers one after another lead to a state of the program**, from one where
those of `done` ran. The runs are those of the claims after the initializers (`InitializersRun`), and
no other thread stores a value while they run (`alone`). -/
theorem ReachedBy.of_initializersRun (switches : CellUnit → Source.Model.Externs × Bool)
    {units : List CellUnit} {start final : CertiLean.Runtime.State}
    (alone : ∀ unit ∈ units, ∀ found, ¬ (switches unit).1.gives.Stores found)
    (run : InitializersRun value (units.map (CellUnit.switched switches)) start final) :
    ∀ {done : List CellUnit}, terms.ReachedBy items value done start →
      (∀ unit ∈ units, unit ∈ terms.units) →
        ∀ {ready : List Name}, orderedCheck ready units = true →
          (∀ name ∈ ready, (∃ entry ∈ terms.statics, entry.1 = name) ∨
            ∃ earlier ∈ done, earlier.cell.1 = name) →
            terms.ReachedBy items value (units.reverse ++ done) final := by
  induction units generalizing start with
  | nil =>
      rw [List.map_nil] at run
      cases run
      exact fun before _ _ _ _ => before
  | cons unit units ih =>
      rw [List.map_cons] at run
      cases run with
      | cons source mark rest =>
          intro done before listed ready ordered ran
          obtain ⟨reads, ordered⟩ := Bool.and_eq_true_iff.mp ordered
          have earlier (name : Name) (member : name ∈ unit.reads) :=
            ran name (List.contains_iff_mem.mp (List.all_eq_true.mp reads name member))
          rw [List.reverse_cons, List.append_assoc]
          refine ih (fun other member => alone other (List.mem_cons_of_mem _ member)) rest
            (before.run (listed unit List.mem_cons_self) earlier
              (fun found stores => absurd stores (alone unit List.mem_cons_self found)) source mark)
            (fun other member => listed other (List.mem_cons_of_mem _ member)) ordered
            fun name member => ?_
          rcases List.mem_cons.mp member with rfl | member
          · exact .inr ⟨unit, List.mem_cons_self, rfl⟩
          · exact (ran name member).imp_right fun ⟨earlier, inside, same⟩ =>
              ⟨earlier, List.mem_cons_of_mem _ inside, same⟩

/-! ### After all initializers -/

/-- **The program reaches `state` after all initializers of these closed terms** (`ReachedBy`). -/
def Reached (terms : ClosedTerms) (items : List Surface.ExternalItem) (value : Name → SourceValue)
    (state : CertiLean.Runtime.State) : Prop :=
  ∃ done, (∀ unit ∈ terms.units, unit ∈ done) ∧ terms.ReachedBy items value done state

/-- The heap of such a state is below its frontier. -/
theorem Reached.heapBelowNext (inPlace : ∀ unit ∈ terms.units, unit.InPlace)
    (reached : terms.Reached items value state) : state.HeapBelowNext :=
  have ⟨_, _, reached⟩ := reached
  (reached.computedBy inPlace).2.1

/-- **In every state that the program reaches after all initializers the closed terms hold what it
computes**: the premise of `RouteFunction.RefinesOverEveryCaller`. -/
theorem Reached.computed (inPlace : ∀ unit ∈ terms.units, unit.InPlace)
    (reached : terms.Reached items value state) : terms.Computed items value state :=
  have ⟨done, all, reached⟩ := reached
  ⟨done, all, (reached.computedBy inPlace).1⟩

/-- **The program is in such a state again when the objects that the closed terms reach are the same as
before**, whatever happened. This is all that the states ask of code without a certificate. -/
theorem Reached.step (reached : terms.Reached items value state)
    (same : state.SameObjects later (terms.Values value terms.units))
    (bounded : later.HeapBelowNext) : terms.Reached items value later := by
  obtain ⟨done, all, reached⟩ := reached
  refine ⟨done, all, reached.step (fun _ found => same (found.mono ?_)) bounded⟩
  rintro _ (static | ⟨unit, member, equal⟩)
  · exact .inl static
  · exact .inr ⟨unit, reached.subset member, equal⟩

/-- A step that keeps the fixed objects leads to such a state again. -/
theorem Reached.keeps (inPlace : ∀ unit ∈ terms.units, unit.InPlace)
    (reached : terms.Reached items value state) (keeps : state.KeepsFixed later)
    (bounded : later.HeapBelowNext) : terms.Reached items value later :=
  have ⟨done, all, reached⟩ := reached
  ⟨done, all, reached.keeps inPlace keeps bounded⟩

/-- **A call that keeps the objects leads to such a state again**, as every call of a function of a
world does, with the closures that it applies at every nesting depth, when the calls of all other
functions do (`World.keepObjects`). -/
theorem Reached.call (inPlace : ∀ unit ∈ terms.units, unit.InPlace)
    (reached : terms.Reached items value state) (kept : state.KeepsObjects later) :
    terms.Reached items value later :=
  have bounded := reached.heapBelowNext inPlace
  reached.keeps inPlace (kept.1 bounded) (kept.2.2 bounded).1

/-- **After all initializers ran one after another from the initial heap the program is in such a
state**, at any switches of their modules, when no other thread stores a value while they run
(`alone`). So the callers of the claims after the initializers are in one. -/
theorem Reached.initialized (sound : terms.plan.Sound items)
    (reads : terms.plan.readsCheck items terms.statics = true) (checked : terms.check = true)
    (statics : ∀ entry ∈ terms.statics,
      value entry.1 = terms.plan.value items terms.statics entry.1)
    (switches : CellUnit → Source.Model.Externs × Bool)
    (alone : ∀ unit ∈ terms.units, ∀ found, ¬ (switches unit).1.gives.Stores found)
    {final : CertiLean.Runtime.State}
    (run : InitializersRun value (terms.units.map (CellUnit.switched switches)) terms.plan.state final) :
    terms.Reached items value final :=
  ⟨terms.units.reverse ++ [], fun _ member => List.mem_append_left _ (List.mem_reverse.mpr member),
    ReachedBy.of_initializersRun switches alone run (.initial sound reads statics)
      (fun _ member => member) (Bool.and_eq_true_iff.mp checked).2 fun _ member =>
        have ⟨entry, listed, same⟩ := List.mem_map.mp member
        .inl ⟨entry, listed, same⟩⟩

/-- **There is such a state when the initializers terminate**: when their replay from the initial heap
gives values `value` for the closed terms (`replay`) and no other thread stores a value while they run
(`alone`), then the program reaches a state after all of them with these values. The kernel can
evaluate the replay. -/
theorem Reached.of_replay (sound : terms.plan.Sound items)
    (reads : terms.plan.readsCheck items terms.statics = true) (checked : terms.check = true)
    (switches : CellUnit → Source.Model.Externs × Bool)
    (alone : ∀ unit ∈ terms.units, ∀ found, ¬ (switches unit).1.gives.Stores found) {fuel : Nat}
    {final : CellReplay.Cached}
    (replay :
      CellReplay.run fuel (terms.statics.map Prod.fst) (terms.plan.value items terms.statics)
        (CellReplay.Cached.ofState terms.plan.state) (terms.units.map (CellUnit.switched switches)) =
          some (value, final)) :
    ∃ state, terms.Reached items value state :=
  have ⟨kept, run⟩ := CellReplay.run_sound replay
  ⟨_, .initialized sound reads checked
    (fun entry member => kept entry.1 (List.mem_map_of_mem member)) switches alone run⟩

end ClosedTerms

namespace RouteFunction

/-! ## The claim in the states of the program -/

/-- **The claim of `f` over every closed world of `program` that has the functions `needs`, in the
states of the program**, over the base runtimes `base` and at the tie `more` (`RefinesBesideOf`). It is
`RefinesOverEveryCallerOf` with another premise about the closed terms of `f`: the caller is in a state
that the program reaches after all their initializers (`ClosedTerms.Reached`). -/
def RefinesOverEveryStateOf (f : RouteFunction) (terms : ClosedTerms)
    (items : List Surface.ExternalItem) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (more : RouteConfig) (needs : List Name := []) : Prop :=
  f.RefinesBesideOf (modulePaps f.P ++ terms.held) program base more (needs := needs)
    fun w arguments state =>
      (state.ClosuresOf (fun value => value ∈ arguments ∨ f.externs.gives.Stores value ∨
          ∃ g, w.functions g ∧ g.Finds value)
        fun name => w.Names name ∨ name ∈ modulePaps f.P ++ terms.held) ∧
        terms.Reached items f.value state

/-- **The claim of `f` over every closed world in every state that the program reaches**:

* `data`: the data `terms` are those of the C file of `input` (`ClosedTerms.Of`);
* `module`, `initializers`: the runs of `f` and of the functions of its module, and those of the
  initializers, write only to counted objects. So the call of `f` leads from such a state to another
  one (`RefinesOverEveryState.next`);
* `everywhere`: in every program that contains this file up to local names and has an initial memory,
  over all base runtimes with the layers of the route and at every tie with the switches `need`, `f`
  refines from all callers of `RefinesOverEveryStateOf`, over every closed world that has the functions
  `needs`, by default none. It is the claim of the C function of `f` under all local names `names` that
  are not names of definitions of the program. -/
structure RefinesOverEveryState (f : RouteFunction) (terms : ClosedTerms) (input : Closing.Input)
    (need : RouteConfig) (needs : List Name := []) : Prop where
  data : terms.Of input f
  module : f.source.InPlace
  initializers : ∀ unit ∈ terms.units, unit.InPlace
  everywhere :
    ∀ program : CheckedProgram, program.input.ContainsUpToLocals input.whole →
      (∃ memory, Global.initialMemory program.input = some memory) →
        ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base f.externs f.contracts →
          ∀ more : RouteConfig, more.Extends need →
            ∀ names : Clight.Renaming, names.Fixes program.input →
              (f.renameLocals names).RefinesOverEveryStateOf terms
                input.programCertificate.surfaceUnit.items program base more needs

/-- **A claim with the closed terms as the program computes them holds in every state that the
program reaches** (`ClosedTerms.Reached.computed`), when the runs of the module of `f` and of the
initializers write only to counted objects. -/
theorem RefinesOverEveryCaller.everyState {f : RouteFunction} {terms : ClosedTerms}
    {input : Closing.Input} {need : RouteConfig} {needs : List Name}
    (claim : f.RefinesOverEveryCaller terms input need needs) (module : f.source.InPlace)
    (initializers : ∀ unit ∈ terms.units, unit.InPlace) :
    f.RefinesOverEveryState terms input need needs where
  data := claim.data
  module := module
  initializers := initializers
  everywhere := fun program contains starts base runtime more le names fixed =>
    (claim.everywhere program contains starts base runtime more le names fixed).mono
      fun _ _ _ caller => ⟨caller.1, caller.2.computed initializers⟩

/-- The claim in a program that contains the file, for the C function with the local names of the
file. -/
theorem RefinesOverEveryState.refines {f : RouteFunction} {terms : ClosedTerms}
    {input : Closing.Input} {need : RouteConfig} {needs : List Name}
    (claim : f.RefinesOverEveryState terms input need needs)
    {program : CheckedProgram} (contains : program.input.ContainsUpToLocals input.whole)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base f.externs f.contracts)
    {more : RouteConfig} (le : more.Extends need) :
    f.RefinesOverEveryStateOf terms input.programCertificate.surfaceUnit.items program base more
      needs :=
  f.renameLocals_refl ▸
    claim.everywhere program contains starts base runtime more le .refl (.refl _)

/-- **After a call of `f` the program is in such a state again**, with the closures that it applies at
every nesting depth: those of the functions of a world `w`, of the functions `names` of its module,
and calls `foreign` of other functions that keep the objects. These are the source runs of the claim
(`RefinesBesideOf`), so it holds for the next call too. -/
theorem RefinesOverEveryState.next {f : RouteFunction} {terms : ClosedTerms}
    {input : Closing.Input} {need more : RouteConfig} {needs : List Name}
    (claim : f.RefinesOverEveryState terms input need needs)
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} (w : World more base program projectionIds)
    {foreign : Nat → SourceCalls} (others : ∀ depth, KeepObjects (foreign depth)) {names : List Name}
    {depth : Nat} {arguments : List SourceValue} {state later : CertiLean.Runtime.State}
    {result : SourceValue}
    (reached : terms.Reached input.programCertificate.surfaceUnit.items f.value state)
    (called : f.source.Call (w.callsBeside f foreign names) depth arguments state later result) :
    terms.Reached input.programCertificate.surfaceUnit.items f.value later :=
  reached.call claim.initializers <| claim.module.call
    (fun below _ => w.keepObjects_beside claim.module names others below) called

end RouteFunction

/-! ## All functions of a world -/

namespace World

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers} {w : World need base program projectionIds}
  {state later : CertiLean.Runtime.State}

/-- **The program reaches `state` for every function of the world `w`.** Each function has the data
of its closed terms in its C file (`ClosedTerms.Of`), the setters and the deletions of their
initializers act on counted objects, the program reaches `state` after these initializers
(`ClosedTerms.Reached`), and the world has the function of every closure that these closed terms can
hold. -/
def Reached (w : World need base program projectionIds) (state : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃f⦄, w.functions f → ∃ (input : Closing.Input) (terms : ClosedTerms), terms.Of input f ∧
    (∀ unit ∈ terms.units, unit.InPlace) ∧ (∀ name ∈ terms.held, w.Names name) ∧
      terms.Reached input.programCertificate.surfaceUnit.items f.value state

/-- In such a state the closed terms of the functions of the world reach only closures of functions
of the world. -/
theorem Reached.closuresOf (reached : w.Reached state) :
    state.ClosuresOf (fun value => ∃ f, w.functions f ∧ f.Stored value) w.Names := by
  intro address object function arity fixedArgs found lookup payload
  obtain ⟨f, member, found⟩ := found.of_exists
  obtain ⟨_, _, of, inPlace, held, reached⟩ := reached member
  exact held _ ((reached.computed inPlace).closuresOf of found lookup payload)

/-- **A function of a closed world refines in every state that the program reaches**, from all
arguments that reach only closures of functions of the world, as the values that other threads store
do, with any calls `foreign` of the functions outside it: `World.refines_reached_member`, where the
states give the condition on the closed terms (`Reached.closuresOf`). -/
theorem refines_program (w : World need base program projectionIds) (closed : w.Closed)
    {codes : Name → Value} (named : w.Named codes) {f : RouteFunction} (member : w.functions f)
    {foreign : Nat → SourceCalls}
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ w.Names name)
    (depth : Nat) :
    RouteWarmModuleCallRefinesFrom
      (fun arguments state => state.ClosuresOf (fun value => value ∈ arguments ∨
          ∃ g, w.functions g ∧ g.externs.gives.Stores value) w.Names ∧ w.Reached state) codes
      f.globals need (nestedRouteBase program base (depth + 1))
      (f.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign) depth)))
      w.Tables program projectionIds f.P f.function f.declaration f.code :=
  fun entry entryHeap arguments state entryState result bodyState caller =>
    w.refines_reached_member closed named member apart depth entry entryHeap arguments state
      entryState result bodyState <| (caller.1.or caller.2.closuresOf).mono (fun value root => by
        have found {g : RouteFunction} (inside : w.functions g) (found : g.Finds value) :
            (value ∈ arguments ∨ ∃ g, w.functions g ∧ g.externs.gives.Stores value) ∨
              ∃ g, w.functions g ∧ g.Stored value :=
          found.symm.imp (fun given => .inr ⟨g, inside, given⟩) fun stored => ⟨g, inside, stored⟩
        rcases root with listed | own | ⟨g, inside, other⟩
        · exact .inl (.inl listed)
        · exact found member own
        · exact found inside other) fun _ named => named

/-- **Every call of a function of a closed world leads from such a state to another one**, with the
closures that it applies at every nesting depth, when the calls `foreign` of the functions outside
the world keep the objects. Take values `roots` of the caller, the arguments and the values that
other threads store among them, that reach only closures of functions of the world. After the call
they and the result still do. So `refines_program` holds for the next call too, from any of these
values. -/
theorem Reached.call (closed : w.Closed) (reached : w.Reached state)
    {foreign : Nat → SourceCalls} (others : ∀ depth, KeepObjects (foreign depth))
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ w.Names name)
    {f : RouteFunction} (member : w.functions f) {depth : Nat} {arguments : List SourceValue}
    {result : SourceValue}
    (called : f.source.Call (w.callsWith foreign) depth arguments state later result)
    {roots : SourceValue → Prop} (given : ∀ value ∈ arguments, roots value)
    (stores : ∀ g, w.functions g → ∀ value, g.externs.gives.Stores value → roots value)
    (closures : state.ClosuresOf roots w.Names) :
    w.Reached later ∧ later.ClosuresOf (fun value => roots value ∨ value = result) w.Names := by
  have certified := w.certified member
  have bounded : state.HeapBelowNext :=
    have ⟨_, _, _, inPlace, _, reached⟩ := reached member
    reached.heapBelowNext inPlace
  have kept := certified.source_inPlace.call (fun below _ => w.keepObjects others below) called
  refine ⟨fun g inside => ?_, ?_⟩
  · obtain ⟨input, terms, of, inPlace, held, reached⟩ := reached inside
    exact ⟨input, terms, of, inPlace, held, reached.call inPlace kept⟩
  · refine (w.closures_kept closed certified.declared certified.isCode (closed member) apart
      (roots := fun value => roots value ∨ ∃ g, w.functions g ∧ g.Stored value) ?_
      (closures.or reached.closuresOf) bounded called.2).mono
        (fun _ root => root.imp_left .inl) fun _ named => named
    have found {g : RouteFunction} (inside : w.functions g) {value : SourceValue}
        (found : g.Finds value) : roots value ∨ ∃ g, w.functions g ∧ g.Stored value :=
      found.symm.imp (stores g inside value) fun stored => ⟨g, inside, stored⟩
    rintro value (listed | own | ⟨g, inside, other⟩)
    · exact .inl (given value listed)
    · exact found member own
    · exact found inside other

end World

end CertiLean.EndToEnd
