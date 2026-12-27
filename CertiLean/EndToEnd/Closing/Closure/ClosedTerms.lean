/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.EveryWorld
public import CertiLean.EndToEnd.Closing.Route.Cells
public import CertiLean.EndToEnd.Closing.Static.Runs

/-!
# Closed terms that hold what the program computes

The claim of a function `f` over every closed world (`RouteFunction.RefinesOverEveryWorld`) has a
condition on the closed terms of `f`: they reach only closures of certified functions. A caller
cannot choose what a closed term holds. It is a static object of the C file, or the result of the
initializer of a once cell. This module proves the condition from this:

* `State.SameContents`: values with the same contents in two states. The counts of the objects may
  differ, and so may everything that the values do not reach;
* `ClosedTerms`: where the closed terms of a module come from: the static objects of its C file and
  the initializers of its once cells, with the functions `held` of the closures that these can make.
  `ClosedTerms.Of`: these data are those of a given C file and cover the closed terms of `f`;
* `ClosedTerms.Computed`: **the closed terms have in a source state the contents that the program
  computes**: they started as the C file lays them out, the initializers ran, each after those of
  the cells that it reads, and between the runs anything happened that keeps their contents
  (`ClosedTerms.ComputedBy`);
* `ClosedTerms.Computed.closuresOf`: **then every closure that they reach is one of a function of
  `held`**, by the static objects and by the runs of the initializers (`Exec.within`), at any depth;
* `RouteFunction.RefinesOverEveryCaller`: **the claim of `f` over every closed world, with the
  closed terms of `f` as the program computes them**. The condition on closures is left on the
  arguments, on the closed terms of the functions of the world and on the values that other threads store.
  `RouteFunction.RefinesOverWorlds.everyCaller` gives it when the C file also certifies the functions
  `held`;
* `ClosedTerms.computed_start`, `ClosedTerms.Computed.of_initializersRun`: the contents are there in
  the initial heap of the program when no once cell is read, and after the initializers ran one after
  another.

An initializer that applies a closure has no run in the source model of these runs, so the premise
`Computed` does not hold for a program with one, and certify does not add this claim then. All results
are for every program and every closed world (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

variable {state other : State} {roots : Value → Prop} {N : Name → Prop}

/-! ## Values with the same contents in two states -/

/-- **The values `roots` have in `other` the contents that they have in `state`**: at every address
that they reach in `state` the two heaps have an object with the same payload, or none. The headers
may differ, so counts and the marks of `lean_mark_persistent` do not matter. -/
def State.SameContents (state other : State) (roots : Value → Prop) : Prop :=
  ∀ ⦃address⦄, state.Reaches roots address →
    (state.heap address).map (·.payload) = (other.heap address).map (·.payload)

/-- Values with the same contents reach no address in `other` that they do not reach in `state`. -/
theorem State.SameContents.reaches (same : state.SameContents other roots) {address : Address}
    (reached : other.Reaches roots address) : state.Reaches roots address := by
  induction reached with
  | root root => exact .root root
  | value _ lookup held ih =>
      have contents := same ih
      rw [lookup] at contents
      obtain ⟨_, found, payload⟩ := Option.map_eq_some_iff.mp contents
      exact .value ih found (payload ▸ held)

/-- **Values with the same contents reach the same closures.** -/
theorem State.SameContents.closuresOf (same : state.SameContents other roots)
    (closures : state.ClosuresOf roots N) : other.ClosuresOf roots N := by
  intro address object function arity fixedArgs reached lookup payload
  have before := same.reaches reached
  have contents := same before
  rw [lookup] at contents
  obtain ⟨_, found, equal⟩ := Option.map_eq_some_iff.mp contents
  exact closures before found (equal.trans payload)

/-- The marks of `lean_mark_persistent` change no payload. -/
theorem MarkPersistentRun.payload_eq {worklist worklist' : List Value} {later : State}
    (run : MarkPersistentRun worklist state worklist' later) (address : Address) :
    (state.heap address).map (·.payload) = (later.heap address).map (·.payload) := by
  induction run with
  | refl => rfl
  | tail step _ ih =>
      refine Eq.trans ?_ ih
      cases step with
      | tagged | persistent => rfl
      | @mark marked _ _ _ object lookup _ _ =>
          by_cases same : address = marked
          · subst same
            simp only [State.replaceObject, lookup, Heap.insert_self]
            rfl
          · simp only [State.replaceObject, Heap.insert_other _ _ _ _ same]

/-- **The step of the cold read of a cell keeps the contents of all values.** -/
theorem MarkCell.sameContents {value : Value} {later : State} (mark : MarkCell value state later)
    (roots : Value → Prop) : state.SameContents later roots := by
  cases value with
  | scalar =>
      obtain rfl : later = state := mark
      exact fun _ _ => rfl
  | tagged | heap => exact fun _ _ => MarkPersistentRun.payload_eq mark _

/-- The step of the cold read of a cell keeps the heap below its frontier. -/
theorem MarkCell.heapBelowNext {value : Value} {later : State} (mark : MarkCell value state later)
    (bounded : state.HeapBelowNext) : later.HeapBelowNext := by
  have run {worklist worklist' : List Value} {first last : State}
      (run : MarkPersistentRun worklist first worklist' last) (bounded : first.HeapBelowNext) :
      last.HeapBelowNext := by
    induction run with
    | refl => exact bounded
    | tail step _ ih =>
        refine ih ?_
        cases step with
        | tagged | persistent => exact bounded
        | mark lookup _ _ => exact State.replaceObject_heapBelowNext _ _ _ _ bounded lookup
  cases value with
  | scalar =>
      obtain rfl : later = state := mark
      exact bounded
  | tagged | heap => exact run mark bounded

/-- What fewer values reach, more reach. -/
theorem State.Reaches.mono {fewer : Value → Prop} {address : Address}
    (reached : state.Reaches fewer address) (within : ∀ value, fewer value → roots value) :
    state.Reaches roots address := by
  induction reached with
  | root root => exact .root (within _ root)
  | value _ lookup held ih => exact .value ih lookup held

/-- What values reach, some of them reach. -/
theorem State.Reaches.or {first second : Value → Prop} {address : Address}
    (reached : state.Reaches (fun value => first value ∨ second value) address) :
    state.Reaches first address ∨ state.Reaches second address := by
  induction reached with
  | root root => exact root.imp .root .root
  | value _ lookup held ih => exact ih.imp (.value · lookup held) (.value · lookup held)

/-- The closures that values reach are those that some of them reach. -/
theorem State.ClosuresOf.or {first second : Value → Prop} (one : state.ClosuresOf first N)
    (two : state.ClosuresOf second N) :
    state.ClosuresOf (fun value => first value ∨ second value) N :=
  fun _ _ _ _ _ reached lookup payload =>
    reached.or.elim (one · lookup payload) (two · lookup payload)

/-- The closures that fewer values reach are of functions of a larger set. -/
theorem State.ClosuresOf.mono {fewer : Value → Prop} {more : Name → Prop}
    (closures : state.ClosuresOf roots N) (within : ∀ value, fewer value → roots value)
    (names : ∀ name, N name → more name) : state.ClosuresOf fewer more :=
  fun _ _ _ _ _ reached lookup payload => names _ (closures (reached.mono within) lookup payload)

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
open CertiLean.ListPositions (allAt allAt_sound)
open CertiLean.Tactic.Header

/-- The projection identifiers of the inline-closure header. -/
local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

/-! ## The static objects -/

/-- **The closed terms `statics` have in the heap of `state` the contents that a C file with the items
`items` lays out**, each with its C name. There is a place for every static object of the plan `plan`
at which the heap has an object with the payload of that static, whose fields are the places of the
statics that it names (`StaticShape.object`). And each closed term is the place of the static to which
its pointer global points (`pointerPosition?`). -/
def StaticPlan.LaidOut (plan : StaticPlan) (items : List Surface.ExternalItem)
    (statics : List (Name × String)) (value : Name → SourceValue)
    (state : CertiLean.Runtime.State) : Prop :=
  ∃ place : Nat → SourceAddress,
    (∀ position ∈ plan.positions, ∀ shape, plan.shape? position = some shape →
      (state.heap (place position)).map (·.payload) =
        some (shape.object place plan.function (plan.split position)).payload) ∧
      ∀ entry ∈ statics, ∀ position, pointerPosition? items entry.2 = some position →
        value entry.1 = .heap (place position)

/-- **The initial heap of the statics has them as the C file lays them out**: at the source addresses
of the plan, where the claims from the initial memory of the program start. -/
theorem StaticPlan.laidOut_state {plan : StaticPlan} {items : List Surface.ExternalItem}
    {statics : List (Name × String)} (reads : plan.readsCheck items statics = true) :
    plan.LaidOut items statics (plan.value items statics) plan.state := by
  refine ⟨plan.address, fun position member shape found => ?_, fun entry member position found => ?_⟩
  · rw [StaticPlan.heap_address member found]
    rfl
  · obtain ⟨_, _, other, same⟩ := StaticPlan.of_readsCheck reads member
    cases found.symm.trans other
    exact congrArg CertiLean.Runtime.Value.heap same

/-- A word that is an object field is in every part of the heap with the places of the statics. -/
theorem _root_.CertiLean.EmitC.ToClight.ShapeWord.source_in {positions : List Nat} {word : ShapeWord}
    (field : word.IsField positions) {place : Nat → SourceAddress} {S : SourceAddress → Prop}
    (inside : ∀ position ∈ positions, S (place position)) : (word.source place).In S := by
  cases word with
  | static position => exact inside position field
  | boxed | invalid => trivial

/-- The object of a static whose fields are statics of the plan is in every part of the heap with
their places, when a closure is one of a function of `N`. -/
theorem _root_.CertiLean.EmitC.ToClight.StaticShape.Sound.payload_in {positions : List Nat}
    {split : Nat × Nat} {shape : StaticShape} (sound : shape.Sound positions split)
    {place : Nat → SourceAddress} {function : String → Name} {S : SourceAddress → Prop}
    {N : Name → Prop} (inside : ∀ position ∈ positions, S (place position))
    (closure : ∀ cName arity fixed, shape = .closure cName arity fixed → N (function cName)) :
    (shape.object place function split).payload.In S N := by
  have held {words : List ShapeWord} (fields : ∀ word ∈ words, word.IsField positions) :
      ∀ value ∈ words.map (·.source place), value.In S := by
    rintro _ member
    obtain ⟨word, listed, rfl⟩ := List.mem_map.mp member
    exact ShapeWord.source_in (fields word listed) inside
  cases shape with
  | string | byteArray => exact .leaf rfl nofun
  | constructor => exact .constructor (held sound.2.2.2.2)
  | array => exact .array (held sound.2)
  | closure cName arity fixed =>
      refine ⟨held sound.2, fun _ _ _ same => ?_⟩
      cases same
      exact closure cName arity fixed rfl

/-- **Static objects reach only the closures that the C file has among them.** -/
theorem StaticPlan.LaidOut.closuresOf {plan : StaticPlan} {items : List Surface.ExternalItem}
    {statics : List (Name × String)} {value : Name → SourceValue} {state : CertiLean.Runtime.State}
    (laidOut : plan.LaidOut items statics value state) (sound : plan.Sound items)
    (reads : plan.readsCheck items statics = true) {N : Name → Prop}
    (closures : ∀ position ∈ plan.positions, ∀ cName arity fixed,
      plan.shape? position = some (.closure cName arity fixed) → N (plan.function cName)) :
    state.ClosuresOf (fun found => ∃ entry ∈ statics, value entry.1 = found) N := by
  obtain ⟨place, contents, places⟩ := laidOut
  refine CertiLean.Runtime.State.closuresOf_of_objects
    (S := fun address => ∃ position ∈ plan.positions, place position = address) ?_ ?_
  · rintro _ object ⟨position, member, rfl⟩ lookup
    obtain ⟨_, shape, static⟩ := sound.statics position member
    have payload := contents position member shape static.shape_eq
    rw [lookup, Option.map_some, Option.some.injEq] at payload
    rw [payload]
    exact static.sound.payload_in (fun other listed => ⟨other, listed, rfl⟩)
      fun cName arity fixed same => closures position member cName arity fixed (same ▸ static.shape_eq)
  · rintro _ ⟨entry, member, rfl⟩
    obtain ⟨position, listed, found, -⟩ := StaticPlan.of_readsCheck reads member
    rw [places entry member position found]
    exact ⟨position, listed, rfl⟩

/-! ## The closed terms of a module -/

/-- **Where the closed terms of a module come from.** -/
structure ClosedTerms where
  /-- The static objects of the C file that the closed terms reach. -/
  plan : StaticPlan
  /-- The closed terms that are static objects, each with its C name. -/
  statics : List (Name × String)
  /-- The initializers of the once cells, and of the constants that the initializer of the module
  computes: those of the closed terms that the module reads, and of those that the initializers read
  in turn, each after the ones that it reads. -/
  units : List CellUnit
  /-- The functions of the closures that the static objects have and that the initializers build. -/
  held : List Name

/-- The names of the closed terms that an initializer reads. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.CellUnit.reads (unit : CellUnit) : List Name :=
  unit.pointers.map (·.1) ++ unit.cells.map (·.1)

namespace ClosedTerms

/-- The values of the closed terms that are static objects and of the once cells of the initializers
`done`. -/
def Values (terms : ClosedTerms) (value : Name → SourceValue) (done : List CellUnit)
    (found : SourceValue) : Prop :=
  (∃ entry ∈ terms.statics, value entry.1 = found) ∨ ∃ unit ∈ done, value unit.cell.1 = found

/-- **How the program computes the closed terms**, up to the source state of the last index, when the
initializers `done` ran:

* `start`: the static objects are as the C file lays them out (`StaticPlan.LaidOut`), and no
  initializer ran;
* `run`: the initializer `unit` runs. It reads static objects and results of `done`, and its body
  returns the value of its cell in the calls of its module. The answers of foreign calls, the tags
  that a `cases` reads and the arities of the closures may be any (`externs`, `smallTags`,
  `globals`). Other threads may run beside it. A value that they store is new, or the closed terms before it
  reach it (`others`);
* `keep`: anything happens that keeps the contents of the closed terms there are
  (`State.SameContents`): the marks of the cold read of a cell (`MarkCell.sameContents`), counts,
  and all changes of other objects. -/
inductive ComputedBy (terms : ClosedTerms) (items : List Surface.ExternalItem)
    (value : Name → SourceValue) : List CellUnit → CertiLean.Runtime.State → Prop
  | start {state : CertiLean.Runtime.State}
      (laidOut : terms.plan.LaidOut items terms.statics value state) :
      ComputedBy terms items value [] state
  | run {done : List CellUnit} {unit : CellUnit} {state last : CertiLean.Runtime.State}
      {externs : Source.Model.Externs} {smallTags : Bool} {globals : GlobalInfo}
      (before : ComputedBy terms items value done state) (listed : unit ∈ terms.units)
      (reads : ∀ name ∈ unit.reads, (∃ entry ∈ terms.statics, entry.1 = name) ∨
        ∃ earlier ∈ done, earlier.cell.1 = name)
      (bounded : state.HeapBelowNext)
      (others : ∀ found, externs.gives.Stores found → found.In fun address =>
        state.Reaches (terms.Values value done) address ∨ state.next ≤ address)
      (execution : Exec (CertiLean.Runtime.model
          (((Source.Model.routePrims externs smallTags).withWarmCells
            (Closing.tablesStored unit.pointers unit.cells value)).closeCallsAt globals unit.calls))
          .empty (Source.Model.enter state) unit.code (.returned (value unit.cell.1) last)) :
      ComputedBy terms items value (unit :: done) (Source.Model.leave state last)
  | keep {done : List CellUnit} {state later : CertiLean.Runtime.State}
      (before : ComputedBy terms items value done state)
      (same : state.SameContents later (terms.Values value done)) :
      ComputedBy terms items value done later

/-- **The closed terms hold in `state` what the program computes**: with the values `value` they come
from the static objects of the C file with the items `items` and from the runs of all initializers
(`ComputedBy`). -/
def Computed (terms : ClosedTerms) (items : List Surface.ExternalItem)
    (value : Name → SourceValue) (state : CertiLean.Runtime.State) : Prop :=
  ∃ done, (∀ unit ∈ terms.units, unit ∈ done) ∧ terms.ComputedBy items value done state

/-- Whether each initializer of a list reads only closed terms with a name in `ready` and results of
the initializers before it. -/
def orderedCheck : List Name → List CellUnit → Bool
  | _, [] => true
  | ready, unit :: later =>
      unit.reads.all ready.contains && orderedCheck (unit.cell.1 :: ready) later

/-- The check of `terms`: the functions of the closures among the static objects, and those that the
initializers and their modules partially apply, are in `held`, and each initializer reads static
objects and results of the initializers before it. -/
def check (terms : ClosedTerms) : Bool :=
  allAt (fun _ shape =>
    match shape with
    | some (.closure cName _ _) => terms.held.contains (terms.plan.function cName)
    | _ => true) 0 terms.plan.table terms.plan.positions &&
  (terms.units.all fun unit =>
    (paps unit.code ++ modulePaps unit.calls).all terms.held.contains) &&
  orderedCheck (terms.statics.map (·.1)) terms.units

/-- The check gives the functions of the closures among the static objects. -/
theorem plan_of_check {terms : ClosedTerms} (checked : terms.check = true) :
    ∀ position ∈ terms.plan.positions, ∀ cName arity fixed,
      terms.plan.shape? position = some (.closure cName arity fixed) →
        terms.plan.function cName ∈ terms.held := by
  intro position member cName arity fixed shape_eq
  obtain ⟨shape, found, here⟩ :=
    (allAt_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).2 position member
  rw [StaticPlan.shape?, found] at shape_eq
  cases (shape_eq : shape = _)
  exact List.contains_iff_mem.mp here

/-- The check gives the functions that an initializer and its module partially apply. -/
theorem unit_of_check {terms : ClosedTerms} (checked : terms.check = true) {unit : CellUnit}
    (listed : unit ∈ terms.units) :
    (∀ name ∈ paps unit.code, name ∈ terms.held) ∧
      ∀ name ∈ modulePaps unit.calls, name ∈ terms.held := by
  have here := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2 unit listed
  rw [List.all_append, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at here
  exact ⟨fun name member => List.contains_iff_mem.mp (here.1 name member),
    fun name member => List.contains_iff_mem.mp (here.2 name member)⟩

/-- A stored value of tables is the value of one of their names. -/
theorem stored_eq {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {name : Name} {found : SourceValue}
    (read : Closing.tablesStored pointers cells value name = some found) :
    (name ∈ pointers.map (·.1) ∨ name ∈ cells.map (·.1)) ∧ value name = found := by
  rcases StaticValues.exists_mem_of_storedWithCells (by rw [← Closing.tablesStored, read]; rfl)
    with ⟨identifier, member⟩ | ⟨slot, cell, member⟩
  · exact ⟨.inl (List.mem_map_of_mem member),
      Option.some.inj ((StaticValues.storedWithCells_of_static member).symm.trans read)⟩
  · obtain ⟨listed, inside, same⟩ := List.mem_map.mp member
    exact ⟨.inr (List.mem_map.mpr ⟨listed, inside, congrArg Prod.fst same⟩),
      Option.some.inj ((StaticValues.storedWithCells_of_cell member).symm.trans read)⟩

/-- **The run of an initializer stays in what the closed terms reach that it reads and in what it
allocates** (`Exec.within`), and so does its value. Every closure that it can reach there is one of a
function of `N`, when those that the closed terms reach are, and the functions that the initializer
and its module partially apply. -/
theorem within_run {terms : ClosedTerms} {value : Name → SourceValue} {done : List CellUnit}
    {unit : CellUnit} {state last : CertiLean.Runtime.State} {externs : Source.Model.Externs}
    {smallTags : Bool} {globals : GlobalInfo} {N : Name → Prop}
    (closures : state.ClosuresOf (terms.Values value done) N)
    (own : ∀ name ∈ paps unit.code, N name) (calls : ∀ name ∈ modulePaps unit.calls, N name)
    (reads : ∀ name ∈ unit.reads, (∃ entry ∈ terms.statics, entry.1 = name) ∨
      ∃ earlier ∈ done, earlier.cell.1 = name)
    (bounded : state.HeapBelowNext)
    (others : ∀ found, externs.gives.Stores found → found.In fun address =>
      state.Reaches (terms.Values value done) address ∨ state.next ≤ address)
    (execution : Exec (CertiLean.Runtime.model
        (((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored unit.pointers unit.cells value)).closeCallsAt globals unit.calls))
        .empty (Source.Model.enter state) unit.code (.returned (value unit.cell.1) last)) :
    CertiLean.Runtime.State.Within
        (fun address => state.Reaches (terms.Values value done) address ∨ state.next ≤ address) N
        last ∧
      (value unit.cell.1).In fun address =>
        state.Reaches (terms.Values value done) address ∨ state.next ≤ address := by
  have stored (name : Name) (found : SourceValue)
      (read : Closing.tablesStored unit.pointers unit.cells value name = some found) :
      found.In fun address =>
        state.Reaches (terms.Values value done) address ∨ state.next ≤ address := by
    obtain ⟨member, rfl⟩ := stored_eq read
    refine CertiLean.Runtime.State.Reaches.in ?_
    rcases reads name (List.mem_append.mpr member) with ⟨entry, inside, rfl⟩ | ⟨before, ran, rfl⟩
    · exact .inl ⟨entry, inside, rfl⟩
    · exact .inr ⟨before, ran, rfl⟩
  exact (Exec.within
    (((Source.Model.routePrims_stepsWithin externs smallTags _ N others).withWarmCells
      stored).closeCallsAt globals calls) execution own (JoinEnv.papsIn_empty _)
    (closures.within bounded)).2

/-- **Closed terms that the program computes reach only closures of the functions `held`**, by
induction on how it computes them. The static objects have only such closures
(`StaticPlan.LaidOut.closuresOf`), and the run of an initializer builds and reaches only such ones
(`within_run`). -/
theorem ComputedBy.closuresOf {terms : ClosedTerms} {items : List Surface.ExternalItem}
    (sound : terms.plan.Sound items) (reads : terms.plan.readsCheck items terms.statics = true)
    (checked : terms.check = true) {value : Name → SourceValue} {done : List CellUnit}
    {state : CertiLean.Runtime.State} (computed : terms.ComputedBy items value done state) :
    state.ClosuresOf (terms.Values value done) (· ∈ terms.held) := by
  induction computed with
  | start laidOut =>
      exact (laidOut.closuresOf sound reads (plan_of_check checked)).mono
        (fun _ found => found.resolve_right fun ⟨_, member, _⟩ => List.not_mem_nil member)
        fun _ held => held
  | keep _ same ih => exact same.closuresOf ih
  | run _ listed earlier bounded others execution ih =>
      obtain ⟨own, calls⟩ := unit_of_check checked listed
      have within := within_run ih own calls earlier bounded others execution
      refine CertiLean.Runtime.State.closuresOf_of_objects within.1.objects ?_
      rintro found (member | ⟨other, member, rfl⟩)
      · exact CertiLean.Runtime.State.Reaches.in (.inl member)
      · rcases List.mem_cons.mp member with rfl | member
        · exact within.2
        · exact CertiLean.Runtime.State.Reaches.in (.inr ⟨other, member, rfl⟩)

/-- **The data `terms` are those of the C file of `input`, for the closed terms of `f`**:

* `sound`, `named`: the plan has static objects of the C file, with the functions of its function
  table;
* `reads`: the pointer globals of `statics` point to static objects of the plan;
* `recorded`: each initializer is the body of its closed term among the declarations of the program,
  with functions of the program;
* `covered`: the closed terms of `f` are among `statics` and the results of the initializers;
* `checked`: every closure of these data is one of a function of `held` (`check`). -/
structure Of (terms : ClosedTerms) (input : Closing.Input) (f : RouteFunction) : Prop where
  sound : terms.plan.Sound input.programCertificate.surfaceUnit.items
  named : terms.plan.Named f.context
  reads :
    terms.plan.readsCheck input.programCertificate.surfaceUnit.items terms.statics = true
  recorded :
    ∀ unit ∈ terms.units,
      (∃ declaration ∈ input.resolved.internalized.declarations.toList,
        declaration.name = unit.cell.1 ∧ declaration.value = .code unit.code) ∧
      ∀ declaration ∈ unit.calls, declaration ∈ input.resolved.internalized.declarations.toList
  covered :
    (∀ pointer ∈ f.pointers,
      (∃ entry ∈ terms.statics,
        pointer = (entry.1, LP64ClightContext.sourceIdentifier entry.2)) ∨
      ∃ unit ∈ terms.units, pointer = (unit.cell.1, unit.cell.2.2.1)) ∧
    ∀ cell ∈ f.cells, ∃ unit ∈ terms.units, unit.cell = cell
  checked : terms.check = true

/-- **The closed terms of `f` that hold what the program computes reach only closures of the
functions `held`**, at any depth of fields and captured values. -/
theorem Computed.closuresOf {terms : ClosedTerms} {input : Closing.Input} {f : RouteFunction}
    (of : terms.Of input f) {state : CertiLean.Runtime.State}
    (computed : terms.Computed input.programCertificate.surfaceUnit.items f.value state) :
    state.ClosuresOf f.Stored (· ∈ terms.held) := by
  obtain ⟨done, all, computed⟩ := computed
  refine (computed.closuresOf of.sound of.reads of.checked).mono ?_ fun _ held => held
  rintro found ⟨name, read⟩
  obtain ⟨member | member, rfl⟩ := stored_eq read
  · obtain ⟨pointer, inside, rfl⟩ := List.mem_map.mp member
    rcases of.covered.1 pointer inside with ⟨entry, listed, rfl⟩ | ⟨unit, listed, rfl⟩
    · exact .inl ⟨entry, listed, rfl⟩
    · exact .inr ⟨unit, all unit listed, rfl⟩
  · obtain ⟨cell, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨unit, listed, rfl⟩ := of.covered.2 cell inside
    exact .inr ⟨unit, all unit listed, rfl⟩

/-- They are the data of the closed terms of every function of the module of `f`. -/
theorem Of.member {terms : ClosedTerms} {input : Closing.Input} {f : RouteFunction}
    (of : terms.Of input f) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : terms.Of input { f with function, declaration, code } :=
  ⟨of.sound, of.named, of.reads, of.recorded, of.covered, of.checked⟩

/-! ## The data from a C file -/

/-- **An initializer in a program, by the positions of its declarations**: the closed term `cell` with
its type and its identifiers, the position `own` of its declaration, the positions `calls` of the
declarations of its module, and the closed terms that these read. -/
structure Initializer where
  /-- The closed term. -/
  cell : Name × Expr × Clight.Ident × Clight.Ident
  /-- The position of its declaration. -/
  own : Nat
  /-- The positions of the declarations of its module. -/
  calls : List Nat
  /-- The static objects that the module reads. -/
  pointers : List (Name × Clight.Ident)
  /-- The once cells that the module reads. -/
  cells : List (Name × Expr × Clight.Ident × Clight.Ident)

/-- The initializer with its declarations among `declarations`. There is none when the declaration at
the position `own` has another name than the closed term, or no body. -/
def Initializer.unit? (declarations : List (Decl .impure)) (initializer : Initializer) :
    Option CellUnit :=
  match declarations[initializer.own]? with
  | none => none
  | some declaration =>
      match declaration.value with
      | .extern _ => none
      | .code code =>
          if declaration.name == initializer.cell.1 then
            some {
              cell := initializer.cell
              code
              calls := initializer.calls.filterMap (declarations[·]?)
              pointers := initializer.pointers
              cells := initializer.cells }
          else none

/-- The data with these tables for the program of `input`: the positions of the static objects in its C
file with the split of their scalar words and the functions of their closures
(`StaticPlan.ofTables`), the closed terms `statics` that are static objects, the initializers, and the
functions `held`. -/
noncomputable def ofTables (input : Closing.Input) (positions : List Nat) (splits : List (Nat × Nat × Nat))
    (functions : List (String × Name)) (statics : List (Name × String))
    (initializers : List Initializer) (held : List Name) : ClosedTerms where
  plan := .ofTables input.programCertificate.surfaceUnit.items positions splits functions
  statics
  units := initializers.filterMap (·.unit? input.resolved.internalized.declarations.toList)
  held

/-- An initializer among `declarations` has the body of the declaration at the position `own`, with its
name, and the declarations at the positions `calls`. -/
theorem Initializer.of_unit? {declarations : List (Decl .impure)} {initializer : Initializer}
    {unit : CellUnit} (found : initializer.unit? declarations = some unit) :
    (∃ declaration, declarations[initializer.own]? = some declaration ∧
      declaration.name = unit.cell.1 ∧ declaration.value = .code unit.code) ∧
      unit.calls = initializer.calls.filterMap (declarations[·]?) := by
  unfold Initializer.unit? at found
  split at found
  · cases found
  · next declaration here =>
      split at found
      · cases found
      · next code value =>
          split at found
          · next same =>
              cases found
              exact ⟨⟨declaration, here, eq_of_beq same, value⟩, rfl⟩
          · cases found

/-- The initializers of `ofTables` are declarations of the program with functions of the program. -/
theorem recorded_ofTables {declarations : List (Decl .impure)} {initializers : List Initializer} :
    ∀ unit ∈ initializers.filterMap (·.unit? declarations),
      (∃ declaration ∈ declarations,
        declaration.name = unit.cell.1 ∧ declaration.value = .code unit.code) ∧
        ∀ declaration ∈ unit.calls, declaration ∈ declarations := by
  intro unit member
  obtain ⟨_, -, found⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨declaration, here, named, value⟩, calls⟩ := Initializer.of_unit? found
  refine ⟨⟨declaration, List.mem_of_getElem? here, named, value⟩, fun _ listed => ?_⟩
  rw [calls] at listed
  exact List.filterMap_getElem?_subset _ _ listed

/-- **The data `terms` with tables for a C file are those of this file** for the closed terms of `f`,
by these checks:

* `sound`: the plan has static objects of the file with their layouts;
* `named`: the function table gives the functions of their closures their C functions;
* `reads`: the pointer globals of the statics point to static objects of the plan;
* `pointers`, `cells`: the closed terms of `f` are among the static objects `statics` and the closed
  terms of the initializers;
* `checked`: the functions of all closures are in `held`, and the initializers are in order.

That each initializer is the body of its closed term in the program needs no check
(`recorded_ofTables`). -/
theorem of_tables {input : Closing.Input} {f : RouteFunction} {positions : List Nat}
    {splits : List (Nat × Nat × Nat)} {functions : List (String × Name)}
    {statics : List (Name × String)} {initializers : List Initializer} {held : List Name}
    {terms : ClosedTerms}
    (tables : terms = ofTables input positions splits functions statics initializers held)
    (sound : terms.plan.check input.programCertificate.surfaceUnit.items = true)
    (named : terms.plan.namedCheck f.context = true)
    (reads :
      terms.plan.readsCheck input.programCertificate.surfaceUnit.items terms.statics = true)
    (pointers : f.pointers ⊆
      (terms.statics.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2)) ++
        terms.units.map fun unit => (unit.cell.1, unit.cell.2.2.1))
    (cells : f.cells ⊆ terms.units.map (·.cell)) (checked : terms.check = true) :
    terms.Of input f := by
  subst tables
  refine ⟨StaticPlan.sound_of_check _ rfl sound, StaticPlan.named_of_check named, reads,
    recorded_ofTables, ⟨fun pointer member => ?_, fun cell member => ?_⟩, checked⟩
  · rcases List.mem_append.mp (pointers member) with listed | listed
    · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp listed
      exact .inl ⟨entry, inside, rfl⟩
    · obtain ⟨unit, inside, rfl⟩ := List.mem_map.mp listed
      exact .inr ⟨unit, inside, rfl⟩
  · obtain ⟨unit, inside, same⟩ := List.mem_map.mp (cells member)
    exact ⟨unit, inside, same⟩

/-! ## The premise holds in the program -/

/-- **In the initial heap of the program the closed terms hold what it computes**, when none is a once
cell. -/
theorem computed_start {terms : ClosedTerms} {items : List Surface.ExternalItem}
    (reads : terms.plan.readsCheck items terms.statics = true) (none : terms.units = []) :
    terms.Computed items (terms.plan.value items terms.statics) terms.plan.state :=
  ⟨[], by simp [none], .start (StaticPlan.laidOut_state reads)⟩

/-- **The runs of the initializers one after another compute the closed terms**: after them the
closed terms of `units` hold what the program computes, when those of `done` did before them. The runs
are those of the claims after the initializers (`InitializersRun`), with the marks of each cold read.
No body has a `del`, and no other thread stores a value while they run (`alone`). -/
theorem ComputedBy.of_initializersRun {terms : ClosedTerms} {items : List Surface.ExternalItem}
    {value : Name → SourceValue} {units : List CellUnit} {start final : CertiLean.Runtime.State}
    (run : InitializersRun value units start final)
    (alone : ∀ unit ∈ units, ∀ found, ¬ unit.externs.gives.Stores found) :
    ∀ {done : List CellUnit}, terms.ComputedBy items value done start → start.HeapBelowNext →
      (∀ unit ∈ units, unit ∈ terms.units) →
        (∀ unit ∈ units, DelFree unit.code ∧ ∀ declaration ∈ unit.calls, ∀ body,
          declaration.value = .code body → DelFree body) →
          ∀ {ready : List Name}, orderedCheck ready units = true →
            (∀ name ∈ ready, (∃ entry ∈ terms.statics, entry.1 = name) ∨
              ∃ earlier ∈ done, earlier.cell.1 = name) →
              terms.ComputedBy items value (units.reverse ++ done) final := by
  induction run with
  | nil => exact fun before _ _ _ _ _ _ => before
  | @cons unit later state last marked final source mark _ ih =>
      intro done before bounded listed free ready ordered ran
      obtain ⟨reads, ordered⟩ := Bool.and_eq_true_iff.mp ordered
      have keeps := (((((Source.Model.prims_keepsUncounted.withSmallTags unit.smallTags).withTablesIf
        unit.externs).withWarmCells (Closing.tablesStored unit.pointers unit.cells value))
          ).withPartialApply (GlobalInfo.ofDecls unit.calls)).closedCall
            (free unit List.mem_cons_self).2
      have after : last.HeapBelowNext :=
        (Exec.keepsUncounted keeps source (free unit List.mem_cons_self).1 JoinEnv.empty_delFree
          bounded).1.1
      have next := (before.run (listed unit List.mem_cons_self)
        (fun name member => ran name (List.contains_iff_mem.mp (List.all_eq_true.mp reads name member)))
        bounded (globals := GlobalInfo.ofDecls unit.calls)
        (fun found stores => absurd stores (alone unit List.mem_cons_self found)) source).keep
          (mark.sameContents _)
      rw [List.reverse_cons, List.append_assoc]
      refine ih (fun other member => alone other (List.mem_cons_of_mem _ member)) next
        (mark.heapBelowNext after)
        (fun other member => listed other (List.mem_cons_of_mem _ member))
        (fun other member => free other (List.mem_cons_of_mem _ member)) ordered fun name member => ?_
      rcases List.mem_cons.mp member with rfl | member
      · exact .inr ⟨unit, List.mem_cons_self, rfl⟩
      · exact (ran name member).imp_right fun ⟨earlier, inside, same⟩ =>
          ⟨earlier, List.mem_cons_of_mem _ inside, same⟩

/-- **After the initializers ran one after another, the closed terms hold what the program
computes**, from a state where the static objects are as the C file lays them out, when no other thread stores a
value while they run (`alone`). So the callers of the claims after the initializers have the premise
`Computed`. -/
theorem Computed.of_initializersRun {terms : ClosedTerms} (checked : terms.check = true)
    {items : List Surface.ExternalItem} {value : Name → SourceValue}
    {start final : CertiLean.Runtime.State}
    (laidOut : terms.plan.LaidOut items terms.statics value start) (bounded : start.HeapBelowNext)
    (free : ∀ unit ∈ terms.units, DelFree unit.code ∧ ∀ declaration ∈ unit.calls, ∀ body,
      declaration.value = .code body → DelFree body)
    (alone : ∀ unit ∈ terms.units, ∀ found, ¬ unit.externs.gives.Stores found)
    (run : InitializersRun value terms.units start final) : terms.Computed items value final :=
  ⟨terms.units.reverse ++ [], by simp,
    ComputedBy.of_initializersRun run alone (.start laidOut) bounded (fun _ member => member) free
      (Bool.and_eq_true_iff.mp checked).2 fun _ member =>
        have ⟨entry, listed, same⟩ := List.mem_map.mp member
        .inl ⟨entry, listed, same⟩⟩

end ClosedTerms

namespace RouteFunction

/-! ## The claim -/

/-- **The claim of `f` over every closed world of `program` that has the functions `needs`, with the
closed terms of `f` as the program computes them**, over the base runtimes `base` and at the tie `more`
(`RefinesBesideOf`). It is beside the functions that the module of `f` partially applies and the
functions `terms.held`. The callers are those with two properties:

* every closure that the arguments, the closed terms of the functions of the world and the values that other
  threads store reach is one of a function of the world or of these functions;
* the closed terms of `f` hold what the program computes (`ClosedTerms.Computed`), from the static
  objects of the C file with the items `items`. -/
def RefinesOverEveryCallerOf (f : RouteFunction) (terms : ClosedTerms)
    (items : List Surface.ExternalItem) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (more : RouteConfig) (needs : List Name := []) : Prop :=
  f.RefinesBesideOf (modulePaps f.P ++ terms.held) program base more (needs := needs)
    fun w arguments state =>
      (state.ClosuresOf (fun value => value ∈ arguments ∨ f.externs.gives.Stores value ∨
          ∃ g, w.functions g ∧ g.Finds value)
        fun name => w.Names name ∨ name ∈ modulePaps f.P ++ terms.held) ∧
        terms.Computed items f.value state

/-- **The claim of `f` over every closed world, with the closed terms of `f` as the program computes
them**: the data `terms` are those of the C file of `input` (`ClosedTerms.Of`), and in every program
that contains this file up to local names and has an initial memory, over all base runtimes with the
layers of the route and at every tie with the switches `need`, `f` refines from all callers of
`RefinesOverEveryCallerOf`, over every closed world that has the functions `needs`, by default none.
It is the claim of the C function of `f` under all local names `names` that are not names of
definitions of the program. -/
structure RefinesOverEveryCaller (f : RouteFunction) (terms : ClosedTerms) (input : Closing.Input)
    (need : RouteConfig) (needs : List Name := []) : Prop where
  data : terms.Of input f
  everywhere :
    ∀ program : CheckedProgram, program.input.ContainsUpToLocals input.whole →
      (∃ memory, Global.initialMemory program.input = some memory) →
        ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base f.externs f.contracts →
          ∀ more : RouteConfig, more.Extends need →
            ∀ names : Clight.Renaming, names.Fixes program.input →
              (f.renameLocals names).RefinesOverEveryCallerOf terms
                input.programCertificate.surfaceUnit.items program base more needs

/-- **A function has its claim over every closed world that has `needs`, with its closed terms as the
program computes them**, when its C file certifies the functions that its module partially applies and
those of the closures that its closed terms can hold (`ClosedTerms.held`), except those in `needs`. -/
theorem RefinesOverWorlds.everyCaller {f : RouteFunction} {input : Closing.Input}
    {need : RouteConfig} (refines : f.RefinesOverWorlds input.whole need) {terms : ClosedTerms}
    (of : terms.Of input f) {needs : List Name}
    (certifies : f.Certifies (modulePaps f.P ++ terms.held) input.whole need needs) :
    f.RefinesOverEveryCaller terms input need needs where
  data := of
  everywhere := fun _ contains starts _ runtime _ le _ fixed =>
    refines.beside certifies (fun _ applied => List.mem_append_left _ applied) contains starts
      runtime le fixed fun w arguments state caller => by
        obtain ⟨closures, computed⟩ := caller
        refine (closures.or ((computed.closuresOf of).mono (fun _ stored => stored)
          fun _ held => .inr (List.mem_append_right _ held))).mono ?_ fun _ named => named
        rintro value (listed | (stored | others) | world)
        · exact .inl (.inl listed)
        · exact .inr stored
        · exact .inl (.inr (.inl others))
        · exact .inl (.inr (.inr world))

/-- The claim in a program that contains the file, for the C function with the local names of the
file. -/
theorem RefinesOverEveryCaller.refines {f : RouteFunction} {terms : ClosedTerms}
    {input : Closing.Input} {need : RouteConfig} {needs : List Name}
    (claim : f.RefinesOverEveryCaller terms input need needs)
    {program : CheckedProgram} (contains : program.input.ContainsUpToLocals input.whole)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base f.externs f.contracts)
    {more : RouteConfig} (le : more.Extends need) :
    f.RefinesOverEveryCallerOf terms input.programCertificate.surfaceUnit.items program base more
      needs :=
  f.renameLocals_refl ▸
    claim.everywhere program contains starts base runtime more le .refl (.refl _)

end RouteFunction

end CertiLean.EndToEnd
