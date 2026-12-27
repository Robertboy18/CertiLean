/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.ClosedInit

/-!
# `lean_mark_persistent` ends on constructor values, and cold reads exist

The object cold claim (`OnceCellsCallRefines` under `ObjectInitRefines`) covers the source runs in
which a read of an empty once cell runs its initializer and then `lean_mark_persistent` of the
result (`ClosedConstantRead.initial`). This file shows that such a read exists after every run of
an initializer that satisfies `ObjectInitRefines`, for every program:

* `HoldsUpToCounts heap state`: the heap of `state` holds every object of `heap`, each with some
  count; `HoldsUpToCounts.replace` keeps it when the loop marks an object of `heap`;
* `MarkPersistentRun.trans`: runs of the loop of `lean_mark_persistent` compose;
* `ConstructorReach.markRun`: on a value whose reach in `heap` is made of constructors, the loop
  pops the value off every worklist, from every state that holds `heap` up to counts, by induction
  on the reach (a marked object is popped unchanged, an unmarked one is marked and its object
  fields are popped in turn);
* `ConstructorReach.markPersistent`: so `MarkPersistent` of such a value has a run from the state;
* `ObjectInitRefines.coldRead`: every run of the initializer is the start of a cold read of the
  empty cell (`ClosedConstantRead` from `none`) that keeps the local variables;
* `MarkPersistentRun.keepsReach`: the loop keeps every value that reaches only constructors in the
  objects below the next address (`reachHeap`), since it changes only counts;
* `withOnceCells_cellsReach`: at the primitives `withOnceCells`, a cold read of an empty cell whose
  initializer keeps the locals, keeps such values and returns one, does the same: the premise
  `cellsReach` of `constructorsCheck_reach`;
* `constructorsCheck_reach_cold`: so a body that `constructorsCheck` accepts, whose calls without
  arguments read such empty cells, returns a value that reaches only constructors;
* `KeepsReach init`: the premise of both on the initializers; `constructorsCheck_keepsReach`: the
  runs of a body that `constructorsCheck` accepts satisfy it when its cells do, so cold reads
  nest; `ClosedInitRun.keepsReach`: the runs of a closed term built from constructors only do;
  `onceInitsAt_cold`: the premise of `withOnceCells_cellsReach` at one empty cell.
-/

@[expose] public section

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- The heap of `state` holds every object of `heap` at its address, each with some count. -/
def HoldsUpToCounts (heap : CertiLean.Runtime.Heap) (state : CertiLean.Runtime.State) : Prop :=
  ∀ address object, heap address = some object →
    ∃ references, state.heap address = some (object.withReferences references)

/-- Marking an object of `heap` uncounted keeps `HoldsUpToCounts heap`. -/
theorem HoldsUpToCounts.replace {heap : CertiLean.Runtime.Heap}
    {state : CertiLean.Runtime.State} (holds : HoldsUpToCounts heap state)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (lookup : heap address = some object) (references references' : CertiLean.Runtime.RefCount) :
    HoldsUpToCounts heap
      (state.replaceObject address
        ((object.withReferences references).withReferences references')) := by
  intro other otherObject otherLookup
  by_cases same : other = address
  · subst same
    rw [lookup] at otherLookup
    cases otherLookup
    exact ⟨references', by
      simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert_self]⟩
  · obtain ⟨count, found⟩ := holds other otherObject otherLookup
    exact ⟨count, (CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans found⟩

/-- Runs of the loop of `lean_mark_persistent` compose. -/
theorem _root_.CertiLean.Runtime.MarkPersistentRun.trans
    {worklist worklist' worklist'' : List SourceValue}
    {state state' state'' : CertiLean.Runtime.State}
    (first : CertiLean.Runtime.MarkPersistentRun worklist state worklist' state')
    (second : CertiLean.Runtime.MarkPersistentRun worklist' state' worklist'' state'') :
    CertiLean.Runtime.MarkPersistentRun worklist state worklist'' state'' := by
  induction first with
  | refl => exact second
  | tail step _ ih => exact .tail step (ih second)

/-- **The loop of `lean_mark_persistent` ends on a value that reaches only constructors.** For a
value whose reach in `heap` is made of constructors (`ConstructorReach`), from every state whose
heap holds the objects of `heap` up to counts, the loop pops the value off every worklist
`value :: rest` down to `rest`, in a state whose heap still holds them up to counts. Every
program. -/
theorem ConstructorReach.markRun {heap : CertiLean.Runtime.Heap} {value : SourceValue}
    (reach : ConstructorReach heap value) :
    ∀ (state : CertiLean.Runtime.State) (rest : List SourceValue), HoldsUpToCounts heap state →
      ∃ marked, CertiLean.Runtime.MarkPersistentRun (value :: rest) state rest marked ∧
        HoldsUpToCounts heap marked := by
  induction reach with
  | tagged payload =>
      intro state rest holds
      exact ⟨state, .tail (.tagged _ _ _) (.refl _ _), holds⟩
  | @constructor address object objectFields usizeFields scalarBytes lookup payload _ fields =>
      intro state rest holds
      obtain ⟨references, found⟩ := holds address object lookup
      by_cases uncounted : (object.withReferences references).header.references = .uncounted
      · exact ⟨state, .tail (.persistent found uncounted) (.refl _ _), holds⟩
      · have pushed : (object.withReferences references).payload.persistentChildren? =
            some objectFields := by
          show object.payload.persistentChildren? = some objectFields
          rw [payload]
          rfl
        have children : ∀ (list : List SourceValue), (∀ field ∈ list, field ∈ objectFields) →
            ∀ state, HoldsUpToCounts heap state →
              ∃ marked, CertiLean.Runtime.MarkPersistentRun (list ++ rest) state rest marked ∧
                HoldsUpToCounts heap marked := by
          intro list
          induction list with
          | nil => intro _ state holds; exact ⟨state, .refl _ _, holds⟩
          | cons field list ih =>
              intro members state holds
              obtain ⟨middle, first, middleHolds⟩ :=
                fields field (members field (List.mem_cons_self ..)) state (list ++ rest) holds
              obtain ⟨marked, second, markedHolds⟩ :=
                ih (fun other member => members other (List.mem_cons_of_mem _ member)) middle
                  middleHolds
              exact ⟨marked, first.trans second, markedHolds⟩
        obtain ⟨marked, run, markedHolds⟩ :=
          children objectFields.reverse (fun field member => List.mem_reverse.mp member) _
            (holds.replace lookup references .uncounted)
        exact ⟨marked, .tail (.mark found uncounted pushed) run, markedHolds⟩

/-- `lean_mark_persistent` of a value whose reach in the heap is made of constructors ends: some
run of `MarkPersistent` exists from the state. Every program. -/
theorem ConstructorReach.markPersistent {state : CertiLean.Runtime.State} {value : SourceValue}
    (reach : ConstructorReach state.heap value) :
    ∃ marked, CertiLean.Runtime.MarkPersistent value state marked := by
  obtain ⟨marked, run, -⟩ := reach.markRun state []
    (fun address object found => ⟨object.header.references, by
      rw [found]
      cases object
      rfl⟩)
  exact ⟨marked, run⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

/-- **A cold read for every run of an initializer.** Under `ObjectInitRefines` (the premise of the
object cold claim on the initializer of a once cell), every source run of the initializer from
`state` to `initialized` with result `result` is the first part of a cold read of the empty cell
(`ClosedConstantRead` from `none`): its result reaches only constructors, so `lean_mark_persistent`
of it ends (`ConstructorReach.markPersistent`), and the read keeps the local variables. Every
program and initializer. -/
theorem ObjectInitRefines.coldRead {program : CheckedProgram} {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {type : Lean.Expr} (refines : ObjectInitRefines program initFunction initRun type)
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    (run : initRun state initialized result) :
    ∃ marked,
      CertiLean.Runtime.ClosedConstantRead initRun none state (some result) marked result ∧
        marked.locals = state.locals := by
  obtain ⟨-, sameLocals, -, -, reach⟩ := refines.2 run
  obtain ⟨marked, mark⟩ := reach.markPersistent
  exact ⟨marked, .initial run mark, mark.locals_eq.trans sameLocals⟩

/-- The runs of `init` keep the local variables, keep every value whose reach in the objects below
the next address (`reachHeap`) is made of constructors, and return such a value: the premise that
`constructorsCheck_reach` takes on the calls of its cells. -/
def KeepsReach
    (init : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) : Prop :=
  ∀ {before after : CertiLean.Runtime.State} {value : SourceValue},
    init before after value → after.locals = before.locals ∧
      (∀ kept, ConstructorReach (reachHeap before) kept →
        ConstructorReach (reachHeap after) kept) ∧
      ConstructorReach (reachHeap after) value

/-- **`lean_mark_persistent` keeps constructor values.** Every run of the loop of
`lean_mark_persistent` keeps every value whose reach in the objects below the next address
(`reachHeap`) is made of constructors: a step pops a word, pops an object unchanged, or sets the
count of one object of the heap (`reachHeap_replaceObject`). Every state and worklist. -/
theorem _root_.CertiLean.Runtime.MarkPersistentRun.keepsReach
    {worklist worklist' : List SourceValue} {state state' : CertiLean.Runtime.State}
    (run : CertiLean.Runtime.MarkPersistentRun worklist state worklist' state')
    {value : SourceValue} :
    ConstructorReach (reachHeap state) value → ConstructorReach (reachHeap state') value := by
  induction run with
  | refl => exact id
  | tail step _ ih =>
      cases step with
      | tagged => exact ih
      | persistent => exact ih
      | mark lookup => exact fun reach => ih (reachHeap_replaceObject lookup _ reach)

/-- **Cold reads keep and return constructor values.** At the primitives
`primitives.withOnceCells cells inits`, let every name of `names` have no stored value in `cells`
and an initializer in `inits` whose runs keep the local variables, keep every value that reaches
only constructors in the objects below the next address (`reachHeap`), and return such a value.
Then every call of such a name without arguments, the cold read of its cell (the initializer, then
`lean_mark_persistent` of the result), does the same (`MarkPersistentRun.keepsReach`). This is the
premise `cellsReach` of `constructorsCheck_reach` at those primitives. Every primitives, table and
initializer. -/
theorem withOnceCells_cellsReach {primitives : CertiLean.Runtime.Primitives}
    {cells : Lean.Name → Option SourceValue}
    {inits :
      Lean.Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {names : List Lean.Name}
    (cold : ∀ name ∈ names, cells name = none ∧ ∃ init, inits name = some init ∧
      KeepsReach init) :
    ∀ cell ∈ names, KeepsReach ((primitives.withOnceCells cells inits).call cell []) := by
  intro cell member before after value call
  obtain ⟨empty, init, initFound, initReach⟩ := cold cell member
  rw [CertiLean.Runtime.Primitives.withOnceCells_call_cold empty initFound] at call
  obtain ⟨-, read⟩ := call
  cases read with
  | initial run mark =>
      obtain ⟨sameLocals, keeps, reach⟩ := initReach run
      exact ⟨(CertiLean.Runtime.MarkPersistent.locals_eq mark).trans sameLocals,
        fun kept held => mark.keepsReach (keeps kept held), mark.keepsReach reach⟩

/-- **A body of constructors and cold reads returns a constructor value.** At the primitives
`primitives.withOnceCells cells inits` over primitives with the literal semantics and the boxes
(`BoxEvaluation`) of the 64-bit runtime, when every name of `names` is an empty cell whose initializer satisfies the premise of
`withOnceCells_cellsReach`, every run from every state of a body that
`constructorsCheck names []` accepts returns a value whose reach in the final heap is made of
constructors (`constructorsCheck_reach`). Every primitives, table, initializer and body. -/
theorem constructorsCheck_reach_cold {primitives : CertiLean.Runtime.Primitives}
    (literal :
      primitives.literal = CertiLean.Runtime.LiteralEvaluation
        CertiLean.RuntimeLimits.lean64)
    (box : primitives.box = CertiLean.Runtime.BoxEvaluation primitives.byteOrder)
    {cells : Lean.Name → Option SourceValue}
    {inits :
      Lean.Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {names : List Lean.Name}
    (cold : ∀ name ∈ names, cells name = none ∧ ∃ init, inits name = some init ∧
      KeepsReach init)
    {joins : JoinEnv} {state final : CertiLean.Runtime.State} {code : Code .impure}
    {result : SourceValue}
    (exec : Exec (CertiLean.Runtime.model (primitives.withOnceCells cells inits)) joins
      state code (.returned result final))
    (checked : constructorsCheck names [] code = true) :
    ConstructorReach final.heap result :=
  constructorsCheck_reach (primitives := primitives.withOnceCells cells inits) literal box
    (withOnceCells_cellsReach cold) exec checked
    (fun _ member => by cases member) rfl

/-- The premise of `withOnceCells_cellsReach` at the empty table and the one cell `cell` with the
initializer `init` (`onceInitsAt`) holds when `init` satisfies `KeepsReach`. Every cell and
initializer. -/
theorem onceInitsAt_cold {cell : Lean.Name}
    {init : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    (keeps : KeepsReach init) :
    ∀ name ∈ [cell], (fun _ => none : Lean.Name → Option SourceValue) name = none ∧
      ∃ found, onceInitsAt cell init name = some found ∧ KeepsReach found := by
  intro name member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨rfl, init, by simp [onceInitsAt], keeps⟩

/-- **Initializers built from constructors keep and return constructor values.** At every
primitives with the literal semantics and the boxes (`BoxEvaluation`) of the 64-bit runtime whose
calls without arguments of each
name of `cells` satisfy `KeepsReach`, the source runs of a body that `constructorsCheck cells []`
accepts, entered in the empty frame (`Source.Model.enter`) and left with the caller's locals
(`Source.Model.leave`), satisfy `KeepsReach` (`constructorsCheck_keeps`). So an initializer that
reads earlier cells satisfies the premise of `withOnceCells_cellsReach` when they do. Every
primitives and body. -/
theorem constructorsCheck_keepsReach {primitives : CertiLean.Runtime.Primitives}
    (literal :
      primitives.literal = CertiLean.Runtime.LiteralEvaluation
        CertiLean.RuntimeLimits.lean64)
    (box : primitives.box = CertiLean.Runtime.BoxEvaluation primitives.byteOrder)
    {cells : List Lean.Name} (cellsReach : ∀ cell ∈ cells, KeepsReach (primitives.call cell []))
    {code : Code .impure} (checked : constructorsCheck cells [] code = true) :
    KeepsReach fun state initialized result => ∃ bodyState,
      Exec (CertiLean.Runtime.model primitives) .empty (Source.Model.enter state) code
        (.returned result bodyState) ∧
      initialized = Source.Model.leave state bodyState := by
  intro before after value run
  obtain ⟨bodyState, exec, rfl⟩ := run
  obtain ⟨keeps, reach⟩ := constructorsCheck_keeps literal box cellsReach exec checked
    (fun _ member => by cases member) rfl
  exact ⟨rfl, keeps, reach⟩

/-- The source runs `ClosedInitRun declaration code` of a closed term whose body
`constructorsCheck [] []` accepts satisfy `KeepsReach`. Every closed term. -/
theorem ClosedInitRun.keepsReach {declaration : Decl .impure} {code : Code .impure}
    (checked : constructorsCheck [] [] code = true) :
    KeepsReach (ClosedInitRun declaration code) :=
  constructorsCheck_keepsReach rfl rfl (fun _ member => by cases member) checked

end CertiLean.EndToEnd
