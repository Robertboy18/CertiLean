/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureSharedReached
import CertiLean.Runtime.RefCount.KeptRelease

/-!
# A shared object held twice from the initial memory, then a constructor object and a closure

From the initial memory of the program of every closing input, the emitted `lean_alloc_ctor` of a
constructor with no object field (eight scalar bytes), the emitted `lean_alloc_closure` of a
function that the code map points to, two emitted `lean_inc` of the constructor object
(`ClosureSharedReached.exists_share`) and one non-final `lean_dec_ref` of it
(`ClosureSharedReached.exists_drop`) reach a memory with the constructor object held twice and the
closure once; a second constructor object allocated after that and a second closure placed after it
are held too (`ClosureSharedReached.construct`, `ClosureSharedReached.place`). An application of
the second closure to no argument that returns it, keeping the state and the memory
(`ClosureSharedReached.applied`), and a call that takes it and returns it the same way
(`ClosureSharedReached.calledReady`) hold it again; then the second closure, of count 1, is
freed by the emitted `lean_dec_ref` with its `lean_del_core` cascade
(`ClosureSharedReached.exists_free`). Then a call with no argument returns a scalar
(`ClosureSharedReached.called`, a returning call of the class). The scalar and the four roots
left are ready arguments of a call there (`ClosureSharedReached.argumentsReady`), every count has
room for `2 ^ 31 - 4` more increments (`ClosureSharedReached.countsFit`), and the caller
conditions of the closure claims hold (`ClosureSharedReached.ready`). Without closures in the
release cascade, a call of a relation whose calls keep counted frames is a returning call too
(`ClosureSharedReached.calledRun`, the fourth example), and when the call keeps the heap
single-threaded its count bound follows from the room it keeps (`ClosureSharedReached.calledSingle`,
the fifth example). The body runs of a declaration whose body returns its one parameter keep their
caller's counted frame at every room and in the model of every primitives (the sixth example): the
premise `calls` of `ClosureSharedReached.exists_returnRun` at that body; they keep single-threaded
heaps too (`RunCallTarget.bodyRuns_singleThreaded`, the seventh example), so the count bound
premise of `ClosureSharedReached.exists_returnRun` holds at that body
(`ClosureSharedReached.runBounded`, the eighth example; its law holds within a count budget at a
body with an increment, the ninth example; an allocation keeps the count bound, the tenth, and so
do field and tag sets, the eleventh, and scalar sets, the twelfth; the bounds of two branches meet
at the larger, the thirteenth; a local write and a sharing test keep it, the fourteenth). A source
reset of an object held twice is the shared reset, which drops one name
(`ClosureSharedReached.exists_reset`, the fifteenth example),
and a source reuse of a scalar token allocates a fresh object (`ClosureSharedReached.exists_reuse`,
the sixteenth example). Every body run of the closed source model of every program, with closure
applications that have budgets, has a count budget, which gives the count bound premise of
`ClosureSharedReached.exists_returnRun` (`HeapBudget.ofCall`, `Primitives.Budgeted.closeCallsAt`,
`Source.Model.prims_budgeted`, `HeapBudget.bounded`, the seventeenth example); the matched
applications of the closed calls have budgets (`MatchedApplyClosure.heapBudget`, the eighteenth);
a string literal and a partial application keep the count bound 1 (the nineteenth and the
twentieth). With released closures, the body runs of a declaration whose body returns its one
parameter keep worklists ready in the model of every primitives (the last example): the premise
`calls` of `ClosureSharedReached.exists_returnReady` at that body. The first example is for every closing
input whose runtime header meets the premises of the cascade, and every code map, function and
projection identifiers. The initial memory of the program of every closing input is itself a
memory of the class with no roots (`ClosureSharedInitial.of_found`).
-/

namespace CertiLeanTest.Closure.ClosureSharedReached

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- A constructor with no object field and eight scalar bytes. -/
def scalarPair : Lean.Compiler.LCNF.CtorInfo :=
  { name := `scalarPair, cidx := 0, size := 0, usize := 0, ssize := 8 }

/-- The constructor object, the closure, two increments and one decrement of the constructor
object, then a second constructor object and a second closure, the free of that closure, and a
call with no argument that returns a scalar. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtime : Runtime.Interface)
    {ids : CtorReleaseHeaderClight.Identifiers} (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        ids.projection.objectPointerType)
    (objectLayout :
      input.program.composites ids.projection.objectComposite = some ids.projection.objectLayout)
    (namesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        input.program.input.definitions)
    (decRefColdMember :
      (ids.decRefCold,
          .function (CtorReleaseHeaderClight.decRefColdFundef LP64ClightContext.context ids)) ∈
        input.program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter) :
    ∃ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
      (fresh shared other : CertiLean.Runtime.Address),
      ClosureSharedReached projectionIds input.program code true 2 allocation state memory
          [.tagged 0, .heap fresh, .heap shared, .heap other, .heap shared] ∧
        CertiLean.Runtime.ArgumentsReady
          [.tagged 0, .heap fresh, .heap shared, .heap other, .heap shared] state true ∧
        CountsFit (2 ^ 31 - 4) state ∧
        ClosureCallerReady projectionIds code allocation state memory := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, constructed⟩ :=
    (ClosureRootsReached.reached (closures := true)
      (ClosureEntryReached.initial (code := code) initialized world))
    |>.exists_construct (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨_, placed⟩ := constructed.exists_place (arity := 1) (fixedArgs := [])
    (targets := []) rfl (by decide) (by decide) codePointer rfl
    (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨object, lookup, -⟩ :=
    placed.releaseReady _ (.root (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have one : (1 : USize).toNat = 1 := USize.toNat_one
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  obtain ⟨_, once⟩ :=
    (ClosureSharedReached.roots (projectionIds := projectionIds) placed).exists_share false
      (.root (List.mem_cons_of_mem _ (List.mem_singleton_self _))) lookup small
  rw [one] at once
  obtain ⟨_, twice⟩ := once.exists_share false (.root (List.mem_cons_self ..))
    (CertiLean.Runtime.Heap.insert_self _ _ _) small
  rw [one] at twice
  obtain ⟨sharedState, memory, shared⟩ := twice.exists_drop (by decide) (by simp)
  obtain ⟨allocatedMemory, allocated⟩ :=
    ConstructorAllocationMemory.exists_transition memory scalarPair.cidx scalarPair.size
      scalarPair.usize scalarPair.ssize
  have built := ClosureSharedReached.construct (info := scalarPair) (fields := []) (targets := [])
    shared (by unfold CertiLean.CtorReady; decide) rfl rfl (fun _ _ _ none => by simp at none)
    (by simp [CertiLean.Runtime.allObjectValues]) allocated
  obtain ⟨closureMemory, placing⟩ := exists_closureAllocationMemory
    (storeObjectFields memory.nextBlock 0 [] allocatedMemory) (code function) 1 0
  obtain ⟨_, set⟩ := exists_closureSetMemory
    (storeObjectFields memory.nextBlock 0 [] allocatedMemory).nextBlock 0 [] closureMemory
    fun _ inside => by simp at inside
  have last := ClosureSharedReached.place (fixedArgs := []) (targets := []) built rfl (by decide)
    (by decide) codePointer rfl (fun _ _ _ none => by simp at none)
    (by simp [CertiLean.Runtime.allObjectValues]) placing set
  have applied := ClosureSharedReached.applied (extra := 0) (values := [])
    (applyClosure := fun closure values state finalState result =>
      finalState = state ∧ result = closure ∧ values = [])
    (fun _ _ _ _ _ application _ ready => by obtain ⟨rfl, rfl, rfl⟩ := application; exact ready)
    last ⟨rfl, rfl, rfl⟩ id
    (BlockAllocation.Extends.refl _) last.ready
  have kept := ClosureSharedReached.calledReady (extra := 0) (arguments := [.heap _]) (rest := _)
    (call := fun _ arguments state returnState result =>
      returnState = state ∧ arguments = [result])
    (fun _ _ _ _ _ called _ _ _ ready => by obtain ⟨rfl, rfl⟩ := called; exact ready)
    (function := function) applied ⟨rfl, rfl⟩ id (BlockAllocation.Extends.refl _) applied.ready
  have lookup :
      ((sharedState.allocateConstructor scalarPair []).1.allocateClosure function 1 []).1.heap
          (sharedState.allocateConstructor scalarPair []).1.next =
        some (CertiLean.Runtime.HeapObject.initialClosure function 1 []) :=
    CertiLean.Runtime.Heap.insert_self _ _ _
  obtain ⟨_, release⟩ := CertiLean.Runtime.SynchronousRelease.exists_of_keptFields lookup
    .singleThreaded rfl (fun _ member => by simp at member)
    (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨_, freed⟩ := kept.exists_free runtime includes pointerType objectLayout namesNodup
    getRcMember decRefColdMember secondDistinct callDistinct getRcDistinct decRefColdDistinct
    (by decide) lookup rfl release
  have called := ClosureSharedReached.called (arguments := []) (word := 0) freed (.refl _ _)
    (BlockAllocation.Extends.refl _) freed.ready
  exact ⟨_, _, _, _, _, _, called, called.argumentsReady (by decide), called.countsFit (by decide),
    called.ready⟩

/-- The initial memory of the program of every closing input is a memory of the shared closure
class with no roots (`ClosureSharedInitial.of_found` at `Closing.Input.emptyInitialWorld`), for
every projection identifiers and code map, with or without closures in the release cascade: the
premise `found` of `ModuleEntryClosureOwnedReachedRefines.sharedInitialRefines` and
`ModuleEntryClosureSpinesReachedRefines.sharedInitialRefines` holds for every closing input. -/
example (input : Closing.Input) (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) (closures : Bool) :
    ClosureSharedInitial projectionIds input.program code closures :=
  .of_found input.emptyInitialWorld projectionIds code closures

/-- A constructor with one object field and no scalar. -/
def boxed : Lean.Compiler.LCNF.CtorInfo :=
  { name := `boxed, cidx := 0, size := 1, usize := 0, ssize := 0 }

/-- A constructor object with no object field, then a constructor object whose one object field is
the first object, from the initial memory; the projection of that field from the second object and
its increment (`ClosureSharedReached.exists_project`) hold the field as a root beside its holder;
a call that takes the field and returns it, keeping the state and the memory, is a returning call
of the class (`ClosureSharedReached.returned`, an object result), and the field and its holder are
ready arguments of a call there. For every closing input, code map and projection identifiers,
with or without closures in the release cascade. -/
example (input : Closing.Input) (code : Name → Value)
    (projectionIds : ProjectionHeaderClight.Identifiers) (closures : Bool) :
    ∃ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
      (field holder : CertiLean.Runtime.Address),
      ClosureSharedReached projectionIds input.program code closures 1 allocation state memory
          [.heap field, .heap holder] ∧
        CertiLean.Runtime.ArgumentsReady [.heap field, .heap holder] state closures := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  have entry := ClosureEntryReached.initial (code := code) initialized world
  obtain ⟨_, first⟩ :=
    (ClosureRootsReached.reached (closures := closures) entry).exists_construct
      (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  have below : (GroundStatics.initialSourceOf allocation.sourceNext objects).next <
      allocation.extend.sourceNext := by
    rw [entry.next_eq]
    simp [BlockAllocation.extend]
  obtain ⟨_, second⟩ := first.exists_construct (info := boxed)
    (fields := [.heap (GroundStatics.initialSourceOf allocation.sourceNext objects).next])
    (rest := [])
    (targets := [.pointer (allocation.extend.embedding
      (GroundStatics.initialSourceOf allocation.sourceNext objects).next) Offset.zero])
    (by unfold CertiLean.CtorReady; decide) rfl rfl
    (fun index _ _ source target => by
      match index with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at source target
          subst source target
          exact EmbeddedValueRelation.heap_iff.mpr ⟨below, rfl⟩
      | _ + 1 => simp at source)
    (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject])
  have one : (1 : USize).toNat = 1 := USize.toNat_one
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  obtain ⟨_, -, _, projected⟩ :=
    (ClosureSharedReached.roots (projectionIds := projectionIds) second).exists_project false
      (by decide) (.root (List.mem_singleton_self _))
      (CertiLean.Runtime.State.allocateConstructor_lookup _ _ _) rfl
      (List.mem_singleton_self _) small
  rw [one] at projected
  have kept := ClosureSharedReached.returned (arguments := [.heap _]) (rest := [.heap _])
    (extra := 0) projected id id (BlockAllocation.Extends.refl _) projected.ready
  exact ⟨_, _, _, _, _, kept, kept.argumentsReady (by decide)⟩

/-- A constructor object with no object field from the initial memory, without closures in the
release cascade, and a call of a relation that returns its one argument and keeps the state: its
calls keep counted frames at the same room (`RunCallsKeep`), so the call is a returning call of the
class (`ClosureSharedReached.calledRun`), and the result is a ready argument there. For every
closing input, code map, function and projection identifiers. -/
example (input : Closing.Input) (code : Name → Value) (function : Name)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
      (object : CertiLean.Runtime.Address),
      ClosureSharedReached projectionIds input.program code false 0 allocation state memory
          [.heap object] ∧
        CertiLean.Runtime.ArgumentsReady [.heap object] state := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, first⟩ :=
    (ClosureRootsReached.reached (closures := false)
      (ClosureEntryReached.initial (code := code) initialized world)).exists_construct
      (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  have reached := ClosureSharedReached.roots (projectionIds := projectionIds) first
  have kept := reached.calledRun (arguments := [.heap _]) (rest := []) (extra := 0)
    (headroom := 0) (finalHeadroom := 0) (function := function)
    (call := fun _ arguments state returnState result =>
      returnState = state ∧ arguments = [result])
    (fun _ _ _ _ called => by
      obtain ⟨rfl, rfl⟩ := called
      exact ⟨rfl, fun _ counted fits => ⟨counted, fits⟩⟩)
    (by decide) ⟨rfl, rfl⟩ id (BlockAllocation.Extends.refl _) reached.ready
  exact ⟨_, _, _, _, kept, kept.argumentsReady (by decide)⟩

/-- The call of the previous example from the same memory, at the room `2 ^ 31 - 2` of the first
increment count: the call keeps the heap single-threaded, so the count bound at its return follows
from the room that its relation keeps, with no more increments
(`ClosureSharedReached.calledSingle`). For every closing input, code map, function and projection
identifiers. -/
example (input : Closing.Input) (code : Name → Value) (function : Name)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
      (object : CertiLean.Runtime.Address),
      ClosureSharedReached projectionIds input.program code false 0 allocation state memory
          [.heap object] ∧
        CertiLean.Runtime.ArgumentsReady [.heap object] state := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, first⟩ :=
    (ClosureRootsReached.reached (closures := false)
      (ClosureEntryReached.initial (code := code) initialized world)).exists_construct
      (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  have reached := ClosureSharedReached.roots (projectionIds := projectionIds) first
  have kept := reached.calledSingle (arguments := [.heap _]) (rest := []) (extra := 0)
    (headroom := 2 ^ 31 - 2) (finalHeadroom := 2 ^ 31 - 2) (function := function)
    (call := fun _ arguments state returnState result =>
      returnState = state ∧ arguments = [result])
    (fun _ _ _ _ called => by
      obtain ⟨rfl, rfl⟩ := called
      exact ⟨rfl, fun _ counted fits => ⟨counted, fits⟩⟩)
    (by decide) ⟨rfl, rfl⟩ id (by decide) (BlockAllocation.Extends.refl _) reached.ready
  exact ⟨_, _, _, _, kept, kept.argumentsReady (by decide)⟩

/-- The one parameter of `identity`. -/
def identityParam : Lean.Compiler.LCNF.Param .impure where
  fvarId := ⟨`input⟩
  binderName := `input
  type := default
  borrow := false

/-- A declaration whose body returns its one parameter. -/
def identity : Lean.Compiler.LCNF.Decl .impure where
  name := `identity
  levelParams := []
  type := default
  params := #[identityParam]
  value := .code (.return identityParam.fvarId)
  inlineAttr? := none

/-- The body runs of `identity` keep their caller's counted frame at every room
(`RunCallTarget.bodyRuns_keepsWith`): the premise `calls` of
`ClosureSharedReached.exists_returnRun` at this body. For every primitives, so also in the closed
model of every claim. -/
example (primitives : CertiLean.Runtime.Primitives) (headroom : Nat) :
    CertiLean.Runtime.RunCallsKeep
      (RunCallTarget.bodyRuns primitives identity (.return identityParam.fvarId)) identity.name
      headroom headroom :=
  RunCallTarget.bodyRuns_keepsWith
    (fun {entryState _ _ _} _ counted fits execution => by
      obtain ⟨value, read, returned⟩ := (CertiLean.Exec.return_iff _ _ _ _ _).1 execution
      have read : entryState.read identityParam.fvarId = some value := read
      cases returned
      refine ⟨?_, fits⟩
      simpa [identity, List.filterMap_cons, read] using counted)
    (by decide)

/-- The body runs of `identity` keep single-threaded heaps
(`RunCallTarget.bodyRuns_singleThreaded`: its body returns its parameter, so the body ends in its
entry state). For every primitives, call name, arguments and states. -/
example (primitives : CertiLean.Runtime.Primitives) {name : Name}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (called :
      RunCallTarget.bodyRuns primitives identity (.return identityParam.fvarId) name values state
        finalState result)
    (single : state.SingleThreadedHeap) : finalState.SingleThreadedHeap :=
  RunCallTarget.bodyRuns_singleThreaded
    (fun execution entrySingle => by
      obtain ⟨_, _, returned⟩ := (CertiLean.Exec.return_iff _ _ _ _ _).1 execution
      cases returned
      exact entrySingle)
    called single

/-- The count bound premise of `ClosureSharedReached.exists_returnRun` at the body of `identity`,
with no more increments (`ClosureSharedReached.runBounded` at room `2 ^ 31 - 2`, from the sixth
example and the count bound at the entry). For every primitives, projection identifiers, program,
code map, arguments and memory of the class without closures. -/
example (primitives : CertiLean.Runtime.Primitives)
    {projectionIds : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {arguments rest : List CertiLean.Runtime.Value}
    {entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound : CertiLean.bindParams (CertiLean.Runtime.model primitives) identity.params.toList
      arguments (CertiLean.Source.Model.enter state) = some entryState)
    (execution : CertiLean.Exec (CertiLean.Runtime.model primitives) .empty entryState
      (.return identityParam.fvarId) (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code false 0 allocation state memory
      (arguments ++ rest)) :
    HeapCountsAtMost (1 + 0) state →
      HeapCountsAtMost (1 + (0 + 0)) (CertiLean.Source.Model.leave state bodyState) :=
  reached.runBounded (headroom := 2 ^ 31 - 2) (finalHeadroom := 2 ^ 31 - 2)
    (RunCallTarget.bodyRuns_keepsWith
      (fun {entryState _ _ _} _ counted fits execution => by
        obtain ⟨value, read, returned⟩ := (CertiLean.Exec.return_iff _ _ _ _ _).1 execution
        have read : entryState.read identityParam.fvarId = some value := read
        cases returned
        refine ⟨?_, fits⟩
        simpa [identity, List.filterMap_cons, read] using counted)
      (by decide))
    (fun execution counts => by
      obtain ⟨_, _, returned⟩ := (CertiLean.Exec.return_iff _ _ _ _ _).1 execution
      cases returned
      exact counts.singleThreaded)
    bound execution (by decide) (by decide)

/-- The law of `ClosureSharedReached.runBounded` at a body with an increment: a body that
increments its parameter once and returns it ends in a single-threaded heap from every heap whose
counts are at most `bound`, when `bound + 1 < 2 ^ 31` (the incremented count does not saturate,
`HeapCountsAtMost.increment`). For every primitives and bound. -/
example (primitives : CertiLean.Runtime.Primitives) {bound : Nat} (room : bound + 1 < 2 ^ 31)
    {entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (execution : CertiLean.Exec (CertiLean.Runtime.model primitives) .empty entryState
      (.inc identityParam.fvarId 1 false false (.return identityParam.fvarId))
      (.returned result bodyState))
    (counts : HeapCountsAtMost bound entryState) : bodyState.SingleThreadedHeap := by
  obtain ⟨_, _, _, step, execution⟩ :=
    (CertiLean.Exec.increment_iff _ _ _ _ _ _ _ _ _).1 execution
  obtain ⟨_, _, returned⟩ := (CertiLean.Exec.return_iff _ _ _ _ _).1 execution
  cases returned
  exact (counts.increment room step).singleThreaded

/-- A constructor step keeps every count bound from 1 (`HeapCountsAtMost.constructorAllocation`,
through `HeapCountsAtMost.allocate` at the count 1 of a fresh constructor object). For every
state, fields and constructor that is not scalar. -/
example {bound : Nat} (state : CertiLean.Runtime.State) (info : Lean.Compiler.LCNF.CtorInfo)
    (fields : List CertiLean.Runtime.Value) (counts : HeapCountsAtMost bound state)
    (positive : 1 ≤ bound) (boxed : info.isScalar = false) :
    HeapCountsAtMost bound (state.allocateConstructor info fields).1 :=
  counts.constructorAllocation (info := info) (fields := fields)
    (result := (state.allocateConstructor info fields).2) positive (by
      simp only [CertiLean.Runtime.ConstructorAllocation, boxed, Bool.false_eq_true, ↓reduceIte]
      all_goals rfl)

/-- A field set and a tag set keep every count bound (`HeapCountsAtMost.replaceObject`: they keep
the header of the object). For every bound, state, field, value and tag. -/
example {bound index tag : Nat} {target value : CertiLean.Runtime.Value}
    {state set tagged : CertiLean.Runtime.State} (counts : HeapCountsAtMost bound state)
    (written : CertiLean.Runtime.ObjectSet target index value state set)
    (retagged : CertiLean.Runtime.SetTag target tag set tagged) :
    HeapCountsAtMost bound tagged := by
  cases written with
  | constructor held _ _ _ =>
      cases retagged with
      | constructor heldSet _ =>
          exact (counts.replaceObject held (by
            rw [CertiLean.Runtime.HeapObject.withObjectField_header])).replaceObject heldSet rfl

/-- A scalar set keeps every count bound (`HeapCountsAtMost.replaceObject`: the written bytes
leave the header of the object). For every byte order, bound, state, offset, scalar and type. -/
example {bound wordIndex offset : Nat} {order : CertiLean.Runtime.ByteOrder}
    {target value : CertiLean.Runtime.Value} {type : Lean.Expr}
    {state later : CertiLean.Runtime.State} (counts : HeapCountsAtMost bound state)
    (written : CertiLean.Runtime.ScalarSet order target wordIndex offset value type state later) :
    HeapCountsAtMost bound later := by
  cases written with
  | constructor held _ _ _ _ _ =>
      exact counts.replaceObject held (by
        unfold CertiLean.Runtime.HeapObject.withScalarBytes
        split <;> rfl)

/-- The count bounds of two branches meet at their largest (`HeapCountsAtMost.mono`). For every
bounds and state. -/
example {left right : Nat} {state : CertiLean.Runtime.State}
    (counts : HeapCountsAtMost left state ∨ HeapCountsAtMost right state) :
    HeapCountsAtMost (max left right) state :=
  counts.elim (·.mono (Nat.le_max_left _ _)) (·.mono (Nat.le_max_right _ _))

/-- A local write followed by a sharing test keeps every count bound (`HeapCountsAtMost.of_heap`).
For every bound, state, name, value and tested value. -/
example {bound : Nat} {state shared : CertiLean.Runtime.State} {name : Lean.FVarId}
    {value target result : CertiLean.Runtime.Value} (counts : HeapCountsAtMost bound state)
    (observed : CertiLean.Runtime.IsShared target (state.write name value) shared result) :
    HeapCountsAtMost bound shared :=
  counts.of_heap (by rw [observed.preservesState]; rfl) (by rw [observed.preservesState]; rfl)

/-- A constructor object with no object field from the initial memory, held twice after one
increment: a source reset of it takes the shared branch, returns the erased value and drops one
name (`ClosureSharedReached.exists_reset`), and the name left is a ready argument there. For every
closing input, code map and projection identifiers, with or without closures in the release
cascade. -/
example (input : Closing.Input) (code : Name → Value)
    (projectionIds : ProjectionHeaderClight.Identifiers) (closures : Bool) :
    ∃ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
      (object : CertiLean.Runtime.Address),
      ClosureSharedReached projectionIds input.program code closures 1 allocation state memory
          [.heap object] ∧
        CertiLean.Runtime.ArgumentsReady [.heap object] state closures := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, first⟩ :=
    (ClosureRootsReached.reached (closures := closures)
      (ClosureEntryReached.initial (code := code) initialized world)).exists_construct
      (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨object, lookup, -⟩ := first.releaseReady _ (.root (List.mem_singleton_self _))
  have one : (1 : USize).toNat = 1 := USize.toNat_one
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  obtain ⟨_, once⟩ :=
    (ClosureSharedReached.roots (projectionIds := projectionIds) first).exists_share false
      (.root (List.mem_singleton_self _)) lookup small
  rw [one] at once
  obtain ⟨_, references, found, single, above⟩ := once.above_of_twice (by decide) (by simp)
  obtain ⟨lower, rfl⟩ : ∃ lower, references = lower + 2 := ⟨references - 2, by omega⟩
  obtain ⟨-, _, dropped⟩ := once.exists_reset (fieldCount := 0) (by decide) (by simp)
    (.shared found (by rw [single]; rfl)
      (.tail (.nonfinal found (by rw [single]; rfl)) (.refl _ _)))
  exact ⟨_, _, _, _, dropped, dropped.argumentsReady (by decide)⟩

/-- A reuse of a scalar token from the initial memory allocates a constructor object with no
object field, held once (`ClosureSharedReached.exists_reuse`), and a ready argument there. For
every closing input, code map and projection identifiers, with or without closures in the release
cascade. -/
example (input : Closing.Input) (code : Name → Value)
    (projectionIds : ProjectionHeaderClight.Identifiers) (closures : Bool) :
    ∃ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
      (object : CertiLean.Runtime.Address),
      ClosureSharedReached projectionIds input.program code closures 0 allocation state memory
          [.heap object] ∧
        CertiLean.Runtime.ArgumentsReady [.heap object] state closures := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨same, _, reused⟩ :=
    (ClosureSharedReached.roots (projectionIds := projectionIds)
      (ClosureRootsReached.reached (closures := closures)
        (ClosureEntryReached.initial (code := code) initialized world))).exists_reuse
      (info := scalarPair) (fields := []) (rest := []) (targets := []) (payload := 0)
      (updateHeader := false) (by unfold CertiLean.CtorReady; decide) rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
      (.allocate rfl)
  rw [same] at reused
  exact ⟨_, _, _, _, reused, reused.argumentsReady (by decide)⟩

/-- The count bound premise `bounded` of `ClosureSharedReached.exists_returnRun`, in its model (the
closed source model of `program` with the closure applications `applyClosure`), after every number
of increments with room for the budget `extra` of the body run (`HeapBudget.ofCall` at
`Primitives.Budgeted.closeCallsAt` of `Source.Model.prims_budgeted.withApplyClosure`,
`HeapBudget.bounded`). For every closure application relation with budgets, arities, program,
declaration, body and run. -/
example {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (applied : ∀ {closure arguments state later result},
      applyClosure closure arguments state later result → ∃ spent, HeapBudget spent state later)
    (globals : CertiLean.GlobalInfo) (program : List (Lean.Compiler.LCNF.Decl .impure))
    {declaration : Lean.Compiler.LCNF.Decl .impure} {body : Lean.Compiler.LCNF.Code .impure}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound : CertiLean.bindParams (CertiLean.Runtime.model
        ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals program))
      declaration.params.toList arguments (CertiLean.Source.Model.enter state) = some entryState)
    (execution : CertiLean.Exec (CertiLean.Runtime.model
        ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals program))
      .empty entryState body (.returned result bodyState)) :
    ∃ extra, ∀ increments, 1 + (increments + extra) < 2 ^ 31 →
      HeapCountsAtMost (1 + increments) state →
        HeapCountsAtMost (1 + (increments + extra)) (CertiLean.Source.Model.leave state bodyState) :=
  have ⟨extra, budget⟩ := HeapBudget.ofCall
    ((CertiLean.Source.Model.prims_budgeted.withApplyClosure applied).closeCallsAt globals program)
    bound execution
  ⟨extra, fun _ room => budget.bounded room⟩

/-- The premise `applied` of the previous example at the matched applications of the calls of the
closed source model (`MatchedApplyClosure.heapBudget`, through
`saturatingApplyClosure.heapBudget`). For every arities and program. -/
example (globals : CertiLean.GlobalInfo) (program : List (Lean.Compiler.LCNF.Decl .impure))
    {closure : CertiLean.Runtime.Value} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : MatchedApplyClosure (CertiLean.Source.Model.prims.closeCallsAt globals program).call
      closure arguments state later result) :
    ∃ spent, HeapBudget spent state later :=
  MatchedApplyClosure.heapBudget
    (CertiLean.Source.Model.prims_budgeted.closeCallsAt globals program).call step

/-- A string literal allocates an object of count 1 and keeps the count bound 1
(`LiteralEvaluation.heapBudget`, budget 0). For every state with that bound. -/
example {state : CertiLean.Runtime.State} (counts : HeapCountsAtMost 1 state) :
    HeapCountsAtMost 1 (state.allocate (CertiLean.Runtime.HeapObject.initialString "a")).1 :=
  CertiLean.Runtime.LiteralEvaluation.heapBudget
    (limits := CertiLean.RuntimeLimits.lean64) .string 1 (Nat.le_refl 1) (by decide) counts

/-- A partial application of `identity` with no fixed argument, at the arities of the program
`[identity]`, allocates its closure and keeps the count bound 1 (`closurePartialApply.heapBudget`).
For every state with that bound. -/
example {state : CertiLean.Runtime.State} (counts : HeapCountsAtMost 1 state) :
    HeapCountsAtMost 1 (state.allocateClosure identity.name 1 []).1 :=
  CertiLean.Runtime.closurePartialApply.heapBudget
    (globals := CertiLean.GlobalInfo.ofDecls [identity]) (result := .heap state.next)
    (CertiLean.Runtime.closurePartialApply_iff.2
      ⟨1, rfl, by decide, by simp [CertiLean.Runtime.allObjectValues], rfl, rfl⟩)
    1 (Nat.le_refl 1) (by decide) counts

/-- The body of `identity` keeps worklists ready with released closures (`BodyKeepsReady`), with
an erased closure or none, at every primitives: it returns its one parameter
(`BodyKeepsReady.returned`). -/
theorem identity_keepsReady (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (identity.params.toList.map Lean.Compiler.LCNF.Param.fvarId)
      (.return identityParam.fvarId) :=
  BodyKeepsReady.returned identityParam.fvarId

/-- The body runs of `identity` keep worklists ready, with released closures and an erased
closure or none: an instance of `RunCallTarget.bodyRuns_keepsReadyWith` at `identity_keepsReady`.
For every primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    CallsKeepReady (RunCallTarget.bodyRuns primitives identity (.return identityParam.fvarId)) :=
  RunCallTarget.bodyRuns_keepsReadyWith (identity_keepsReady primitives) (by decide)

/-- In the closed model of the module `[identity]` over primitives whose calls keep worklists
ready, the body runs of `identity` keep worklists ready (`RunCallTarget.bodyRuns_keepsReadyClosed`,
through `Primitives.closeCallsAt_keepsReady`): the premise `calls` of
`ClosureSharedReached.exists_returnReady` at this module. For every such primitives and table of
arities. -/
example (primitives : CertiLean.Runtime.Primitives) (globals : CertiLean.GlobalInfo)
    (base : CallsKeepReady primitives.call) :
    CallsKeepReady (RunCallTarget.bodyRuns (primitives.closeCallsAt globals [identity]) identity
      (.return identityParam.fvarId)) :=
  RunCallTarget.bodyRuns_keepsReadyClosed base
    (fun _ _ declaration member body value => by
      rw [List.mem_singleton] at member
      subst member
      injection value with same
      subst same
      exact identity_keepsReady _)
    (fun declaration member => by
      rw [List.mem_singleton] at member
      subst member
      decide)
    (List.mem_singleton_self identity) rfl

end CertiLeanTest.Closure.ClosureSharedReached
