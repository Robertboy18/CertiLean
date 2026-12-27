/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ReachedScalars
public import CertiLean.EndToEnd.Closing.Closure.ReachedSteps

/-!
# Closure claims at owned arguments built from the initial memory

The closure-owned and spine claims at reached memories (`ModuleEntryClosureOwnedReachedRefines`,
`ModuleEntryClosureSpinesReachedRefines`) take `ArgumentsReady` on their kept arguments: the
caller owns them, with counts that cover every name of them in the arguments and in the heap.
This module proves that premise for every list of values built from the initial memory by
emitted allocations that consume the references they store:

* `ClosureRootsReached program code closures allocation state memory roots`: the world, source
  state and memory are reached from the initial memory by emitted closure placements and
  constructor objects (`ClosureRootsReached.entry` gives `ClosureEntryReached`), and `roots` are
  values held by the caller: scalars, and each allocated object, whose object fields or fixed
  arguments are taken from the roots of the step before; any part of the roots may be dropped;
* `ReleaseReady.allocateClosure`: `ReleaseReady` after the allocation of a closure whose fixed
  arguments leave the worklist (with `closures`), as `ReleaseReady.allocateConstructor` for a
  constructor;
* `ClosureRootsReached.argumentsReady`: the roots are `ArgumentsReady`, for every program and
  code map;
* `ClosureRootsReached.exists_construct`, `ClosureRootsReached.exists_place`: each step can be
  taken from every such memory;
* `ArgumentTree`, `ArgumentTree.layout`, `ArgumentTree.layoutAll`: argument values as trees of
  boxed scalars, constructor objects and closures, and their layout by those allocations, fields
  first, from left to right; `ArgumentTree.layoutAll_argumentsReady`: the layout of trees that fit
  (`ArgumentTree.Fits`) keeps `ArgumentsReady`, with the laid-out values in front, for every state;
* `InitialLayout program trees state values`: the layout starts at the source state of the initial
  world of the program's initial memory; `InitialLayout.argumentsReady`: its values are
  `ArgumentsReady` at its state, for every program and list of trees that fit;
* `State.ExtendsBelow`, `ArgumentTree.layoutAll_extends`, `ArgumentTree.layoutAll_field`: the
  layout keeps every address below the frontier it starts from, and the value at a position of a
  layout is the value of the layout of the tree there, kept by the later allocations;
  `ArgumentTree.Spine`, `ArgumentTree.Spine.layout`: a tree of boxed scalars below `2 ^ 32` and
  constructors whose fields at given positions are again such trees lays out to a spine value
  (`SpineConstructors`), for every state;
* `ParametersSpineTrees`, `ParametersSpineTrees.layout`, `InitialLayout.parametersSpines`: when
  the argument of each spine parameter is the value of such a tree of a layout, the arguments
  meet `ParametersSpines` at its state, for every start state (the initial one included), list of
  trees and spines;
* `ModuleEntryClosureOwnedRootsRefines`, `ModuleEntryClosureSpinesRootsRefines`: the claims at
  reached memories and, at every source run that meets the tag, sharing (and spine) and typing
  premises, the call from every reached memory when the kept arguments are roots
  (`ClosureRootsRun`), and the call from every memory reached with the source state of an initial
  layout when the kept arguments are its values (`ClosureReachedRun`), with no premise
  `ArgumentsReady` in either; the spine claim also that call with no premise `ParametersSpines`
  when the arguments of the spine parameters are spine trees of the layout
  (`ParametersSpineTrees`); `….rootsRefines` derive them from the claims at reached memories,
  for every program, function and body.

Increments are not steps: an argument that the caller passes while it still holds another name of
it is outside these roots. Like `ClosureEntryReached`, `ClosureRootsReached` is a restricted class
of construction histories (no increment, no call of other emitted code, every object with the
count 1), not every memory an execution reaches, so a claim that takes `ClosureRootsRun` states its
run under that restriction on the caller's memory and kept arguments.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- `ReleaseReady` after the allocation of a closure whose fixed arguments leave the worklist: the
fresh closure, of count 1, joins the worklist in their place, on a heap below its frontier whose
fields name only addresses below it, with fewer than `2 ^ 16` fixed arguments and closures in the
release cascade. -/
theorem ReleaseReady.allocateClosure {state : State} {worklist fixedArgs : List Value}
    {function : Lean.Name} {arity : Nat}
    (ready : ReleaseReady state (fixedArgs ++ worklist) true) (bounded : state.HeapBelowNext)
    (fields : state.FieldsBelowNext) (fit : fixedArgs.length < 2 ^ 16) :
    ReleaseReady (state.allocateClosure function arity fixedArgs).1
      (.heap state.next :: worklist) true := by
  have notNamed : ∀ {values : List Value},
      (∀ address, Value.heap address ∈ values → Value.heap address ∈ fixedArgs ++ worklist) →
        Value.heap state.next ∉ values := by
    intro values names named
    obtain ⟨object, lookup, _⟩ := ready state.next (.root (names _ named))
    exact Nat.lt_irrefl _ (bounded _ object lookup)
  have reachesOf :
      ∀ {target : Address},
        Reaches (state.allocateClosure function arity fixedArgs).1 (.heap state.next :: worklist)
            target →
          target = state.next ∨ Reaches state (fixedArgs ++ worklist) target := by
    intro target reaches
    induction reaches with
    | root member =>
      rcases List.mem_cons.mp member with same | inWorklist
      · exact .inl (Value.heap.inj same)
      · exact .inr (.root (List.mem_append_right _ inWorklist))
    | @field holder target holderObject _ _ _ _ holderLookup holderSingle holderPayload member
        reaches =>
      by_cases same : holder = state.next
      · subst same
        simp only [State.allocateClosure_lookup, Option.some.injEq] at holderLookup
        subst holderLookup
        simp [HeapObject.initialClosure] at holderPayload
      · have lookup : state.heap holder = some holderObject := by
          simpa [State.allocateClosure, State.allocate, Heap.insert, same] using holderLookup
        rcases reaches with equal | reached
        · exact absurd equal same
        · exact .inr (.field reached lookup holderSingle holderPayload member)
    | @closureField holder target holderObject _ _ _ _ holderLookup holderSingle holderPayload
        member reaches =>
      by_cases same : holder = state.next
      · subst same
        simp only [State.allocateClosure_lookup, Option.some.injEq] at holderLookup
        subst holderLookup
        simp only [HeapObject.initialClosure, Payload.closure.injEq] at holderPayload
        obtain ⟨-, -, same⟩ := holderPayload
        subst same
        exact .inr (.root (List.mem_append_left _ member))
      · have lookup : state.heap holder = some holderObject := by
          simpa [State.allocateClosure, State.allocate, Heap.insert, same] using holderLookup
        rcases reaches with equal | reached
        · exact absurd equal same
        · exact .inr (.closureField reached lookup holderSingle holderPayload member)
    | element _ _ _ held => cases held
  have refs : ∀ target,
      (state.allocateClosure function arity fixedArgs).1.heapRefs target =
        state.heapRefs target + fixedArgs.count (.heap target) :=
    fun target => State.heapRefs_allocate target
  intro target reaches
  rcases reachesOf reaches with rfl | reached
  · refine ⟨HeapObject.initialClosure function arity fixedArgs,
      State.allocateClosure_lookup ..,
      .inr (.inr ⟨1, rfl, .inr (.inl ⟨rfl, _, _, _, rfl, fit⟩), ?_⟩)⟩
    have inWorklist := List.count_eq_zero.mpr
      (notNamed (values := worklist) fun _ member => List.mem_append_right _ member)
    have inFields := List.count_eq_zero.mpr
      (notNamed (values := fixedArgs) fun _ member => List.mem_append_left _ member)
    have nothing := State.heapRefs_next fields
    rw [refs, List.count_cons_self]
    omega
  · obtain ⟨object, lookup, counted⟩ := ready target reached
    have different : target ≠ state.next := Nat.ne_of_lt (bounded _ _ lookup)
    refine ⟨object, by simp [State.allocateClosure, State.allocate, Heap.insert, different,
      lookup], counted.imp id <| Or.imp id fun ⟨references, single, cascades, bound⟩ =>
        ⟨references, single, cascades, ?_⟩⟩
    have once : (Value.heap state.next :: worklist).count (.heap target) =
        worklist.count (.heap target) := by
      simp [Ne.symm different]
    rw [List.count_append] at bound
    rw [refs, once]
    omega

/-- `ArgumentsReady` after the allocation of a constructor whose object fields leave the values:
the fresh object, of count 1, takes their place, and the heap stays single-threaded or saturated,
below its frontier, with fields below it. -/
theorem ArgumentsReady.allocateConstructor {closures : Bool} {state : State}
    {rest objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    (ready : ArgumentsReady (objectFields ++ rest) state closures) :
    ArgumentsReady (.heap state.next :: rest) (state.allocateConstructor info objectFields).1
      closures := by
  obtain ⟨release, below, single, fields⟩ := ready
  refine ⟨release.allocateConstructor below fields, fun address object lookup => ?_,
    fun address object lookup => ?_, fields.allocateConstructor fun address member => ?_⟩
  · show address < state.next + 1
    by_cases fresh : address = state.next
    · exact fresh ▸ Nat.lt_succ_self _
    · simp only [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ fresh]
        at lookup
      exact Nat.lt_succ_of_lt (below _ _ lookup)
  · by_cases fresh : address = state.next
    · subst fresh
      simp only [State.allocateConstructor_lookup, Option.some.injEq] at lookup
      subst lookup
      exact .inr ⟨1, rfl⟩
    · simp only [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ fresh]
        at lookup
      exact single _ _ lookup
  · obtain ⟨object, lookup, _⟩ := release address (.root (List.mem_append_left _ member))
    exact below _ _ lookup

/-- `ArgumentsReady` after the allocation of a closure, with closures in the release cascade,
whose fewer than `2 ^ 16` fixed arguments leave the values: the fresh closure, of count 1, takes
their place, and the heap stays single-threaded or saturated, below its frontier, with fields below
it. -/
theorem ArgumentsReady.allocateClosure {state : State} {rest fixedArgs : List Value}
    {function : Lean.Name} {arity : Nat} (ready : ArgumentsReady (fixedArgs ++ rest) state true)
    (fit : fixedArgs.length < 2 ^ 16) :
    ArgumentsReady (.heap state.next :: rest) (state.allocateClosure function arity fixedArgs).1
      true := by
  obtain ⟨release, below, single, fields⟩ := ready
  refine ⟨release.allocateClosure below fields fit, fun address object lookup => ?_,
    fun address object lookup => ?_,
    fields.allocate (object := HeapObject.initialClosure function arity fixedArgs)
      fun address named => ?_⟩
  · show address < state.next + 1
    by_cases fresh : address = state.next
    · exact fresh ▸ Nat.lt_succ_self _
    · simp only [State.allocateClosure, State.allocate, Heap.insert_other _ _ _ _ fresh]
        at lookup
      exact Nat.lt_succ_of_lt (below _ _ lookup)
  · by_cases fresh : address = state.next
    · subst fresh
      simp only [State.allocateClosure_lookup, Option.some.injEq] at lookup
      subst lookup
      exact .inr ⟨1, rfl⟩
    · simp only [State.allocateClosure, State.allocate, Heap.insert_other _ _ _ _ fresh]
        at lookup
      exact single _ _ lookup
  · obtain ⟨object, lookup, _⟩ :=
      release address (.root (List.mem_append_left _ (List.count_pos_iff.mp named)))
    exact below _ _ lookup

/--
`ArgumentTree`: an argument value as the caller builds it from emitted allocations alone, as a
tree: a boxed scalar (`tagged`), a constructor object of `info` whose object fields are trees
(`ctor`), or a closure of `function` at `arity` whose fixed arguments are trees (`closure`). A value
with a shared part, or with an object of another kind (a string, an array, a big number), is not
the value of a tree.
-/
inductive ArgumentTree where
  | tagged (value : Nat)
  | ctor (info : Lean.Compiler.LCNF.CtorInfo) (fields : List ArgumentTree)
  | closure (function : Lean.Name) (arity : Nat) (fixed : List ArgumentTree)

mutual

/-- `tree.layout state`: the source state after the allocations of the objects of `tree` from
`state`, fields and fixed arguments first, from left to right, and the value of `tree` there. -/
def ArgumentTree.layout (state : State) : ArgumentTree → State × Value
  | .tagged value => (state, .tagged value)
  | .ctor info fields =>
      (ArgumentTree.layoutAll state fields).1.allocateConstructor info
        (ArgumentTree.layoutAll state fields).2
  | .closure function arity fixed =>
      (ArgumentTree.layoutAll state fixed).1.allocateClosure function arity
        (ArgumentTree.layoutAll state fixed).2

/-- `ArgumentTree.layoutAll state trees`: the source state after the layout of `trees` from
`state`, from left to right, and their values there, in order. -/
def ArgumentTree.layoutAll (state : State) : List ArgumentTree → State × List Value
  | [] => (state, [])
  | tree :: trees =>
      ((ArgumentTree.layoutAll (tree.layout state).1 trees).1,
        (tree.layout state).2 :: (ArgumentTree.layoutAll (tree.layout state).1 trees).2)

end

/-- `tree.Fits closures`: every closure of `tree` has fewer than `2 ^ 16` fixed arguments and is
allowed only with closures in the release cascade (`closures = true`). -/
inductive ArgumentTree.Fits (closures : Bool) : ArgumentTree → Prop
  | tagged (value : Nat) : ArgumentTree.Fits closures (.tagged value)
  | ctor (info : Lean.Compiler.LCNF.CtorInfo) (fields : List ArgumentTree)
      (each : ∀ tree ∈ fields, ArgumentTree.Fits closures tree) :
      ArgumentTree.Fits closures (.ctor info fields)
  | closure (function : Lean.Name) (arity : Nat) (fixed : List ArgumentTree)
      (withClosures : closures = true) (fit : fixed.length < 2 ^ 16)
      (each : ∀ tree ∈ fixed, ArgumentTree.Fits closures tree) :
      ArgumentTree.Fits closures (.closure function arity fixed)

/-- The layout of trees gives one value per tree. -/
theorem ArgumentTree.layoutAll_length (state : State) (trees : List ArgumentTree) :
    (ArgumentTree.layoutAll state trees).2.length = trees.length := by
  induction trees generalizing state with
  | nil => rfl
  | cons tree trees ih =>
      simp only [ArgumentTree.layoutAll, List.length_cons, ih]

/-- The layout of trees keeps `ArgumentsReady`, with their values in front, when the layout of each
tree does. -/
theorem ArgumentTree.layoutAll_ready {closures : Bool} (trees : List ArgumentTree)
    (each : ∀ tree ∈ trees, ∀ (state : State) (rest : List Value),
      ArgumentsReady rest state closures →
        ArgumentsReady ((tree.layout state).2 :: rest) (tree.layout state).1 closures)
    (state : State) (rest : List Value) (ready : ArgumentsReady rest state closures) :
    ArgumentsReady ((ArgumentTree.layoutAll state trees).2 ++ rest)
      (ArgumentTree.layoutAll state trees).1 closures := by
  induction trees generalizing state rest with
  | nil => exact ready
  | cons tree trees ih =>
      have first := each tree List.mem_cons_self state rest ready
      have later := ih (fun tree member => each tree (List.mem_cons_of_mem _ member))
        (tree.layout state).1 _ first
      simp only [ArgumentTree.layoutAll]
      exact ⟨later.1.sub fun value => Nat.le_of_eq (List.perm_middle.count_eq value).symm, later.2⟩

/-- **Laid-out arguments are ready.** For every tree that fits and every values `rest` that are
`ArgumentsReady` at `state`, the value of the layout of the tree, in front of `rest`, is
`ArgumentsReady` at the state after the layout: each object it allocates has the count 1 and is
named once, by its holder or as the value. For every tree and state. -/
theorem ArgumentTree.layout_ready {closures : Bool} {tree : ArgumentTree}
    (fits : tree.Fits closures) (state : State) (rest : List Value)
    (ready : ArgumentsReady rest state closures) :
    ArgumentsReady ((tree.layout state).2 :: rest) (tree.layout state).1 closures := by
  induction fits generalizing state rest with
  | tagged value =>
      obtain ⟨release, below, single, fields⟩ := ready
      exact ⟨release.append_unnamed (extra := [.tagged value]) fun _ member => by simp at member,
        below, single, fields⟩
  | ctor info fields _ each =>
      simp only [ArgumentTree.layout]
      exact (ArgumentTree.layoutAll_ready fields each state rest ready).allocateConstructor
  | closure function arity fixed withClosures fit _ each =>
      subst withClosures
      simp only [ArgumentTree.layout]
      exact (ArgumentTree.layoutAll_ready fixed each state rest ready).allocateClosure
        (by rw [ArgumentTree.layoutAll_length]; exact fit)

/-- **Laid-out arguments are ready, all of them.** The values of the layout of trees that fit,
from a state where no value is `ArgumentsReady` (the empty list), are `ArgumentsReady` at the
state after the layout. For every list of trees and state. -/
theorem ArgumentTree.layoutAll_argumentsReady {closures : Bool} {trees : List ArgumentTree}
    (fits : ∀ tree ∈ trees, tree.Fits closures) {state : State}
    (ready : ArgumentsReady [] state closures) :
    ArgumentsReady (ArgumentTree.layoutAll state trees).2 (ArgumentTree.layoutAll state trees).1
      closures := by
  have all := ArgumentTree.layoutAll_ready trees
    (fun tree member => ArgumentTree.layout_ready (fits tree member)) state [] ready
  rwa [List.append_nil] at all

/-- An allocation sequence preserves the old addresses below its starting frontier. -/
def State.ExtendsBelow (after before : State) : Prop :=
  before.next ≤ after.next ∧ ∀ a, a < before.next → after.heap a = before.heap a

/-- Two successive sequences preserve every address below the first frontier. -/
theorem State.ExtendsBelow.trans {s t u : State} (h : t.ExtendsBelow s)
    (k : u.ExtendsBelow t) : u.ExtendsBelow s :=
  ⟨Nat.le_trans h.1 k.1, fun a ha =>
    (k.2 a (Nat.lt_of_lt_of_le ha h.1)).trans (h.2 a ha)⟩

/-- A single allocation writes only at the frontier. -/
theorem State.ExtendsBelow.allocate (s : State) (obj : HeapObject) :
    (s.allocate obj).1.ExtendsBelow s :=
  ⟨Nat.le_succ _, fun a ha => by simp [State.allocate, Heap.insert, Nat.ne_of_lt ha]⟩

mutual
/-- The allocation of a tree keeps all earlier allocations. -/
theorem ArgumentTree.layout_extends (s : State) (tree : ArgumentTree) :
    (tree.layout s).1.ExtendsBelow s := by
  cases tree with
  | tagged => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | ctor info fields =>
    exact (layoutAll_extends s fields).trans (.allocate _ _)
  | closure fn arity fixed =>
    exact (layoutAll_extends s fixed).trans (.allocate _ _)

/-- The same property for a list of fields. -/
theorem ArgumentTree.layoutAll_extends (s : State) (trees : List ArgumentTree) :
    (layoutAll s trees).1.ExtendsBelow s := by
  cases trees with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | cons tree trees =>
    exact (tree.layout_extends s).trans (layoutAll_extends _ trees)
end

/-- Locate the allocation of one field in a list. All later allocations start
above the frontier of that field. -/
theorem ArgumentTree.layoutAll_field
    (fields : List ArgumentTree) (s : State) {index : Nat} {v : Value}
    (read : (ArgumentTree.layoutAll s fields).2[index]? = some v) :
    ∃ field before, fields[index]? = some field ∧ (ArgumentTree.layout before field).2 = v ∧
      (ArgumentTree.layoutAll s fields).1.ExtendsBelow (ArgumentTree.layout before field).1 := by
  induction fields generalizing index s with
  | nil => simp [ArgumentTree.layoutAll] at read
  | cons x xs ih =>
    cases index with
    | zero => exact ⟨x, s, rfl, Option.some.inj read, ArgumentTree.layoutAll_extends _ _⟩
    | succ index => exact ih (x.layout s).1 (index := index) read

/-- A spine follows only the selected fields, stopping at a bounded tag
or a constructor with no such field. -/
inductive ArgumentTree.Spine (indices : List Nat) : ArgumentTree → Prop where
  | tagged (n : Nat) (fits : n < UInt32.size) : ArgumentTree.Spine indices (.tagged n)
  | ctor (info : Lean.Compiler.LCNF.CtorInfo) (fields : List ArgumentTree)
      (children : ∀ i ∈ indices, ∀ child, fields[i]? = some child →
        ArgumentTree.Spine indices child) :
      ArgumentTree.Spine indices (.ctor info fields)

open CertiLean.CompCert.V318.Concrete.Runtime (SpineConstructors) in
/-- A structural spine is a heap spine, even after allocating later siblings. -/
theorem ArgumentTree.Spine.layout {indices : List Nat} {tree : ArgumentTree}
    (h : tree.Spine indices) (s : State) {t : State} (later : t.ExtendsBelow (tree.layout s).1) :
    SpineConstructors indices t (tree.layout s).2 := by
  induction h generalizing s with
  | tagged n fits => exact .tagged n fits
  | ctor info fields _ ih =>
    let base := (ArgumentTree.layoutAll s fields).1
    let values := (ArgumentTree.layoutAll s fields).2
    refine .heap base.next (HeapObject.initialConstructor info values) ?_ values _ _ rfl ?_
    · rw [later.2 base.next (Nat.lt_succ_self _)]
      exact base.allocateConstructor_lookup _ _
    · intro i selected v atIndex
      obtain ⟨child, start, pos, rfl, rest⟩ := ArgumentTree.layoutAll_field fields s atIndex
      exact ih i selected child pos start (rest.trans ((State.ExtendsBelow.allocate _ _).trans later))

end CertiLean.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`ClosureRootsReached program code closures allocation state memory roots`: the world, the source
state and the memory are reached from the initial memory of `program` by emitted closure
placements and constructor objects, and the caller holds the values `roots`. A reached world,
state and memory (`ClosureEntryReached`) hold no roots (`reached`); a scalar can be held at any
point (`scalar`); any part of the roots can be dropped (`sub`, counted with multiplicity); the
emitted `lean_alloc_ctor` and the stores of its object fields (as in
`ClosureEntryReached.construct`) take the fields from the roots and hold the fresh object in their
place (`construct`); the emitted `lean_alloc_closure` and the stores of its fixed arguments (as in
`ClosureEntryReached.place`) do the same for a closure, when closures are in the release cascade
(`closures = true`, `place`).
-/
inductive ClosureRootsReached (program : CheckedProgram) (code : Name → Value) (closures : Bool) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → List CertiLean.Runtime.Value →
      Prop
  | reached {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}
      (reached : ClosureEntryReached program code allocation state memory) :
      ClosureRootsReached program code closures allocation state memory []
  | scalar {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State} {roots : List CertiLean.Runtime.Value}
      {value : CertiLean.Runtime.Value}
      (reached : ClosureRootsReached program code closures allocation state memory roots)
      (scalar : ∀ address, value ≠ .heap address) :
      ClosureRootsReached program code closures allocation state memory (value :: roots)
  | sub {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State} {roots fewerRoots : List CertiLean.Runtime.Value}
      (reached : ClosureRootsReached program code closures allocation state memory roots)
      (fewer : ∀ value, fewerRoots.count value ≤ roots.count value) :
      ClosureRootsReached program code closures allocation state memory fewerRoots
  | construct {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory : Memory.State} {info : Lean.Compiler.LCNF.CtorInfo}
      {fields rest : List SourceValue} {targets : List Value}
      (reached : ClosureRootsReached program code closures allocation state memory (fields ++ rest))
      (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
      (lengths : targets.length = fields.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fields)
      (allocated :
        ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize
          info.ssize) :
      ClosureRootsReached program code closures allocation.extend
        (state.allocateConstructor info fields).1
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory) (.heap state.next :: rest)
  | place {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory finalMemory : Memory.State} {function : Name} {arity : Nat}
      {fixedArgs rest : List SourceValue} {targets : List Value} {functionBlock : Block}
      {functionOffset : Offset}
      (reached :
        ClosureRootsReached program code closures allocation state memory (fixedArgs ++ rest))
      (withClosures : closures = true)
      (arityFit : arity < 2 ^ 16) (numFixedFit : fixedArgs.length < arity)
      (codePointer : code function = .pointer functionBlock functionOffset)
      (lengths : targets.length = fixedArgs.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fixedArgs)
      (allocated :
        closureAllocationMemory memory (code function) arity fixedArgs.length =
          some allocatedMemory)
      (set : closureSetMemory memory.nextBlock 0 targets allocatedMemory = some finalMemory) :
      ClosureRootsReached program code closures allocation.extend
        (state.allocateClosure function arity fixedArgs).1 finalMemory (.heap state.next :: rest)

section Roots

variable {program : CheckedProgram} {code : Name → Value} {closures : Bool}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
  {roots : List CertiLean.Runtime.Value}

/-- The roots are reached at every table of digits: the steps keep the table of the initial
world. -/
theorem ClosureRootsReached.withDigits
    (reached : ClosureRootsReached program code closures allocation state memory roots)
    (digits : DigitTable) :
    ClosureRootsReached program code closures (allocation.withDigits digits) state memory
      roots := by
  induction reached with
  | reached reached => exact .reached (reached.withDigits digits)
  | scalar _ scalar reached => exact .scalar reached scalar
  | sub _ fewer reached => exact .sub reached fewer
  | construct _ readiness arity lengths related objects allocated reached =>
      have step := ClosureRootsReached.construct reached readiness arity lengths related objects
        allocated
      exact step
  | place _ withClosures arityFit numFixedFit codePointer lengths related objects allocated set
      reached =>
      have step := ClosureRootsReached.place reached withClosures arityFit numFixedFit codePointer
        lengths related objects allocated set
      exact step

/-- **Roots are reached.** The world, source state and memory of every `ClosureRootsReached` are
reached by emitted closure placements and constructor objects (`ClosureEntryReached`), by the
same steps. For every program and code map. -/
theorem ClosureRootsReached.entry
    (reached : ClosureRootsReached program code closures allocation state memory roots) :
    ClosureEntryReached program code allocation state memory := by
  induction reached with
  | reached reached => exact reached
  | scalar _ _ entry => exact entry
  | sub _ _ entry => exact entry
  | construct _ readiness arity lengths related objects allocated entry =>
      exact .construct entry readiness arity lengths related objects allocated
  | place _ _ arityFit numFixedFit codePointer lengths related objects allocated set entry =>
      exact .place entry arityFit numFixedFit codePointer lengths related objects allocated set

/-- **Roots are ready to release.** The roots of every `ClosureRootsReached` form a
`ReleaseReady` worklist of its source state: the counts of the objects they reach cover every name
of them in the roots and in the heap. By induction, with `ReleaseReady.allocateConstructor` and
`ReleaseReady.allocateClosure` at the allocations. For every program and code map. -/
theorem ClosureRootsReached.releaseReady
    (reached : ClosureRootsReached program code closures allocation state memory roots) :
    CertiLean.Runtime.ReleaseReady state roots closures := by
  induction reached with
  | reached reached =>
      exact (reached.argumentsReady_of_scalars (arguments := []) fun _ member => nomatch member).1
  | scalar _ scalar ready =>
      exact ready.append_unnamed (extra := [_])
        fun address member => scalar address (List.mem_singleton.mp member).symm
  | sub _ fewer ready => exact ready.sub fewer
  | construct prior _ _ _ _ _ _ ready =>
      have entry := prior.entry
      exact ready.allocateConstructor entry.singleThreaded_below.2 entry.fieldsBelowNext
  | place prior withClosures arityFit numFixedFit _ _ _ _ _ _ ready =>
      subst withClosures
      have entry := prior.entry
      exact ready.allocateClosure entry.singleThreaded_below.2 entry.fieldsBelowNext
        (Nat.lt_trans numFixedFit arityFit)

/-- **Roots are ready arguments.** The roots of every `ClosureRootsReached` meet `ArgumentsReady`
at its source state: `ClosureRootsReached.releaseReady`, and the heap of a reached state is
single-threaded, below its frontier, with fields below it
(`ClosureEntryReached.singleThreaded_below`, `ClosureEntryReached.fieldsBelowNext`). For every
program and code map. -/
theorem ClosureRootsReached.argumentsReady
    (reached : ClosureRootsReached program code closures allocation state memory roots) :
    CertiLean.Runtime.ArgumentsReady roots state closures :=
  ⟨reached.releaseReady, reached.entry.singleThreaded_below.2,
    reached.entry.singleThreaded_below.1.singleOrStuck, reached.entry.fieldsBelowNext⟩

/-- **A constructor object can be allocated from every roots.** From every `ClosureRootsReached`
with the object fields at the front of the roots, the memory of the emitted `lean_alloc_ctor` and
of the stores of its fields is reached with the fresh object in their place
(`ClosureRootsReached.construct`), since `lean_alloc_ctor` succeeds from every memory. For every
program and code map. -/
theorem ClosureRootsReached.exists_construct {info : Lean.Compiler.LCNF.CtorInfo}
    {fields rest : List SourceValue} {targets : List Value}
    (reached : ClosureRootsReached program code closures allocation state memory (fields ++ rest))
    (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
    (lengths : targets.length = fields.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fields) :
    ∃ finalMemory, ClosureRootsReached program code closures allocation.extend
      (state.allocateConstructor info fields).1 finalMemory (.heap state.next :: rest) := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    ConstructorAllocationMemory.exists_transition memory info.cidx info.size info.usize info.ssize
  exact ⟨_, .construct reached readiness arity lengths related objects allocated⟩

/-- **A closure can be placed from every roots.** From every `ClosureRootsReached` with closures
in the release cascade and the fixed arguments at the front of the roots, the memory of the
emitted `lean_alloc_closure(code function, arity, n)` and of the stores of the fixed arguments is
reached with the fresh closure in their place (`ClosureRootsReached.place`), for a function that
`code` points to and an arity below `2 ^ 16` above `n`. For every program and code map. -/
theorem ClosureRootsReached.exists_place {function : Name} {arity : Nat}
    {fixedArgs rest : List SourceValue} {targets : List Value} {functionBlock : Block}
    {functionOffset : Offset}
    (reached :
      ClosureRootsReached program code closures allocation state memory (fixedArgs ++ rest))
    (withClosures : closures = true) (arityFit : arity < 2 ^ 16)
    (numFixedFit : fixedArgs.length < arity)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ∃ finalMemory, ClosureRootsReached program code closures allocation.extend
      (state.allocateClosure function arity fixedArgs).1 finalMemory
        (.heap state.next :: rest) := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    exists_closureAllocationMemory memory (code function) arity fixedArgs.length
  obtain ⟨finalMemory, set⟩ := exists_closureSetMemory memory.nextBlock 0 targets allocatedMemory
    fun position inside => by
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (by omega)
  exact ⟨finalMemory, .place reached withClosures arityFit numFixedFit codePointer lengths related
    objects allocated set⟩

/--
`InitialLayout program trees state values`: `state` and `values` are the layout of the argument
trees `trees` (`CertiLean.Runtime.ArgumentTree.layoutAll`) from the source state of the initial
world of no statics at the initial memory of `program` (`Global.initialMemory`): the arguments as
the caller builds them by emitted allocations from the program's initial memory.
-/
def InitialLayout (program : CheckedProgram) (trees : List CertiLean.Runtime.ArgumentTree)
    (state : CertiLean.Runtime.State) (values : List CertiLean.Runtime.Value) : Prop :=
  ∃ (memory : Memory.State) (address : Name → SourceAddress) (allocation : BlockAllocation)
    (objects : SourceAddress → CertiLean.Runtime.HeapObject),
    Global.initialMemory program.input = some memory ∧
      GroundValueInitialWorld program [] [] [] memory address allocation objects ∧
      CertiLean.Runtime.ArgumentTree.layoutAll
          (GroundStatics.initialSourceOf allocation.sourceNext objects) trees = (state, values)

/-- **Arguments laid out from the initial memory are ready.** The values of the layout of argument
trees that fit, from the initial memory of `program` (`InitialLayout`), are `ArgumentsReady` at the
state after the layout: the initial source state has no object
(`ClosureEntryReached.argumentsReady_of_scalars` of `ClosureEntryReached.initial`) and each
allocation of the layout keeps the values ready (`ArgumentTree.layoutAll_argumentsReady`). For
every program, list of trees and code map. -/
theorem InitialLayout.argumentsReady {program : CheckedProgram}
    {trees : List CertiLean.Runtime.ArgumentTree} {state : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value} {closures : Bool}
    (layout : InitialLayout program trees state values)
    (fits : ∀ tree ∈ trees, tree.Fits closures) :
    CertiLean.Runtime.ArgumentsReady values state closures := by
  obtain ⟨memory, address, allocation, objects, initialized, world, laid⟩ := layout
  have ready := CertiLean.Runtime.ArgumentTree.layoutAll_argumentsReady fits
    ((ClosureEntryReached.initial (code := fun _ => .undefined) initialized world)
      |>.argumentsReady_of_scalars (arguments := []) (closures := closures)
        fun _ member => nomatch member)
  rw [laid] at ready
  exact ready

/-- `ParametersSpineTrees spines trees values parameters arguments`: the argument of each parameter
with a spine in `spines` is the value at some position of `values`, the values of the layout of
`trees`, whose tree at that position is a spine tree at the positions of that spine
(`CertiLean.Runtime.ArgumentTree.Spine`): the caller builds it as a boxed scalar below `2 ^ 32` or
a constructor object whose fields at those positions, where it has them, are again built so. -/
def ParametersSpineTrees (spines : List (FVarId × List Nat))
    (trees : List CertiLean.Runtime.ArgumentTree) (values : List CertiLean.Runtime.Value)
    (parameters : List (Param .impure)) (arguments : List CertiLean.Runtime.Value) : Prop :=
  ∀ parameter argument, (parameter, argument) ∈ parameters.zip arguments →
    ∀ indices, (parameter.fvarId, indices) ∈ spines →
      ∃ (index : Nat) (tree : CertiLean.Runtime.ArgumentTree), trees[index]? = some tree ∧
        values[index]? = some argument ∧ tree.Spine indices

/-- **Spine trees lay out spine values.** When the argument of each spine parameter is the value
of a spine tree among `trees` (`ParametersSpineTrees`), the arguments meet `ParametersSpines` at
the state after the layout of `trees`: the layout of that tree is a spine value that the later
allocations keep (`ArgumentTree.layoutAll_field`, `ArgumentTree.Spine.layout`). For every state,
list of trees and spines. -/
theorem ParametersSpineTrees.layout {trees : List CertiLean.Runtime.ArgumentTree}
    {spines : List (FVarId × List Nat)} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} (start : CertiLean.Runtime.State)
    (spined : ParametersSpineTrees spines trees
      (CertiLean.Runtime.ArgumentTree.layoutAll start trees).2 parameters arguments) :
    ParametersSpines spines (CertiLean.Runtime.ArgumentTree.layoutAll start trees).1 parameters
      arguments := by
  intro parameter argument member indices selected
  obtain ⟨index, tree, found, valued, spine⟩ := spined parameter argument member indices selected
  obtain ⟨field, before, position, rfl, later⟩ :=
    CertiLean.Runtime.ArgumentTree.layoutAll_field trees start valued
  cases found.symm.trans position
  exact spine.layout before later

/-- **Spine trees laid out from the initial memory are spine values.** When the kept arguments are
laid out from the initial memory of `program` (`InitialLayout`) and the argument of each spine
parameter is the value of a spine tree among them (`ParametersSpineTrees`), the arguments meet
`ParametersSpines` at the state after the layout (`ParametersSpineTrees.layout`). For every
program, list of trees and spines. -/
theorem InitialLayout.parametersSpines {program : CheckedProgram}
    {trees : List CertiLean.Runtime.ArgumentTree} {state : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value} {spines : List (FVarId × List Nat)}
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    (layout : InitialLayout program trees state values)
    (spined : ParametersSpineTrees spines trees values parameters arguments) :
    ParametersSpines spines state parameters arguments := by
  obtain ⟨_, _, _, _, _, _, laid⟩ := layout
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj laid
  exact ParametersSpineTrees.layout _ spined

end Roots

/--
`ClosureRootsRun program runtime projectionIds code closures function resultTyped arguments kept
state finalState result`: when some world and memory are reached with the source state `state`
and the values `kept` as roots (`ClosureRootsReached`), the Clight call of `function` runs from
every reached memory (`ClosureReachedRun`).
-/
def ClosureRootsRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) (closures : Bool)
    (function : Clight.Function) (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments kept : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (allocation : BlockAllocation) (memory : Memory.State),
    ClosureRootsReached program code closures allocation state memory kept →
    ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
      finalState result

/-- **Runs at reached memories from roots.** A run from every reached memory under
`ArgumentsReady kept state closures` is a `ClosureRootsRun` at `kept`, by
`ClosureRootsReached.argumentsReady`. For every program, function and body. -/
theorem ClosureRootsRun.of_ready {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {closures : Bool} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments kept : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run : CertiLean.Runtime.ArgumentsReady kept state closures →
      ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
        finalState result) :
    ClosureRootsRun program runtime projectionIds code closures function resultTyped arguments kept
      state finalState result :=
  fun _ _ reached => run reached.argumentsReady

/--
`ModuleEntryClosureOwnedRootsRefines program runtime projectionIds globals P function declaration
body code keep tagged shared room closures applyClosure`: `ModuleEntryClosureOwnedReachedRefines`
(under `ArgumentsReady` on the kept arguments), and, at every source run of `body` that meets the
tag, sharing and typing premises on its arguments, the Clight call of `function` from every memory
reached from the initial memory by emitted closure placements and constructor objects whenever the
source state and the kept arguments are reached as roots by emitted allocations (`ClosureRootsRun`),
with no further premise on the heap of the source state; and, at every such run whose kept
arguments are the values of a layout of argument trees that fit from the program's initial memory
(`InitialLayout`), the call from every memory reached with the source state of that layout
(`ClosureReachedRun`), with no premise on the kept arguments.
-/
def ModuleEntryClosureOwnedRootsRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure ∧
    (∀ arguments state entryState result bodyState,
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureRootsRun program runtime projectionIds code closures function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        (keptArguments keep declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result) ∧
    ∀ (trees : List CertiLean.Runtime.ArgumentTree), (∀ tree ∈ trees, tree.Fits closures) →
    ∀ state values, InitialLayout program trees state values →
    ∀ arguments entryState result bodyState,
      keptArguments keep declaration.params.toList arguments = values →
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result

/--
`ModuleEntryClosureSpinesRootsRefines program runtime projectionIds globals P function declaration
body code keep tagged shared spines room closures applyClosure`:
`ModuleEntryClosureSpinesReachedRefines` (under `ArgumentsReady` on the kept arguments), and, at
every source run of `body` that meets the tag, sharing, spine and typing premises on its arguments,
the Clight call of `function` from every memory reached from the initial memory by emitted closure
placements and constructor objects whenever the source state and the kept arguments are reached as
roots by emitted allocations (`ClosureRootsRun`), with no further premise on the heap of the source
state; and, at every such run whose kept arguments are the values of a layout of argument trees
that fit from the program's initial memory (`InitialLayout`), the call from every memory reached
with the source state of that layout (`ClosureReachedRun`), with no premise on the kept arguments;
and the same call with no spine premise when the argument of each spine parameter is the value of a
spine tree of that layout (`ParametersSpineTrees`).
-/
def ModuleEntryClosureSpinesRootsRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure ∧
    (∀ arguments state entryState result bodyState,
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersSpines spines state declaration.params.toList arguments →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureRootsRun program runtime projectionIds code closures function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        (keptArguments keep declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result) ∧
    (∀ (trees : List CertiLean.Runtime.ArgumentTree), (∀ tree ∈ trees, tree.Fits closures) →
    ∀ state values, InitialLayout program trees state values →
    ∀ arguments entryState result bodyState,
      keptArguments keep declaration.params.toList arguments = values →
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersSpines spines state declaration.params.toList arguments →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result) ∧
    ∀ (trees : List CertiLean.Runtime.ArgumentTree), (∀ tree ∈ trees, tree.Fits closures) →
    ∀ state values, InitialLayout program trees state values →
    ∀ arguments entryState result bodyState,
      keptArguments keep declaration.params.toList arguments = values →
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersSpineTrees spines trees values declaration.params.toList arguments →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result

section Claims

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The closure-owned claim at roots.** Every closure-owned claim at reached memories gives the
claim at kept arguments held as roots, with no `ArgumentsReady` premise there, by
`ClosureRootsRun.of_ready`, and at kept arguments laid out from the initial memory, by
`InitialLayout.argumentsReady`. For every program, function and body. -/
theorem ModuleEntryClosureOwnedReachedRefines.rootsRefines
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure) :
    ModuleEntryClosureOwnedRootsRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure :=
  ⟨refines, fun _ _ _ _ _ tags sharedValues typed bound execution =>
    .of_ready fun ready => refines.2 _ _ _ _ _ ready tags sharedValues typed bound execution,
    fun _ fits _ _ layout _ _ _ _ kept tags sharedValues typed bound execution =>
      refines.2 _ _ _ _ _ (kept ▸ layout.argumentsReady fits) tags sharedValues typed bound
        execution⟩

/-- **The spine closure claim at roots.** Every spine closure claim at reached memories gives the
claim at kept arguments held as roots, with no `ArgumentsReady` premise there, by
`ClosureRootsRun.of_ready`, and at kept arguments laid out from the initial memory, by
`InitialLayout.argumentsReady`, there with no `ParametersSpines` premise at spine trees, by
`InitialLayout.parametersSpines`. For every program, function and body. -/
theorem ModuleEntryClosureSpinesReachedRefines.rootsRefines
    (refines : ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure) :
    ModuleEntryClosureSpinesRootsRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure :=
  ⟨refines, fun _ _ _ _ _ tags sharedValues spined typed bound execution =>
    .of_ready fun ready =>
      refines.2 _ _ _ _ _ ready tags sharedValues spined typed bound execution,
    fun _ fits _ _ layout _ _ _ _ kept tags sharedValues spined typed bound execution =>
      refines.2 _ _ _ _ _ (kept ▸ layout.argumentsReady fits) tags sharedValues spined typed
        bound execution,
    fun _ fits _ _ layout _ _ _ _ kept tags sharedValues spined typed bound execution =>
      refines.2 _ _ _ _ _ (kept ▸ layout.argumentsReady fits) tags sharedValues
        (layout.parametersSpines spined) typed bound execution⟩

end Claims

end CertiLean.EndToEnd
