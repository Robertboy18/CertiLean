/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.RootsReached

/-!
# Initial layouts are reached

The last part of the closure claims at roots (`ModuleEntryClosureOwnedRootsRefines`,
`ModuleEntryClosureSpinesRootsRefines`) states the call from every memory reached with the source
state of an initial layout of argument trees (`InitialLayout`). This module proves that such a
memory exists, with the values of the layout held as roots, for every program, code map and list of
trees that the emitted allocations can build:

* `ArgumentTree.Builds code closures tree`: each boxed scalar of `tree` is a small number, each
  constructor is ready for the runtime with as many object fields as its trees, and each closure
  is allowed (`closures = true`), of an arity below `2 ^ 16` above the number of its fixed
  arguments, of a function that `code` points to;
* `ArgumentTree.layout_reached`, `ArgumentTree.layoutAll_reached`: from every memory where the
  caller holds roots with related target values (`RootsRelated`), the emitted allocations of the
  layout reach a memory where it holds the laid-out values in front of them, for every state;
* `InitialLayout.exists_reached`: the values of an initial layout of trees that build are roots
  (`ClosureRootsReached`) at some world and memory with the layout's source state, so that memory
  is reached (`ClosureEntryReached`) and the values are ready arguments there, for every program
  and code map.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- `tree.Builds code closures`: the emitted allocations can build `tree`. Each boxed scalar is
below the bound of small numbers, each constructor is ready for the runtime
(`CtorReady RuntimeLimits.lean64`) with one tree per object field, and each closure is allowed
(`closures = true`), of an arity below `2 ^ 16` and above the number of its fixed arguments, of a
function that `code` points to. -/
inductive _root_.CertiLean.Runtime.ArgumentTree.Builds (code : Name → Value) (closures : Bool) :
    CertiLean.Runtime.ArgumentTree → Prop
  | tagged (value : Nat)
      (small : value < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
      CertiLean.Runtime.ArgumentTree.Builds code closures (.tagged value)
  | ctor (info : Lean.Compiler.LCNF.CtorInfo) (fields : List CertiLean.Runtime.ArgumentTree)
      (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
      (each : ∀ tree ∈ fields, CertiLean.Runtime.ArgumentTree.Builds code closures tree) :
      CertiLean.Runtime.ArgumentTree.Builds code closures (.ctor info fields)
  | closure (function : Name) (arity : Nat) (fixed : List CertiLean.Runtime.ArgumentTree)
      (withClosures : closures = true) (arityFit : arity < 2 ^ 16)
      (numFixedFit : fixed.length < arity) (block : Block) (offset : Offset)
      (codePointer : code function = .pointer block offset)
      (each : ∀ tree ∈ fixed, CertiLean.Runtime.ArgumentTree.Builds code closures tree) :
      CertiLean.Runtime.ArgumentTree.Builds code closures (.closure function arity fixed)

/-- `RootsRelated program code closures state roots`: at some world and memory, the caller holds
`roots` at `state` (`ClosureRootsReached`), each of them a boxed scalar or an object with a related
target value in that world. -/
def RootsRelated (program : CheckedProgram) (code : Name → Value) (closures : Bool)
    (state : CertiLean.Runtime.State) (roots : List CertiLean.Runtime.Value) : Prop :=
  ∃ (allocation : BlockAllocation) (memory : Memory.State),
    ClosureRootsReached program code closures allocation state memory roots ∧
      ∀ value ∈ roots, value.IsObject ∧ ∃ target, allocation.ValueRelation value target

section Layout

variable {program : CheckedProgram} {code : Name → Value} {closures : Bool}

/-- Values each related to some target value have a list of related target values, of the same
length, related index by index. -/
theorem exists_relatedTargets {allocation : BlockAllocation} {values : List SourceValue}
    (related : ∀ value ∈ values, ∃ target, allocation.ValueRelation value target) :
    ∃ targets : List Value, targets.length = values.length ∧
      ∀ (index : Nat) sourceValue targetValue, values[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue := by
  induction values with
  | nil => exact ⟨[], rfl, fun _ _ _ none => by simp at none⟩
  | cons value values ih =>
      obtain ⟨target, first⟩ := related value List.mem_cons_self
      obtain ⟨targets, lengths, rest⟩ :=
        ih fun value member => related value (List.mem_cons_of_mem _ member)
      refine ⟨target :: targets, by simp [lengths], ?_⟩
      intro index sourceValue targetValue atSource atTarget
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atSource atTarget
          subst atSource atTarget
          exact first
      | succ index =>
          simp only [List.getElem?_cons_succ] at atSource atTarget
          exact rest index sourceValue targetValue atSource atTarget

/-- A fresh object at the frontier of a reached world, after its extension, is held with the
related roots: the fresh address is related to its block in the extended world, and the other
roots keep their targets (`BlockAllocation.ValueRelation.transport`). -/
theorem RootsRelated.fresh {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {rest : List CertiLean.Runtime.Value} {address : Nat}
    (frontier : address = allocation.sourceNext)
    (reached : ClosureRootsReached program code closures allocation.extend state memory
      (.heap address :: rest))
    (related : ∀ value ∈ rest, value.IsObject ∧ ∃ target, allocation.ValueRelation value target) :
    RootsRelated program code closures state (.heap address :: rest) := by
  subst frontier
  refine ⟨allocation.extend, memory, reached, ?_⟩
  intro value member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨trivial, _, EmbeddedValueRelation.heap_iff.mpr
      ⟨Nat.lt_succ_self _, rfl⟩⟩
  · obtain ⟨isObject, target, relation⟩ := related value member
    exact ⟨isObject, target, relation.transport allocation.extend_extends⟩

/-- The layout of trees keeps `RootsRelated`, with their values in front, when the layout of each
tree does. -/
theorem _root_.CertiLean.Runtime.ArgumentTree.layoutAll_reached
    (trees : List CertiLean.Runtime.ArgumentTree)
    (each : ∀ tree ∈ trees, ∀ (state : CertiLean.Runtime.State) rest,
      RootsRelated program code closures state rest →
        RootsRelated program code closures (tree.layout state).1 ((tree.layout state).2 :: rest))
    (state : CertiLean.Runtime.State) (rest : List CertiLean.Runtime.Value)
    (related : RootsRelated program code closures state rest) :
    RootsRelated program code closures (CertiLean.Runtime.ArgumentTree.layoutAll state trees).1
      ((CertiLean.Runtime.ArgumentTree.layoutAll state trees).2 ++ rest) := by
  induction trees generalizing state rest with
  | nil => exact related
  | cons tree trees ih =>
      have first := each tree List.mem_cons_self state rest related
      obtain ⟨allocation, memory, reached, values⟩ :=
        ih (fun tree member => each tree (List.mem_cons_of_mem _ member)) (tree.layout state).1 _
          first
      simp only [CertiLean.Runtime.ArgumentTree.layoutAll]
      exact ⟨allocation, memory,
        reached.sub fun value => Nat.le_of_eq (List.perm_middle.count_eq value).symm,
        fun value member => values value (List.perm_middle.mem_iff.mpr member)⟩

/-- **Every tree that builds is laid out from related roots.** From every state where the caller
holds related roots (`RootsRelated`), the emitted allocations of the layout of a tree that builds
reach a memory where it holds the value of the tree in front of them: a boxed scalar is held as it
is (`ClosureRootsReached.scalar`), and a constructor or closure is allocated from the layout of
its trees (`ClosureRootsReached.exists_construct`, `ClosureRootsReached.exists_place`). For every
program, code map, tree and state. -/
theorem _root_.CertiLean.Runtime.ArgumentTree.layout_reached
    {tree : CertiLean.Runtime.ArgumentTree}
    (builds : tree.Builds code closures) (state : CertiLean.Runtime.State)
    (rest : List CertiLean.Runtime.Value)
    (related : RootsRelated program code closures state rest) :
    RootsRelated program code closures (tree.layout state).1 ((tree.layout state).2 :: rest) := by
  induction builds generalizing state rest with
  | tagged value small =>
      obtain ⟨allocation, memory, reached, values⟩ := related
      refine ⟨allocation, memory, reached.scalar fun _ => nofun, ?_⟩
      intro member inRoots
      rcases List.mem_cons.mp inRoots with rfl | inRest
      · exact ⟨trivial, _, ⟨.tagged value small, trivial⟩⟩
      · exact values member inRest
  | ctor info fields readiness arity _ each =>
      obtain ⟨allocation, memory, reached, values⟩ :=
        CertiLean.Runtime.ArgumentTree.layoutAll_reached fields each state rest related
      have frontier := reached.entry.next_eq
      obtain ⟨targets, lengths, pointwise⟩ := exists_relatedTargets (allocation := allocation)
        (values := (CertiLean.Runtime.ArgumentTree.layoutAll state fields).2)
        fun value member => (values value (List.mem_append_left _ member)).2
      obtain ⟨finalMemory, constructed⟩ := reached.exists_construct (info := info) readiness
        (by rw [CertiLean.Runtime.ArgumentTree.layoutAll_length]; exact arity) lengths pointwise
        fun value member => (values value (List.mem_append_left _ member)).1
      exact RootsRelated.fresh frontier constructed
        fun value member => values value (List.mem_append_right _ member)
  | closure function arity fixed withClosures arityFit numFixedFit block offset codePointer _
      each =>
      obtain ⟨allocation, memory, reached, values⟩ :=
        CertiLean.Runtime.ArgumentTree.layoutAll_reached fixed each state rest related
      have frontier := reached.entry.next_eq
      obtain ⟨targets, lengths, pointwise⟩ := exists_relatedTargets (allocation := allocation)
        (values := (CertiLean.Runtime.ArgumentTree.layoutAll state fixed).2)
        fun value member => (values value (List.mem_append_left _ member)).2
      obtain ⟨finalMemory, placed⟩ := reached.exists_place (function := function) withClosures
        arityFit (by rw [CertiLean.Runtime.ArgumentTree.layoutAll_length]; exact numFixedFit)
        codePointer lengths pointwise
        fun value member => (values value (List.mem_append_left _ member)).1
      exact RootsRelated.fresh frontier placed
        fun value member => values value (List.mem_append_right _ member)

/-- **Initial layouts are reached.** For every program, code map and list of trees that build
(`ArgumentTree.Builds`), the values of an initial layout (`InitialLayout`) are roots
(`ClosureRootsReached`) at some world and memory with the layout's source state: from the initial
memory, where the caller holds no roots (`ClosureEntryReached.initial`), by the emitted allocations
of the layout (`ArgumentTree.layoutAll_reached`). So that memory is reached
(`ClosureRootsReached.entry`) and the values are ready arguments there
(`ClosureRootsReached.argumentsReady`). -/
theorem InitialLayout.exists_reached {trees : List CertiLean.Runtime.ArgumentTree}
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (layout : InitialLayout program trees state values)
    (builds : ∀ tree ∈ trees, tree.Builds code closures) :
    ∃ allocation memory,
      ClosureRootsReached program code closures allocation state memory values := by
  obtain ⟨memory, _, allocation, objects, initialized, world, laid⟩ := layout
  obtain ⟨allocation, memory, reached, _⟩ :=
    CertiLean.Runtime.ArgumentTree.layoutAll_reached trees
      (fun tree member => CertiLean.Runtime.ArgumentTree.layout_reached (builds tree member))
      (GroundStatics.initialSourceOf allocation.sourceNext objects) []
      ⟨allocation, memory, .reached (ClosureEntryReached.initial (code := code) initialized world),
        fun _ member => nomatch member⟩
  simp only [laid, List.append_nil] at reached
  exact ⟨allocation, memory, reached⟩

end Layout

end CertiLean.EndToEnd
