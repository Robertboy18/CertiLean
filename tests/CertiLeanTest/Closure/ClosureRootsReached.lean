/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.InitialLayoutReached

/-!
# Two owned objects held as roots from the initial memory

From the initial memory of the program of every closing input, the emitted `lean_alloc_ctor` of a
constructor with no object field (eight scalar bytes) and then the emitted `lean_alloc_closure`
of a function that the code map points to, with no fixed argument, reach a memory with both fresh
objects held as roots (`ClosureRootsReached.exists_construct`, `ClosureRootsReached.exists_place`),
and the two objects are ready arguments of a call there (`ClosureRootsReached.argumentsReady`,
with closures in the release cascade). So a closure claim at roots (`ClosureRootsRun`) applies at
kept arguments that name heap objects. The example is for every closing input, code map and
function.

The same two objects are the layout of the argument trees `[.ctor scalarPair [], .closure function
1 []]` from the initial memory (`InitialLayout`): their values are ready arguments
(`InitialLayout.argumentsReady`, with closures in the release cascade) and a memory is reached
with the source state of that layout (`InitialLayout.exists_reached`, as the two trees build), so
the last part of a closure claim at roots (`ModuleEntryClosureOwnedRootsRefines`) applies at those
kept arguments. The example is for every closing input, code map and function.

A list cell tree `[.ctor cell [.tagged 3, .tagged 0]]` laid out from the initial memory gives the
argument of a parameter with the spine at position 1 a spine value (`InitialLayout.parametersSpines`
at `ParametersSpineTrees`), for every closing input and parameter; a closure tree is no spine tree.
-/

namespace CertiLeanTest.Closure.ClosureRootsReached

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- A constructor with no object field and eight scalar bytes. -/
def scalarPair : Lean.Compiler.LCNF.CtorInfo :=
  { name := `scalarPair, cidx := 0, size := 0, usize := 0, ssize := 8 }

/-- The constructor object, then the closure: both are held as roots and are ready arguments. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset) :
    ∃ (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject)
      (memory : Memory.State),
      ClosureRootsReached input.program code true allocation.extend.extend
          (((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.allocateClosure function 1 []).1 memory
          [.heap ((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.next,
            .heap (GroundStatics.initialSourceOf allocation.sourceNext objects).next] ∧
        CertiLean.Runtime.ArgumentsReady
          [.heap ((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.next,
            .heap (GroundStatics.initialSourceOf allocation.sourceNext objects).next]
          (((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.allocateClosure function 1 []).1 true := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, constructed⟩ :=
    (ClosureRootsReached.reached (closures := true)
      (ClosureEntryReached.initial (code := code) initialized world))
    |>.exists_construct (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨memory, placed⟩ := constructed.exists_place (arity := 1) (fixedArgs := [])
    (targets := []) rfl (by decide) (by decide) codePointer rfl
    (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  exact ⟨allocation, objects, memory, placed, placed.argumentsReady⟩

/-- The layout of a constructor tree and a closure tree from the initial memory: its values are
ready arguments, and a memory is reached with its source state. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset) :
    ∃ state values, InitialLayout input.program
        [.ctor scalarPair [], .closure function 1 []] state values ∧
      CertiLean.Runtime.ArgumentsReady values state true ∧
      ∃ allocation memory, ClosureEntryReached input.program code allocation state memory := by
  obtain ⟨initialMemory, initialized, address, allocation, objects, world⟩ :=
    input.emptyInitialWorld
  have layout : InitialLayout input.program [.ctor scalarPair [], .closure function 1 []] _ _ :=
    ⟨initialMemory, address, allocation, objects, initialized, world, rfl⟩
  refine ⟨_, _, layout, layout.argumentsReady ?_, ?_⟩
  · intro tree member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .ctor _ _ fun _ none => nomatch none
    · exact .closure _ _ _ rfl (by decide) fun _ none => nomatch none
  have builds : ∀ tree ∈ [.ctor scalarPair [], .closure function 1 []],
      CertiLean.Runtime.ArgumentTree.Builds code true tree := by
    intro tree member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .ctor _ _ (by unfold CertiLean.CtorReady; decide) rfl fun _ none => nomatch none
    · exact .closure _ _ _ rfl (by decide) (by decide) _ _ codePointer fun _ none => nomatch none
  obtain ⟨allocation, memory, reached⟩ := layout.exists_reached builds
  exact ⟨allocation, memory, reached.entry⟩

/-- A constructor with two object fields, the second at position 1 (a list cell). -/
def cell : Lean.Compiler.LCNF.CtorInfo :=
  { name := `cell, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The layout of a list cell tree whose tail is a boxed scalar, from the initial memory: the
argument of a parameter with the spine at position 1 is that cell, a spine value at the state after
the layout (`InitialLayout.parametersSpines`). -/
example (input : Closing.Input) (parameter : Lean.Compiler.LCNF.Param .impure) :
    ∃ state values, InitialLayout input.program [.ctor cell [.tagged 3, .tagged 0]] state values ∧
      ParametersSpines [(parameter.fvarId, [1])] state [parameter] values := by
  obtain ⟨initialMemory, initialized, address, allocation, objects, world⟩ :=
    input.emptyInitialWorld
  have layout : InitialLayout input.program [.ctor cell [.tagged 3, .tagged 0]] _ _ :=
    ⟨initialMemory, address, allocation, objects, initialized, world, rfl⟩
  refine ⟨_, _, layout, layout.parametersSpines fun other argument member indices spine => ?_⟩
  simp only [CertiLean.Runtime.ArgumentTree.layoutAll, List.zip_cons_cons, List.zip_nil_right,
    List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl, rfl⟩ := member
  simp only [List.mem_singleton, Prod.mk.injEq] at spine
  obtain ⟨-, rfl⟩ := spine
  refine ⟨0, _, rfl, rfl, .ctor _ _ fun index member tree found => ?_⟩
  simp only [List.mem_singleton] at member
  subst member
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found
  subst found
  exact .tagged 0 (by decide)

/-- A closure tree is no spine tree: the argument of a spine parameter is built from constructor
objects and boxed scalars only. -/
example (function : Name) :
    ¬ (CertiLean.Runtime.ArgumentTree.closure function 1 []).Spine [1] :=
  fun spine => nomatch spine

end CertiLeanTest.Closure.ClosureRootsReached
