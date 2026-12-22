/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.InitialLayoutReached
import CertiLeanTest.Certify.ReleasedModule

/-!
# A certified function that frees an owned object and its child

`copies x n acc` of `CertiLeanTest.Certify.ReleasedModule` drops `x : List Nat` when `n` is zero.
Its claim `copies.certified.refines_reached` (`Tactic.Certify.ReleasedRoute`) is applied at one
memory that meets every premise: the caller builds `[1, 2]` from the initial memory of the program
with two emitted `lean_alloc_ctor` (`InitialLayout`), the inner cell first, and calls the C function
with it, `0` and `[]`. The body releases the
outer cell, whose count is one, and the release frees the inner cell too. The run of the C function
returns to the caller, and the final memory is related to a source heap that holds neither cell.

* `cells_layout`: the source heap after the two allocations;
* `cells_release`: the release of the outer cell frees both;
* `copies_exec`: the run of the body, which releases the outer cell;
* `copies_run`: the call of the C function, for every caller frame and with no other hypothesis.

It is one program at one argument. The claim it applies holds for every module that the route takes.
-/

namespace CertiLeanTest.Certify.ReleasedRun

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Runtime (ArgumentTree State SynchronousRelease HeapObject)
open CertiLeanTest.Certify.ReleasedModule (copies)

/-- The constructor `List.cons`. -/
def cons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The list `[1, 2]`: a cell whose tail is a cell. -/
def cells : ArgumentTree := .ctor cons [.tagged 1, .ctor cons [.tagged 2, .tagged 0]]

/-- The source state after the caller builds `cells` from `state`. -/
def built (state : State) : State := (cells.layout state).1

/-- The outer cell is at the second fresh address, with the inner cell at the first in its tail;
each has one owner. -/
theorem cells_layout (state : State) :
    (cells.layout state).2 = .heap (state.next + 1) ∧
      (built state).heap (state.next + 1) =
        some (.initialConstructor cons [.tagged 1, .heap state.next]) ∧
      (built state).heap state.next =
        some (.initialConstructor cons [.tagged 2, .tagged 0]) := by
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp [built, cells, ArgumentTree.layout, ArgumentTree.layoutAll, State.allocateConstructor,
      State.allocate, CertiLean.Runtime.Heap.insert]

/-- The release of the outer cell frees the outer cell and then the inner one. -/
theorem cells_release {state heapState : State} (same : heapState.heap = (built state).heap) :
    SynchronousRelease [.heap (state.next + 1)] heapState []
      ((heapState.eraseObject (state.next + 1)).eraseObject state.next) := by
  obtain ⟨-, outer, inner⟩ := cells_layout state
  rw [← same] at outer inner
  refine .tail (.final outer .singleThreaded rfl) (.tail (.tagged _ _ _) (.tail (.final
    (object := .initialConstructor cons [.tagged 2, .tagged 0]) ?_ .singleThreaded rfl)
    (.tail (.tagged _ _ _) (.tail (.tagged _ _ _) (.refl _ _)))))
  simpa [State.eraseObject, CertiLean.Runtime.Heap.erase] using inner

/-- The source state after `copies` returns to a caller at `built state`. -/
def freed (state : State) : State :=
  ((built state).eraseObject (state.next + 1)).eraseObject state.next

/-- The freed state holds neither cell. -/
theorem freed_cells (state : State) :
    (freed state).heap (state.next + 1) = none ∧ (freed state).heap state.next = none := by
  simp [freed, State.eraseObject, CertiLean.Runtime.Heap.erase]

/-- The source model of the claim of `copies`. -/
noncomputable abbrev model : CertiLean.Runtime.Primitives :=
  (releasedPrimitives false).closeCalls
    (List.map Closing.Input.declaration [copies.certified.input])

/-- The runtime of the claim of `copies` at an entry world and heap: the closed dispatcher with the
contracts of the route. -/
noncomputable abbrev runtime (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    Concrete.Runtime.Interface :=
  contractArrayRuntimeOver (dispatcher copies.certified.program)
    (MpzGhost.withMalloc entry entryHeap).headed

/-- The boxed zero represents `0`. -/
theorem natRep_zero (state : State) : Source.Model.NatRep state 0 (.tagged 0) :=
  .inl ⟨by decide, rfl⟩

/-- The run of the body of `copies` on the outer cell, `0` and `[]`: it releases the outer cell and
returns `[]`, and back in the caller neither cell is left (`freed_cells`). -/
theorem copies_exec (state : State) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model model) copies.certified.declaration.params.toList
          [.heap (state.next + 1), .tagged 0, .tagged 0] (Source.Model.enter (built state)) =
        some entryState ∧
      Exec (CertiLean.Runtime.model model) .empty entryState copies.certified.code
        (.returned (.tagged 0) bodyState) ∧
      Source.Model.leave (built state) bodyState = freed state :=
  ⟨_, _, rfl,
    .letStep (.literal (.natImmediate (by decide)))
      (.letStep
        (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
          (Source.closedCall_prim
            (Source.Model.natDecEq_contract (natRep_zero _) (natRep_zero _))))
        (.cases rfl rfl rfl
          (.decrement rfl (.taggedChecked 0 1 rfl _)
            (.decrement rfl (.genericHeap rfl (cells_release rfl)) (.return rfl))))),
    rfl⟩

/-- **A certified function frees an owned object and its child.** From the initial memory of the
program of `copies`, the caller builds the two cells of `[1, 2]` with emitted allocations; at the
memory they reach, the call of the C function `copies` on the outer cell, `0` and `[]` runs back to
the caller, from every caller frame, and the final memory is related to a source heap that holds
neither cell. -/
theorem copies_run :
    ∃ (allocation : BlockAllocation) (state : State) (memory : Memory.State)
      (argumentValues : List Value),
      ClosureEntryReached copies.certified.program (fun _ => .undefined) allocation (built state)
          memory ∧
        allocation.ArgumentsRelation [.heap (state.next + 1), .tagged 0, .tagged 0]
          argumentValues ∧
        ∀ (caller : Clight.Function)
          (callerLocals : ClightSemantics.LocalEnvironment
            (clightModel copies.certified.program (runtime allocation (built state).heap)))
          (callerTemps : ClightSemantics.TempEnvironment
            (clightModel copies.certified.program (runtime allocation (built state).heap)))
          (continuation : ClightSemantics.Continuation
            (clightModel copies.certified.program (runtime allocation (built state).heap)))
          (temporary : Clight.Ident),
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps
                (clightModel copies.certified.program (runtime allocation (built state).heap))
                (Clight1FunctionEntry copies.certified.program
                  (runtime allocation (built state).heap))
              (.calling (.internal copies.certified.function) argumentValues
                (.call (some temporary) caller callerLocals callerTemps continuation) memory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set temporary resultValue) finalMemory) ∧
            AllocationStateRelation dispatcherIds (fun _ => False) finalAllocation (freed state)
              finalMemory := by
  obtain ⟨initialMemory, initialized, _, initial, objects, world⟩ :=
    copies.certified.input.emptyInitialWorld
  let state := GroundStatics.initialSourceOf initial.sourceNext objects
  have builds : cells.Builds (fun _ => .undefined) true := by
    refine .ctor _ _ (by unfold CertiLean.CtorReady; decide) rfl fun tree member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .tagged _ (by decide)
    refine .ctor _ _ (by unfold CertiLean.CtorReady; decide) rfl fun tree member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact .tagged _ (by decide)
  obtain ⟨allocation, memory, reached, related⟩ :=
    ArgumentTree.layout_reached (program := copies.certified.program) builds state []
      ⟨initial, initialMemory, .reached (.initial initialized world), fun _ none => nomatch none⟩
  obtain ⟨-, target, cell⟩ := related _ List.mem_cons_self
  obtain ⟨entryState, bodyState, bound, execution, left⟩ := copies_exec state
  have typed : ParametersTyped copies.certified.declaration.params.toList
      [.heap (state.next + 1), .tagged 0, .tagged 0] :=
    .cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) (.cons (.tagged _ _ rfl) .nil))
  have arguments : allocation.ArgumentsRelation [.heap (state.next + 1), .tagged 0, .tagged 0] _ :=
    .cons cell (Source.Claim.argumentsRelation_immediates allocation [.tagged 0, .tagged 0]
      (by simp [Source.Claim.Immediate.Fits, CertiLean.Runtime.smallNatBound,
        Nat.two_pow_pos]))
  refine ⟨allocation, state, memory, _, reached.entry, arguments, ?_⟩
  obtain ⟨_, _, _, ready, _⟩ := copies.certified.ready.entry
  intro caller callerLocals callerTemps continuation temporary
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, relation, -⟩ :=
    copies.certified.refines_reached _ (built state) entryState (.tagged 0) bodyState typed trivial
      bound execution (fun _ => .undefined) allocation memory _ reached.entry arguments
      (argumentsCasted_of_calleeParametersReady ready typed arguments) caller callerLocals
      callerTemps continuation temporary
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, left ▸ relation⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms copies_run

end CertiLeanTest.Certify.ReleasedRun
