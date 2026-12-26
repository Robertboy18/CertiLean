/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted.Trees
import CertiLeanTest.Certify.CountedRoute

/-!
# A certified function that reuses the cell of its argument

`raise n x` of `CertiLeanTest.Certify.CountedRoute` puts `n` in place of a smaller head of `x`. Its
claim `raise.certified.refines_trees` (`EndToEnd.CountedTreeRuns`, from the claim of the counted
route) is applied at `2` and `[1]`: the caller builds the cell with one emitted `lean_alloc_ctor`
from the initial memory of the program and calls the C function. The body compares the head, finds
the cell exclusive, takes its fields, goes through two join points, stores `2` in the cell and
returns the cell itself.

* `raise_exec`: the run of the body, which stores in the cell of its argument;
* `raise_run`: the call of the C function, for every caller frame and with no other hypothesis.

It is one program at one argument. The claim it applies holds for every module that the route takes
whose parameters are objects.
-/

namespace CertiLeanTest.Certify.CountedRouteRun

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Runtime (ArgumentTree State HeapObject)
open CertiLeanTest.Certify.CountedRoute (raise)

/-- The constructor `List.cons`. -/
def cons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The list `[head]`. -/
def single (head : Nat) : ArgumentTree := .ctor cons [.tagged head, .tagged 0]

/-- The source primitives of the claim of `raise`. -/
noncomputable abbrev model : CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls (List.map Closing.Input.declaration [raise.certified.input])

/-- The run of the body of `raise` on `2` and an owned cell `[1]` ends with the same cell, which
holds `2`. -/
theorem raise_exec {state : State} {address : CertiLean.Runtime.Address}
    (lookup : state.heap address = some (.initialConstructor cons [.tagged 1, .tagged 0])) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model model) raise.certified.declaration.params.toList
          [.tagged 2, .heap address] (Source.Model.enter state) = some entryState ∧
      Exec (CertiLean.Runtime.model model) .empty entryState raise.certified.code
        (.returned (.heap address) bodyState) ∧
      Source.Model.leave state bodyState =
        state.replaceObject address (.initialConstructor cons [.tagged 2, .tagged 0]) := by
  have small : ∀ {n : Nat}, n < 2 ^ 63 → ∀ state, Source.Model.NatRep state n (.tagged n) :=
    fun below _ => .inl ⟨below, rfl⟩
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_⟩
  · -- The head is less than `2`.
    refine .cases rfl (congrArg (Option.map _) lookup) rfl ?_
    refine .letStep (.objectProjection rfl (.constructor lookup rfl rfl)) ?_
    refine .letStep (.objectProjection rfl (.constructor lookup rfl rfl)) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (Source.closedCall_prim (Source.Model.natDecLt_contract (small (by decide) _)
        (small (by decide) _)))) ?_
    refine .cases rfl rfl rfl ?_
    -- The cell is not shared: its fields are taken and it goes to the first join point.
    refine .increment rfl (.taggedChecked _ _ _) ?_
    refine .joinPoint ?_
    refine .letStep (.isShared rfl (.heap lookup)) ?_
    refine .cases rfl rfl rfl ?_
    refine .letStep (.objectProjection rfl (.constructor lookup rfl rfl)) ?_
    refine .decrement rfl (.taggedChecked 0 1 rfl _) ?_
    refine .letStep (.objectProjection rfl (.constructor lookup rfl rfl)) ?_
    refine .decrement rfl (.taggedChecked 1 1 rfl _) ?_
    refine .jump rfl (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl ?_
    -- The new head is stored in the cell, which goes to the second join point.
    refine .joinPoint ?_
    refine .cases rfl rfl rfl ?_
    refine .objectSet rfl (.fvar rfl) (.constructor lookup rfl (by decide) trivial) ?_
    refine .jump rfl (.cons (.fvar rfl) .nil) rfl ?_
    exact .return rfl
  · rfl

/-- The runtime interface of the claim of `raise` at the world `entry` and the heap `entryHeap` of
its caller. -/
noncomputable abbrev runtime (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    Concrete.Runtime.Interface :=
  contractArrayRuntimeOver
    (routeBase raise.certified.program (MpzGhost.withMalloc entry entryHeap).headed)
    (MpzGhost.withMalloc entry entryHeap).headed

/-- **A closed instance of the claim of the counted route at a nonempty list.** From the initial
memory of the program of `raise` a caller builds the cell `[1]` with one emitted allocation. The
call of the C function `raise` on `2` and this cell runs back to the caller, from every caller
frame, and returns the same cell, with `2` in place of `1`. No hypothesis is left. -/
theorem raise_run (digits : DigitTable) :
    ∃ (state : State) (address : CertiLean.Runtime.Address) (allocation : BlockAllocation)
      (memory : Memory.State) (targets : List Value),
      allocation.digits = digits ∧
      InitialLayout raise.certified.program [.tagged 2, single 1] state
        [.tagged 2, .heap address] ∧
      ClosureEntryReached raise.certified.program (fun _ => .undefined) allocation state memory ∧
      allocation.ArgumentsRelation [.tagged 2, .heap address] targets ∧
      ∀ caller locals temps continuation temporary,
        ClightCallReturns raise.certified.program (runtime allocation state.heap)
          Program.GeneratedMainInlineHeader.identifiers.projection (fun _ => False)
          (fun _ => False) raise.certified.function targets caller locals temps continuation
          temporary memory allocation
          (GeneratedValueType · raise.certified.declaration.type)
          (state.replaceObject address (.initialConstructor cons [.tagged 2, .tagged 0]))
          (.heap address) := by
  have builds : ∀ tree ∈ [ArgumentTree.tagged 2, single 1],
      tree.Builds (fun _ => .undefined) true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact .tagged _ (by decide)
    · refine .ctor _ _ (by unfold CertiLean.CtorReady; decide) rfl fun tree member => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .tagged _ (by decide)
  obtain ⟨state, args, allocation, memory, targets, entry, table, layout, reached, -, related, -,
    bound, runs⟩ :=
    raise.certified.refines_trees _ (.base (provided := .none) (fun _ => rfl) _)
      (fun _ => .undefined) [.tagged 2, single 1] rfl builds digits
  obtain ⟨_, _, start, objects, _, _, laid⟩ := id layout
  have lookup : state.heap (GroundStatics.initialSourceOf start.sourceNext objects).next =
      some (.initialConstructor cons [.tagged 1, .tagged 0]) := by
    rw [show state = _ from (congrArg Prod.fst laid).symm]
    simp [single, ArgumentTree.layout, ArgumentTree.layoutAll, State.allocateConstructor,
      State.allocate, CertiLean.Runtime.Heap.insert]
  obtain rfl : _ = args := congrArg Prod.snd laid
  obtain ⟨_, bodyState, bound', execution, left⟩ := raise_exec lookup
  cases bound.symm.trans bound'
  refine ⟨state, _, allocation, memory, targets, table, layout, reached.entry, related, ?_⟩
  intro caller locals temps continuation temporary
  exact left ▸ runs _ _ execution caller locals temps continuation temporary

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms raise_run

-- What the report says of the claim from argument trees: the scalar fields of the trees are zero.
/--
info: the run from the initial world, with the caller memory and the arguments laid out from the trees
(EndToEnd.CountedTreeRuns); every scalar and size_t field of their constructor objects is zero
-/
#guard_msgs (whitespace := lax) in
run_meta logInfo (CertiLeanCertify.claimReport (← getEnv) ``raise.certified.refines_trees).2

end CertiLeanTest.Certify.CountedRouteRun
