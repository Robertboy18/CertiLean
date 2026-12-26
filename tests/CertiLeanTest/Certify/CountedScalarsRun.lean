/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted.Trees
import CertiLeanTest.Certify.CountedScalars

/-!
# A certified function that reads a scalar field of its argument

`levelAfter n s` of `CertiLeanTest.Certify.CountedScalars` reads the `UInt32` field `level` of the
mark `s`. Its claim at the complete memories, `levelAfter.certified.refines_reached_complete`, is
applied at `2` and a mark with the names `[5]`: from the initial memory of the program the caller
places the cell `[5]` and the mark, whose 5 scalar bytes the setters of lean.h set
(`CompleteFrom.exists_construct`), and calls the C function, which returns the level.

* `level_exec`: the run of the body, which reads the level from the scalar bytes of the mark;
* `level_run`: the call of the C function, for every level, every value of the other scalar field,
  every code map and every caller frame, with no other hypothesis.

It is one program at one shape of its argument. The claim it applies holds for every module that
the route takes.
-/

namespace CertiLeanTest.Certify.CountedScalarsRun

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Runtime (State HeapObject)
open CertiLeanTest.Certify.CountedScalars (Mark levelAfter)

/-- The constructor `List.cons`. -/
def cons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The constructor of `Mark`: one object field and 5 scalar bytes. -/
def mark : CtorInfo := { name := ``Mark.mk, cidx := 0, size := 1, usize := 0, ssize := 5 }

/-- The cell `[5]`. -/
def cell : HeapObject := constructorWith cons [.tagged 5, .tagged 0] [] []

/-- The mark with the names at `names`, the level `level` in little-endian order, and `strong`. -/
def marked (names : CertiLean.Runtime.Address) (level : UInt32) (strong : UInt8) : HeapObject :=
  constructorWith mark [.heap names] []
    [level.toUInt8, (level >>> 8).toUInt8, (level >>> 16).toUInt8, (level >>> 24).toUInt8, strong]

/-- The source primitives of the claim of `levelAfter`. -/
noncomputable abbrev model : CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls (List.map Closing.Input.declaration [levelAfter.certified.input])

/-- The run of the body of `levelAfter` on `2` and a mark with the names `[5]` returns the level. -/
theorem level_exec {state : State} {names address : CertiLean.Runtime.Address} {level : UInt32}
    {strong : UInt8} (listed : state.heap names = some cell)
    (lookup : state.heap address = some (marked names level strong)) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model model) levelAfter.certified.declaration.params.toList
          [.tagged 2, .heap address] (Source.Model.enter state) = some entryState ∧
      Exec (CertiLean.Runtime.model model) .empty entryState levelAfter.certified.code
        (.returned (.scalar (.uint32 level)) bodyState) ∧
      Source.Model.leave state bodyState = state := by
  have small : ∀ {n : Nat}, n < 2 ^ 63 → ∀ state, Source.Model.NatRep state n (.tagged n) :=
    fun below _ => .inl ⟨below, rfl⟩
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_⟩
  · refine .letStep (.objectProjection rfl (.constructor lookup rfl rfl)) ?_
    refine .cases rfl (congrArg (Option.map _) listed) rfl ?_
    refine .letStep (.scalarProjection rfl
      (.constructor (scalar := .uint32 level) lookup rfl rfl rfl rfl (Nat.le_succ 4) rfl)) ?_
    refine .letStep (.objectProjection rfl (.constructor listed rfl rfl)) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (Source.closedCall_prim (Source.Model.natDecLt_contract (small (by decide) _)
        (small (by decide) _)))) ?_
    refine .cases rfl rfl rfl ?_
    exact .return rfl
  · rfl

/-- The runtime interface of the claim of `levelAfter` at the world `entry` and the heap `entryHeap`
of its caller. -/
noncomputable abbrev runtime (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    Concrete.Runtime.Interface :=
  contractArrayRuntimeOver
    (routeBase levelAfter.certified.program (MpzGhost.withMalloc entry entryHeap).headed)
    (MpzGhost.withMalloc entry entryHeap).headed

/-- **A closed instance of the claim at the complete memories, with any scalar values.** From the
initial memory of the program of `levelAfter` a caller places the cell `[5]` and a mark with it,
and the setters set the fields `level` and `strong` of the mark. The call of the C function
`levelAfter` on `2` and the mark runs back to the caller, from every caller frame, and returns
`level`. No hypothesis is left. -/
theorem level_run (codes : Name → Value) (level : UInt32) (strong : UInt8) :
    ∃ (state : State) (names address : CertiLean.Runtime.Address) (reserved : Block → Prop)
      (allocation : BlockAllocation) (memory : Memory.State) (targets : List Value),
      state.heap names = some cell ∧ state.heap address = some (marked names level strong) ∧
      CompleteFrom levelAfter.certified.program.composites
        (StaticStart levelAfter.certified.program reserved) codes reserved allocation state memory ∧
      allocation.ArgumentsRelation [.tagged 2, .heap address] targets ∧
      ∀ caller locals temps continuation temporary,
        ClightCallReturns levelAfter.certified.program (runtime allocation state.heap)
          Program.GeneratedMainInlineHeader.identifiers.projection reserved reserved
          levelAfter.certified.function targets caller locals temps continuation temporary memory
          allocation (GeneratedValueType · levelAfter.certified.declaration.type) state
          (.scalar (.uint32 level)) := by
  let ids := Program.GeneratedMainInlineHeader.identifiers.projection
  obtain ⟨initial, -, _, first, before, start⟩ :=
    CompleteFrom.of_found (composites := levelAfter.certified.program.composites) (code := codes)
      levelAfter.certified.input.emptyInitialWorld
  -- The cell `[5]`.
  obtain ⟨afterCell, placed⟩ := start.exists_construct (info := cons)
    (fields := [.tagged 5, .tagged 0]) (targets := [.long (taggedWord 5), .long (taggedWord 0)])
    (by unfold CertiLean.CtorReady; decide) rfl rfl (by
      intro index value target atValue atTarget
      match index with
      | 0 => cases atValue; cases atTarget; exact ⟨.tagged 5 (by decide), trivial⟩
      | 1 => cases atValue; cases atTarget; exact ⟨.tagged 0 (by decide), trivial⟩
      | _ + 2 => cases atValue)
    (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject]) (words := [])
    (bytes := []) rfl rfl
  have frontier : before.next = first.sourceNext :=
    ((start.reachedFrom fun started => started.ready ids).ready
      fun started => started.ready ids).1.1.sourceNext_eq
  -- The mark.
  obtain ⟨memory, complete⟩ := placed.exists_construct (info := mark)
    (fields := [.heap before.next])
    (targets := [.pointer (first.extend.embedding before.next) .zero])
    (by unfold CertiLean.CtorReady; decide) rfl rfl (by
      intro index value target atValue atTarget
      match index with
      | 0 =>
        cases atValue
        cases atTarget
        exact EmbeddedValueRelation.heap_iff.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_eq frontier), rfl⟩
      | _ + 1 => cases atValue)
    (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject]) (words := [])
    (bytes := [level.toUInt8, (level >>> 8).toUInt8, (level >>> 16).toUInt8,
      (level >>> 24).toUInt8, strong]) rfl rfl
  -- The arguments of the call and the run of the body.
  have listed : (((before.allocate cell).1.allocate (marked before.next level strong)).1).heap
      before.next = some cell := by
    simp [State.allocate, CertiLean.Runtime.Heap.insert]
  have lookup : (((before.allocate cell).1.allocate (marked before.next level strong)).1).heap
      (before.allocate cell).1.next = some (marked before.next level strong) := by
    simp [State.allocate, CertiLean.Runtime.Heap.insert]
  obtain ⟨typed, targets, related, casts⟩ := treeArguments
    (program := levelAfter.certified.program) (allocation := first.extend.extend)
    (memory := memory) (runtime := runtime first.extend.extend
      ((before.allocate cell).1.allocate (marked before.next level strong)).1.heap)
    (ps := levelAfter.certified.declaration.params.toList)
    (types := levelAfter.certified.function.parameters.map Prod.snd)
    (args := [.tagged 2, .heap (before.allocate cell).1.next]) rfl rfl (by
      intro value member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨trivial, _, .tagged 2 (by decide), trivial⟩
      · refine ⟨trivial, _, EmbeddedValueRelation.heap_iff.mpr ⟨?_, rfl⟩⟩
        exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_of_eq frontier)))
  obtain ⟨entryState, bodyState, bound, execution, left⟩ := level_exec listed lookup
  refine ⟨_, _, _, _, _, memory, targets, listed, lookup, complete, related, ?_⟩
  intro caller locals temps continuation temporary
  have run := levelAfter.certified.refines_reached_complete _
    (.base (provided := .none) (fun _ => rfl) _) codes _ _ _ _ _ typed bound execution
    _ _ _ _ (complete.reachedFrom fun started => started.ready ids) ⟨trivial, complete⟩ related
    casts caller locals temps continuation temporary
  rwa [left] at run

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms level_run

end CertiLeanTest.Certify.CountedScalarsRun
