/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ColdMark
import CertiLean.EndToEnd.Contract.HeaderWarmShapedInitial
import CertiLeanTest.Certify.OnceInitObject

/-!
# A cold read of an object once cell, run from the initial memory

The claims of the once route for `withBig` (tests/CertiLeanTest/Certify/OnceInitObject.lean)
quantify over the source runs `EndToEnd.ClosedInitRun` of the body of its closed term
`withBig._closed_0`. This file shows, for that one example, that the claims are not vacuous:

* `closedRun`: from every source state the body of `_closed_0` runs (two `Nat` literals and the
  constructor `Prod.mk`) and returns the new pair at the next free address, so `ClosedInitRun` is
  inhabited at every state;
* `initCall`: by `init_refines` (`ObjectInitRefines`), that run is a run of the C initializer of
  the cell from every state (`ClightCallRun`);
* `bodyRun`: from every state the body of `withBig`, on the argument `0`, runs with its cell empty:
  the read of `_closed_0` is a cold read (`withOnceCells`) that runs the initializer and marks the
  pair persistent (`ObjectInitRefines.coldRead`, which holds for every program), then the
  persistent increment and the result pair;
* `coldCall`: by `refines_initial_closed`, the program has an initial memory from which the C
  function of `withBig` called on `lean_box(0)` returns to every caller frame a word related to a
  heap object;
* `bigWarm`: in the world of `refines_initial_closed`, where the cell is cold, allocating the
  big-number object `3000000000` and storing its pointer into the slot makes the cell warm
  (`OnceStatics.warm_of_coldObjectStores`, by
  `AllocationStateRelation.allocateNonConstructorObjects`), so the premises of both hold at a real
  table with a cold cell. The stored object is not the result of the cell's initializer, which is
  the constructor object of the pair `(3000000000, 1)` (`closedPair`), outside these lemmas, which
  take non-constructor objects, and its block is the one-byte block of
  `ObjectAllocationMemory.exists_transition`, with no byte of the object: `bigWarm` shows only
  that the table of the cell can be warm at some valid object, not the cell that its initializer
  makes warm.

The runs are built by `Exec` constructors step by step; every result covers this one example.

`sevenKeeps` is an instance of the premise `KeepsReach` of `withOnceCells_cellsReach` and
`constructorsCheck_reach_cold` (both for every program, through `onceInitsAt_cold`): one empty
cell `seven` whose initializer returns `lean_box(7)`; `sevenRun` is a run of the body `let x := seven; return x` at
those primitives, and `sevenReach` the reach of its result by `constructorsCheck_reach_cold`.
`closedKeeps` is the same premise at the initializer of `withBig._closed_0`
(`ClosedInitRun.keepsReach`), and `bigReadReach` the reach of every run of a read of that cell.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLeanTest.Certify.OnceInitObject

namespace CertiLeanTest.Certify.OnceColdRun

/-- The constructor `Prod.mk` of the closed pair `(3000000000, 1)`. -/
def pairCtor : CtorInfo := { name := `Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

/-- The heap object of the closed pair `(3000000000, 1)` as its initializer allocates it. -/
abbrev closedPair : CertiLean.Runtime.HeapObject :=
  CertiLean.Runtime.HeapObject.initialConstructor pairCtor [.tagged 3000000000, .tagged 1]

/-- The source run of the closed term `withBig._closed_0` from every state `state`: it ends in
`Source.Model.leave state body` for some final state `body` of the body, returns the address
`state.next`, and the heap of `body` holds the pair there. -/
theorem closedRun (state : CertiLean.Runtime.State) :
    ∃ body,
      ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
        withBig.certified.init._closed_0.certified.input.code state (Source.Model.leave state body)
        (.heap state.next) ∧
      body.heap state.next = some closedPair := by
  have run : ∃ body,
      Exec (CertiLean.Runtime.model
          (Source.Model.prims.closeCalls [withBig.certified.init._closed_0.certified.input.declaration]))
        .empty (Source.Model.enter state) withBig.certified.init._closed_0.certified.input.code
        (.returned (.heap state.next) body) ∧
      body.heap state.next = some closedPair := by
    apply Exists.intro
    apply And.intro
    · apply Exec.letStep
      · exact .literal (CertiLean.Runtime.LiteralEvaluation.natImmediate (by decide))
      apply Exec.letStep
      · exact .literal (CertiLean.Runtime.LiteralEvaluation.natImmediate (by decide))
      apply Exec.letStep
      · apply EvalLet.constructor
        · exact .cons (.fvar rfl) (.cons (.fvar rfl) .nil)
        · show CertiLean.Runtime.ConstructorAllocation pairCtor _ _ _ _
          exact (CertiLean.Runtime.ConstructorAllocation.reference_iff (info := pairCtor) rfl).2 rfl
      apply Exec.return
      rfl
    · exact CertiLean.Runtime.Heap.insert_self _ _ _
  obtain ⟨body, exec, found⟩ := run
  exact ⟨body, ⟨body, exec, rfl⟩, found⟩

/-- The C initializer of the cell of `withBig._closed_0` runs from every state: the source run
of `closedRun` is a run of its call with no argument (`ClightCallRun`, by `init_refines`). -/
theorem initCall (state : CertiLean.Runtime.State) :
    ∃ body,
      ClightCallRun withBig.certified.init._closed_0.certified.input.program
        (dispatcher withBig.certified.init._closed_0.certified.input.program) dispatcherIds
        withBig.certified.init._closed_0.certified.input.function (fun _ => True) [] state
        (Source.Model.leave state body) (.heap state.next) := by
  obtain ⟨body, run, -⟩ := closedRun state
  exact ⟨body, (withBig.certified.init._closed_0.certified.init_refines.2 run).1⟩

/-- The source initializers of the cell of `withBig._closed_0`: the runs of `closedRun`. -/
abbrev coldInits :=
  onceInitsAt `CertiLeanTest.Certify.OnceInitObject.withBig._closed_0
    (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
      withBig.certified.init._closed_0.certified.input.code)

/-- The source run of the body of `withBig` on the argument `0` from every state, with every
cell empty: the read of `_closed_0` is the cold read that `ObjectInitRefines.coldRead` gives after
the run of `closedRun`; the run returns a heap object. -/
theorem bodyRun (state : CertiLean.Runtime.State) :
    ∃ address bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells (fun _ => none) coldInits).closeCalls
            [withBig.certified.declaration]))
        .empty ((Source.Model.enter state).write ⟨.num `_uniq 4⟩ (.tagged 0)) withBig.certified.code
        (.returned (.heap address) bodyState) := by
  obtain ⟨closedBody, run, -⟩ :=
    closedRun ((Source.Model.enter state).write ⟨.num `_uniq 4⟩ (.tagged 0))
  obtain ⟨marked, read, sameLocals⟩ :=
    withBig.certified.init._closed_0.certified.init_refines.coldRead run
  cases marked
  dsimp only at sameLocals
  subst sameLocals
  apply Exists.intro
  apply Exists.intro
  apply Exec.letStep
  · apply EvalLet.fullApply EvalArgs.nil
    apply Source.closedCall_prim
    rw [CertiLean.Runtime.Primitives.withOnceCells_call_cold
      (init := ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
        withBig.certified.init._closed_0.certified.input.code) rfl (by simp [onceInitsAt])]
    exact ⟨rfl, read⟩
  apply Exec.increment
  · rfl
  · exact .persistent _ _ _ _
  apply Exec.letStep
  · apply EvalLet.constructor
    · exact .cons (.fvar (by rfl)) (.cons (.fvar (by rfl)) .nil)
    · show CertiLean.Runtime.ConstructorAllocation pairCtor _ _ _ _
      exact (CertiLean.Runtime.ConstructorAllocation.reference_iff (info := pairCtor) rfl).2 rfl
  apply Exec.return
  rfl

/-- The cold call of `withBig` from the initial memory: by `refines_initial_closed` at the stored
object `.heap 0` and `bodyRun`, the program has an initial memory from which the C function of
`withBig`, called on `lean_box(0)` from every caller frame, returns to that frame with a word in the
result temporary that some world relates to a heap object. -/
theorem coldCall :
    ∃ memory, Global.initialMemory withBig.certified.program.input = some memory ∧
      ∀ (caller : Clight.Function)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel withBig.certified.program (onceColdDispatcher withBig.certified.program)))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel withBig.certified.program (onceColdDispatcher withBig.certified.program)))
        (continuation : ClightSemantics.Continuation
          (clightModel withBig.certified.program (onceColdDispatcher withBig.certified.program)))
        (temporary : Clight.Ident),
      ∃ resultValue finalMemory traces,
        ClightSemantics.Steps
          (clightModel withBig.certified.program (onceColdDispatcher withBig.certified.program))
          (Clight1FunctionEntry withBig.certified.program (onceColdDispatcher withBig.certified.program))
          (.calling (.internal withBig.certified.function) [.long (taggedWord 0)]
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        ∃ (address : CertiLean.Runtime.Address) (finalAllocation : BlockAllocation),
          finalAllocation.ValueRelation (.heap address) resultValue := by
  obtain ⟨memory, initial, reserved, allocation, valid, symbols, -, ⟨state, related⟩, coldWarm,
    claim⟩ := withBig.certified.refines_initial_closed (fun _ => .heap 0) (.heap 0 _ rfl) trivial
  refine ⟨memory, initial, fun caller callerLocals callerTemps continuation temporary => ?_⟩
  obtain ⟨address, bodyState, exec⟩ := bodyRun state
  have typed : ParametersTyped withBig.certified.declaration.params.toList [.tagged 0] :=
    .cons (.tagged 0 _ (by rfl)) .nil
  have relation : allocation.ArgumentsRelation [.tagged 0] [.long (taggedWord 0)] :=
    Source.Claim.argumentsRelation_immediates allocation [.tagged 0]
      (fun argument member => by
        obtain rfl := List.mem_singleton.mp member
        show 0 < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64
        decide)
  obtain ⟨locals, ready⟩ :=
    withBig.certified.ready.toCalleeEntryReady.parametersReady (by decide)
  have casted := argumentsCasted_of_calleeParametersReady
    (program := withBig.certified.program) (runtime := onceColdDispatcher withBig.certified.program)
    (memory := memory) ready typed relation
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, -, -, result, -⟩ :=
    claim (fun _ => none) (fun _ none => by cases none) [.tagged 0] state _ _ bodyState typed rfl
      exec reserved allocation memory [.long (taggedWord 0)] caller callerLocals callerTemps
      continuation temporary related valid symbols coldWarm (fun _ _ none => by cases none)
      relation casted
  exact ⟨resultValue, finalMemory, traces, steps, address, finalAllocation, result⟩

/-- The once cell of `withBig._closed_0` warm at a big number, from the initial memory: in the
world of `refines_initial_closed`, where the cell is cold, allocating the big-number object
`3000000000` (`HeapObject.initialMPZ`) and storing its pointer into the slot of the cell
(`OnceStatics.warm_of_coldObjectStores`) gives a world related to a source state that holds the
object at the stored pointer, and a memory, equal to the memory of that world outside the blocks
of the cell, in which the cell is warm. The object is a witness that the table of the cell can be
warm, not the value of the cell: its initializer returns the constructor object of the pair
`(3000000000, 1)` (`closedPair`), which `warm_of_coldObjectStores` does not cover. Nor is the
block of the object a runtime allocation: it is the fresh one-byte block of
`ObjectAllocationMemory.exists_transition`, which holds no byte of the object. -/
theorem bigWarm :
    ∃ (slot cell : Clight.Ident) (memory : Memory.State),
      Global.initialMemory withBig.certified.program.input = some memory ∧
      ∃ (reserved : Block → Prop) (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
        (objectMemory warmMemory : Memory.State) (stored : Name → SourceValue)
        (address : CertiLean.Runtime.Address),
        AllocationStateRelation dispatcherIds reserved allocation source objectMemory ∧
        stored `CertiLeanTest.Certify.OnceInitObject.withBig._closed_0 = .heap address ∧
        source.heap address = some (CertiLean.Runtime.HeapObject.initialMPZ 3000000000) ∧
        (OnceStatics.mk [(`CertiLeanTest.Certify.OnceInitObject.withBig._closed_0, slot, cell)]
          stored).Warm withBig.certified.program.input reserved allocation warmMemory ∧
        ∀ block, ¬ OnceStatics.CellBlock withBig.certified.program.input
          [(`CertiLeanTest.Certify.OnceInitObject.withBig._closed_0, slot, cell)] block →
          objectMemory.AgreesAt warmMemory block := by
  obtain ⟨memory, initial, reserved, allocation, valid, -, -, ⟨state, related⟩, coldWarm, -⟩ :=
    withBig.certified.refines_initial_closed (fun _ => .heap 0) (.heap 0 _ rfl) trivial
  obtain ⟨finalAllocation, source, objectMemory, stored, finalRelated, -, -, -, placed,
      warmMemory, warm, -, agrees⟩ :=
    OnceStatics.warm_of_coldObjectStores coldWarm (fun _ _ => rfl) (by decide) related valid
      (fun _ => CertiLean.Runtime.HeapObject.initialMPZ 3000000000)
      (fun _ _ => CertiLean.Runtime.HeapObject.initialMPZ_valid 3000000000)
      (fun _ _ _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialMPZ])
  obtain ⟨address, storedAt, held⟩ := placed _ (List.mem_singleton_self _)
  exact ⟨_, _, memory, initial, reserved, finalAllocation, source, objectMemory, warmMemory, stored,
    address, finalRelated, storedAt, held, warm, agrees⟩

/-- The initializer that returns `lean_box(7)` and changes nothing. -/
def boxSeven : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop :=
  fun before after value => after = before ∧ value = .tagged 7

/-- `boxSeven` satisfies `KeepsReach`. -/
theorem sevenKeeps : KeepsReach boxSeven := by
  rintro before after value ⟨rfl, rfl⟩
  exact ⟨rfl, fun _ reach => reach, .tagged 7⟩

/-- The body `let x := seven; return x`, a cold read of the cell `seven`. -/
def sevenCode : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.object, .fap `seven #[]⟩ (.return ⟨`x⟩)

/-- `constructorsCheck` accepts `sevenCode` at the cell `seven`. -/
theorem sevenChecked : constructorsCheck [`seven] [] sevenCode = true := rfl

/-- A run of `sevenCode` from every state at the primitives of the empty table with the cell
`seven`: the cold read runs `boxSeven` and marks `lean_box(7)`, and the body returns it. -/
theorem sevenRun (state : CertiLean.Runtime.State) :
    Exec (CertiLean.Runtime.model
        (Source.Model.prims.withOnceCells (fun _ => none) (onceInitsAt `seven boxSeven)))
      .empty state sevenCode
      (.returned (.tagged 7) (state.write ⟨`x⟩ (.tagged 7))) := by
  apply Exec.letStep
  · apply EvalLet.fullApply EvalArgs.nil
    have cold := CertiLean.Runtime.Primitives.withOnceCells_call_cold
      (primitives := Source.Model.prims) (cells := fun _ => none)
      (inits := onceInitsAt `seven boxSeven) (name := `seven) (init := boxSeven) rfl
      (by simp [onceInitsAt])
    show (Source.Model.prims.withOnceCells (fun _ => none) (onceInitsAt `seven boxSeven)).call
      `seven [] state _ _
    rw [cold]
    exact ⟨rfl, .initial ⟨rfl, rfl⟩ (.tail (.tagged 7 [] state) (.refl [] state))⟩
  apply Exec.return
  rfl

/-- The reach of the result of `sevenRun` by `constructorsCheck_reach_cold`. -/
theorem sevenReach (state : CertiLean.Runtime.State) :
    ConstructorReach (state.write ⟨`x⟩ (.tagged 7)).heap (.tagged 7) :=
  constructorsCheck_reach_cold rfl rfl (onceInitsAt_cold sevenKeeps) (sevenRun state) sevenChecked

/-- The source runs of the closed term `withBig._closed_0` keep the locals and the constructor
reach and return a constructor-reach value (`ClosedInitRun.keepsReach`, for every closed term):
an instance of the premise `KeepsReach` of `withOnceCells_cellsReach` at a real initializer. -/
theorem closedKeeps :
    KeepsReach (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
      withBig.certified.init._closed_0.certified.input.code) :=
  ClosedInitRun.keepsReach rfl

/-- The body `let x := withBig._closed_0; return x`, a read of the cell of the closed term. -/
def bigReadCode : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.object, .fap `withBig._closed_0 #[]⟩ (.return ⟨`x⟩)

/-- Every run of `bigReadCode` at the primitives of the empty table whose cell
`withBig._closed_0` has the source runs of that closed term as initializer returns a value that
reaches only constructors: `constructorsCheck_reach_cold` with the premise `closedKeeps`. -/
theorem bigReadReach {state final : CertiLean.Runtime.State} {result : SourceValue}
    (exec : Exec (CertiLean.Runtime.model
        (Source.Model.prims.withOnceCells (fun _ => none) (onceInitsAt `withBig._closed_0
          (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
            withBig.certified.init._closed_0.certified.input.code))))
      .empty state bigReadCode (.returned result final)) :
    ConstructorReach final.heap result :=
  constructorsCheck_reach_cold rfl rfl (onceInitsAt_cold closedKeeps) exec rfl

/-- info: #assert_axioms: checked 12, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms closedRun initCall bodyRun coldCall bigWarm sevenKeeps sevenRun sevenReach
  closedKeeps bigReadReach OnceStatics.warm_of_coldObjectStores
  AllocationStateRelation.allocateNonConstructorObjects

end CertiLeanTest.Certify.OnceColdRun
