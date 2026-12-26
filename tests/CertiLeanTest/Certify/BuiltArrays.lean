/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted.Trees
import CertiLean.Tactic.Certify.Built.Objects
import CertiLean.Tactic.Certify.Certify

/-!
# A certified function on an array that other owners hold too

`headAt xs i x` puts the entry of the array `xs` at `i` in place of the head of the list `x`. The
counted route certifies it, and its claim at the built memories (`EndToEnd.BuiltRuns`,
`headAt.certified.refines_built`) is applied to the array `#[5, 7]` with any count of one thread,
the index `0` and the list `[1]`.

* `head_exec`: the run of the body, which reads the array and stores in the cell of the list;
* `head_run`: from the initial memory of the program the caller makes the array by
  `lean_mk_empty_array_with_capacity` and two pushes, gives it `count` references, and makes the
  cell. The call of the C function runs back to every caller frame and returns the cell with `5` in
  it, in a memory whose heap is held again. No hypothesis is left but `0 < count < 2 ^ 31`.

The claims at `ReachedFrom` have no memory with an array of a caller, so none of them covers this
call. It is one program at one array. The claim it applies holds for every module of the route.
-/

namespace CertiLeanTest.Certify.BuiltArrays

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Runtime (State HeapObject)
open CertiLean.Source.Model (ArrayOp ForeignAnswers arrayObject intObject)

/-- Puts the entry of `xs` at `i` in place of the head of a list. -/
def headAt (xs : Array Nat) (i : Nat) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if h : i < xs.size then xs[i] :: ys else y :: ys

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headAt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms headAt.certified.refines_graph

/-- Every integer can be placed after any graph and has a target argument. -/
theorem bigArg {codes : Lean.Name → Value} {start s : CertiLean.Runtime.State}
    {reserved : Block → Prop} {w : BlockAllocation} {m : Memory.State}
    (graph : HeapGraph codes start s) (held : HeapHeld .all codes True reserved w start m)
    (i : Int) :
    ∃ layout memory word, HeapHeld .all codes True reserved layout
      (s.allocate (intObject i)).1 memory ∧ layout.ValueRelation (.heap s.next) word := by
  obtain ⟨layout, memory, _, _, _, after, _⟩ := (graph.number i).realize held
  have value : GraphValue (s.allocate (intObject i)).1 (.heap s.next) :=
    .pointer (CertiLean.Runtime.State.allocate_lookup _ _)
  obtain ⟨_, word, related⟩ := value.word after
  exact ⟨layout, memory, word, after, related⟩
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms bigArg

/-- The constructor `List.cons`. -/
def cons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The array `#[5, 7]` with one reference. -/
def entries : HeapObject := arrayObject 2 [.tagged 5, .tagged 7]

/-- The array `#[5, 7]` with `count` references. -/
def shared (count : Nat) : HeapObject := entries.withReferences (.singleThreaded count)

/-- The cell of the list `[head]`. -/
def cell (head : Nat) : HeapObject := constructorWith cons [.tagged head, .tagged 0] [] []

/-- The source primitives of the claim of `headAt`: the calls of the tables are among them, with any
relation `gives` of the answers of the foreign calls. -/
noncomputable abbrev model (gives : ForeignAnswers) : CertiLean.Runtime.Primitives :=
  (Source.Model.prims.withTablesIf (.tables gives)).closeCalls
    (List.map Closing.Input.declaration [headAt.certified.input])

/-- A step of an operation of the `Array` table is a call of the source model of the claim. -/
theorem array_call {gives : ForeignAnswers} {op : ArrayOp} {arguments : List CertiLean.Runtime.Value}
    {state later : State} {result : CertiLean.Runtime.Value}
    (step : op.Step arguments state later result) :
    (CertiLean.Runtime.model (model gives)).call op.name arguments state later result :=
  Source.closedCall_prim (.inl (.inl (.inl (.inr ⟨op, rfl, .of_step step⟩))))

/-- The run of the body of `headAt` on `#[5, 7]` with any count, `0` and an owned cell `[1]` ends
with the same cell, which holds `5`. -/
theorem head_exec {gives : ForeignAnswers} {state : State} {xs x : CertiLean.Runtime.Address}
    {count : Nat}
    (array : state.heap xs = some (shared count)) (list : state.heap x = some (cell 1)) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model (model gives)) headAt.certified.declaration.params.toList
          [.heap xs, .tagged 0, .heap x] (Source.Model.enter state) = some entryState ∧
      Exec (CertiLean.Runtime.model (model gives)) .empty entryState headAt.certified.code
        (.returned (.heap x) bodyState) ∧
      Source.Model.leave state bodyState = state.replaceObject x (cell 5) := by
  have small : ∀ {n : Nat}, n < 2 ^ 63 → ∀ state, Source.Model.NatRep state n (.tagged n) :=
    fun below _ => .inl ⟨below, rfl⟩
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_⟩
  · refine .cases rfl (congrArg (Option.map _) list) rfl ?_
    refine .letStep (.objectProjection rfl (.constructor list rfl rfl)) ?_
    -- The index is below the size of the array.
    refine .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) .nil))
      (array_call (op := .size)
        ⟨_, _, _, _, _, _, rfl, array, rfl, by decide, rfl, rfl⟩)) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (Source.closedCall_prim (CertiLean.Runtime.Primitives.withTablesIf_of_call (.tables gives)
        (Source.Model.natDecLt_contract (small (by decide) _) (small (by decide) _))))) ?_
    refine .cases rfl rfl rfl ?_
    -- The cell is not shared: its fields are taken and it goes to the first join point.
    refine .increment rfl (.taggedChecked _ _ _) ?_
    refine .joinPoint ?_
    refine .letStep (.isShared rfl (.heap list)) ?_
    refine .cases rfl rfl rfl ?_
    refine .letStep (.objectProjection rfl (.constructor list rfl rfl)) ?_
    refine .decrement rfl (.taggedChecked 0 1 rfl _) ?_
    refine .letStep (.objectProjection rfl (.constructor list rfl rfl)) ?_
    refine .decrement rfl (.taggedChecked 1 1 rfl _) ?_
    refine .jump rfl (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl ?_
    -- The entry of the array is stored in the cell, which goes to the second join point.
    refine .letStep (.fullApply
      (.cons .erased (.cons (.fvar rfl) (.cons (.fvar rfl) (.cons .erased .nil))))
      (array_call (op := .getBorrowed)
        ⟨_, _, _, _, _, _, _, _, rfl, array, rfl, by decide, rfl, trivial, rfl⟩)) ?_
    refine .increment rfl (.taggedChecked _ _ _) ?_
    refine .joinPoint ?_
    refine .cases rfl rfl rfl ?_
    refine .objectSet rfl (.fvar rfl) (.constructor list rfl (by decide) trivial) ?_
    refine .jump rfl (.cons (.fvar rfl) .nil) rfl ?_
    exact .return rfl
  · rfl

/-- The parts of the objects that the claim of `headAt` asks. -/
abbrev need : RouteNeeds :=
  { drops := true, closures := false, tags := true, scalars := false, arrays := true }

/-- The runtime interface of the claim of `headAt` at the world `entry` and the heap `entryHeap` of
its caller, with the answers `gives` of the foreign calls. -/
noncomputable abbrev runtime (gives : ForeignAnswers) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Concrete.Runtime.Interface :=
  contractArrayRuntimeOver
    (externBase (.tables gives) (routeBase headAt.certified.program)
      (MpzGhost.withMalloc entry entryHeap).headed)
    (MpzGhost.withMalloc entry entryHeap).headed

/-- **A closed instance of the claim at the built memories: an array with any number of
references.** From the initial memory of the program of `headAt` a caller makes the array `#[5, 7]`,
gives it `count` references, and makes the cell `[1]`. The call of the C function `headAt` on the
array, `0` and the cell runs back to the caller, from every caller frame, and returns the same cell,
with `5` in place of `1`. The heap is held after the call too, in the parts that the claim asks. -/
theorem head_run (gives : ForeignAnswers) (codes : Name → Value) {count : Nat} (positive : 0 < count)
    (bound : count < 2 ^ 31) :
    ∃ (state : State) (xs x : CertiLean.Runtime.Address) (allocation : BlockAllocation)
      (memory : Memory.State) (targets : List Value),
      state.heap xs = some (shared count) ∧ state.heap x = some (cell 1) ∧
      HeapHeld .all codes True (fun _ => False) allocation state memory ∧
      allocation.ArgumentsRelation [.heap xs, .tagged 0, .heap x] targets ∧
      ∀ caller locals temps continuation temporary, ∃ word finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel headAt.certified.program (runtime gives allocation state.heap))
          (Clight1FunctionEntry headAt.certified.program (runtime gives allocation state.heap))
          (.calling (.internal headAt.certified.function) targets
            (.call (some temporary) caller locals temps continuation) memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporary word) finalMemory) ∧
        finalAllocation.ValueRelation (.heap x) word ∧
        HeapHeld need codes (RouteStrings headAt.certified.program)
          (fun _ => False) finalAllocation (state.replaceObject x (cell 5)) finalMemory := by
  obtain ⟨initial, found, address, first, objects, world⟩ :=
    headAt.certified.input.emptyInitialWorld
  have started : StaticStart headAt.certified.program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, found, world, fun _ => False.elim, rfl⟩
  have boxed : ∀ (world : BlockAllocation) {n : Nat}, n < 2 ^ 63 →
      world.ValueRelation (.tagged n) (.long (taggedWord n)) := fun _ _ below =>
    ⟨.tagged _ below, trivial⟩
  -- The array `#[5, 7]`, and its count.
  obtain ⟨_, -, afterArray⟩ := (started.heapHeld (need := .all) (code := codes) (strings := True))
    |>.exists_array (capacity := 2) (elements := [.tagged 5, .tagged 7])
      (by unfold Source.Model.CapacityFits; decide) (Nat.le_refl 2)
      (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject])
      (.cons (boxed _ (by decide)) (.cons (boxed _ (by decide)) .nil))
  obtain ⟨_, -, afterCount⟩ := afterArray.exists_count
    (address := (GroundStatics.initialSourceOf first.sourceNext objects).next)
    (object := entries) (CertiLean.Runtime.Heap.insert_self _ _ _) rfl positive bound
  -- The cell `[1]`.
  obtain ⟨memory, -, held⟩ := afterCount.exists_constructor (info := cons)
    (fields := [.tagged 1, .tagged 0]) (by unfold CertiLean.CtorReady; decide) rfl
    (.cons (boxed _ (by decide)) (.cons (boxed _ (by decide)) .nil))
    (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject]) (words := [])
    (bytes := []) rfl rfl
  obtain ⟨state, placed, held⟩ : ∃ state,
      state = ((((GroundStatics.initialSourceOf first.sourceNext objects).allocate
        entries).1.replaceObject first.sourceNext (shared count)).allocate (cell 1)).1 ∧
      HeapHeld .all codes True (fun _ => False) first.extend.extend state memory := ⟨_, rfl, held⟩
  -- The arguments of the call and the run of the body.
  have array : state.heap first.sourceNext = some (shared count) := by
    subst placed
    simp [State.allocate, State.replaceObject, CertiLean.Runtime.Heap.insert,
      GroundStatics.initialSourceOf]
  have list : state.heap (first.sourceNext + 1) = some (cell 1) := by
    subst placed
    simp [State.allocate, State.replaceObject, CertiLean.Runtime.Heap.insert,
      GroundStatics.initialSourceOf]
  obtain ⟨typed, targets, related, casts⟩ := treeArguments
    (program := headAt.certified.program) (memory := memory)
    (runtime := runtime gives first.extend.extend state.heap)
    (ps := headAt.certified.declaration.params.toList)
    (types := headAt.certified.function.parameters.map Prod.snd)
    (args := [.heap first.sourceNext, .tagged 0, .heap (first.sourceNext + 1)]) rfl rfl (by
      intro value member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact ⟨trivial, _, held.pointer array⟩
      · exact ⟨trivial, _, boxed _ (by decide)⟩
      · exact ⟨trivial, _, held.pointer list⟩)
  obtain ⟨entryState, bodyState, entered, execution, left⟩ := head_exec array list
  refine ⟨state, _, _, _, memory, targets, array, list, held, related, ?_⟩
  intro caller locals temps continuation temporary
  obtain ⟨word, finalMemory, finalAllocation, traces, steps, -, -, -, final, value, -⟩ :=
    headAt.certified.refines_built gives _ (.base (fun _ => rfl) _) codes _ _ _ _ _ typed entered execution _ _ _ _
      ⟨held.of_all, trivial⟩ related casts caller locals temps continuation temporary
  rw [left] at final
  exact ⟨word, finalMemory, finalAllocation, traces, steps, value, final.1⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms head_run

end CertiLeanTest.Certify.BuiltArrays
