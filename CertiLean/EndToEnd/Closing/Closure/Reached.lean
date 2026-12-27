/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.HeapPlaced
public import CertiLean.EndToEnd.Closing.Closure.OwnedInitial

/-!
# The closure claims at reached memories

Each closure claim with its initial witness (`ModuleEntryClosureOwnedInitialRefines`,
`ModuleEntryClosureCountedInitialRefines`, `ModuleEntryClosureSpinesInitialRefines`) concludes a
`ClightCallRunAt` whose caller conditions (the counts `WithCounts 0` and
`EmbeddedClosureHeapRelation`) are premises at the memory of a caller. This module states each of
the three claims together with the same run from every memory reached from the initial memory by
emitted closure placements and emitted constructor objects with their field stores
(`ClosureEntryReached`), where those caller conditions are proved (`ClosureReachedRun.of_callRun`).
`ClosureEntryReached` is a restricted class of construction histories, not every memory an execution
reaches: it has no reference-count increment, no call of other emitted code and no big-number,
string or array allocation, and every object in it has the count 1. The memory invariants below are
derived under this restriction.

* `ModuleEntryClosureOwnedReachedRefines`, `ModuleEntryClosureCountedReachedRefines` and
  `ModuleEntryClosureSpinesReachedRefines`: the claim with its initial witness, and the run at the
  actual arguments, source state and entry call of the claim from every reached memory, with no
  further premise on that memory;
* `….reachedRefines`: each claim with its initial witness gives the stronger claim, for every
  program, function and body (the owned and spine forms at every room with `1 + room < 2 ^ 31`);
* `ClosureEntryReached.heap_singleThreaded_one`, `ClosureEntryReached.countsFit` and
  `ClosureEntryReached.singleThreaded_below`: every object of the source heap of a reached state
  (a placed closure or a constructor object) has the count 1 and lies below its frontier;
* `ClosureEntryReached.sharedValues_noObject`: the premise `SharedValues` of the owned and spine claims holds at a
  reached state only of arguments without an object, so there it excludes every call with a closure in such a parameter;
* `ClosureEntryReached.of_found`: the initial memory of every program with an initial world of no
  statics (every closing input) is reached, so the run holds from that memory.

The claims at reached memories keep the source premises of the claim on the arguments
(`ArgumentsReady`, the tag discriminants, `SharedValues` and, for spines, `ParametersSpines`). The
premise on the counts, `CountsFit room`, holds at every reached source state when
`1 + room < 2 ^ 31` (`ClosureEntryReached.countsFit`): every object there, a placed closure or a
constructor object, has the count 1 (`ClosureEntryReached.heap_singleThreaded_one`). So the owned
and spine claims at reached memories do not take it, and their `reachedRefines` take the bound
instead, which the kernel decides at the numeral room of a certified claim
(`ClosureEntryReached.room_fits`). Memories reached through other emitted code are not covered, so
the first conjunct (the claim from every caller memory under the caller conditions) stays as it is.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **Every object of a reached source state has count one.** In every source state reached from the
initial memory by emitted closure placements and constructor objects (`ClosureEntryReached`), every
object of the heap has the single-threaded count 1 and lies below the frontier: the initial world
has no static, so its source heap is empty, and each step allocates one closure
(`HeapObject.initialClosure`) or one constructor object (`HeapObject.initialConstructor`) at the
frontier, or sets a scalar field of an object, which keeps its header. For every program and code
map. -/
theorem ClosureEntryReached.heap_singleThreaded_one {program : CheckedProgram}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (reached : ClosureEntryReached program code allocation state memory) :
    ∀ address object, state.heap address = some object →
      object.header.references = .singleThreaded 1 ∧ address < state.next := by
  induction reached with
  | @initial memory address allocation objects _ world =>
      intro source object lookup
      simp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · next below =>
          obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
          cases member
      · cases lookup
  | @place allocation state _ _ _ function arity fixedArgs _ _ _ _ _ _ _ _ _ _ _ _ heap =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
          CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        exact ⟨rfl, Nat.lt_succ_self _⟩
      · simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
          CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh] at lookup
        obtain ⟨count, below⟩ := heap address object lookup
        exact ⟨count, Nat.lt_succ_of_lt below⟩
  | @construct allocation state _ _ info fields _ _ _ _ _ _ _ _ heap =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_self,
          Option.some.injEq] at lookup
        subst lookup
        exact ⟨rfl, Nat.lt_succ_self _⟩
      · simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh]
          at lookup
        obtain ⟨count, below⟩ := heap address object lookup
        exact ⟨count, Nat.lt_succ_of_lt below⟩
  | setScalar _ step heap =>
      intro address object lookup
      rw [step.next_eq]
      rcases step.object_cases lookup with old | ⟨_, _, _, _, _, _, old, header, _, _⟩
      · exact heap address object old
      · exact header ▸ heap address _ old

/-- **Reached source states have room for the increments of a claim.** In every source state reached
from the initial memory by emitted closure placements and constructor objects
(`ClosureEntryReached`), every count has room for increments by `room` in total (`CountsFit room`)
when `1 + room < 2 ^ 31`: every count is the single-threaded count 1
(`ClosureEntryReached.heap_singleThreaded_one`). For every program, code map and room. -/
theorem ClosureEntryReached.countsFit {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) {room : Nat}
    (fits : 1 + room < 2 ^ 31) : CountsFit room state := by
  intro address object lookup
  rw [(reached.heap_singleThreaded_one address object lookup).1]
  exact fits

/-- **No object of a reached source state is shared.** `SharedValues values state` asks that every object which `values`
names has a saturated count or one above the number of times that `values` names it. In a source state reached from the
initial memory by emitted closure placements and constructor objects (`ClosureEntryReached`) every count is 1
(`ClosureEntryReached.heap_singleThreaded_one`), and `values` names each of its objects at least once. So the premise
holds there only of values without an object, and a closure claim that has it says nothing of a call with one from a
reached memory. For every program, code map and list of values. -/
theorem ClosureEntryReached.sharedValues_noObject {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory)
    {values : List CertiLean.Runtime.Value} (shared : CertiLean.Runtime.SharedValues values state)
    (address : CertiLean.Runtime.Address) : .heap address ∉ values := by
  intro named
  obtain ⟨object, lookup, _, count⟩ := shared address named
  have one := (reached.heap_singleThreaded_one address object lookup).1
  rcases count with stuck | ⟨references, single, below⟩
  · exact nomatch stuck.symm.trans one
  · have same : references = 1 := by simpa using single.symm.trans one
    have := List.count_pos_iff.mpr named
    omega

/-- The bound of `ClosureEntryReached.countsFit` from the Boolean test `Nat.blt room (2 ^ 31 - 1)`,
which the kernel decides at a numeral `room`. -/
theorem ClosureEntryReached.room_fits {room : Nat} (fits : Nat.blt room (2 ^ 31 - 1) = true) :
    1 + room < 2 ^ 31 := by
  have below : room + 1 ≤ 2 ^ 31 - 1 := Nat.le_of_ble_eq_true fits
  have power : (2 : Nat) ^ 31 = 2147483648 := rfl
  rw [power] at below ⊢
  omega

/-- **Reached source states are single-threaded and below their frontier.** Every source state
reached from the initial memory by emitted closure placements and constructor objects
(`ClosureEntryReached`) has only single-threaded objects, all below its frontier, so it meets
`State.SingleThreadedHeap` and `State.HeapBelowNext`. For every program and code map. -/
theorem ClosureEntryReached.singleThreaded_below {program : CheckedProgram}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (reached : ClosureEntryReached program code allocation state memory) :
    state.SingleThreadedHeap ∧ state.HeapBelowNext :=
  ⟨fun address object lookup => ⟨1, (reached.heap_singleThreaded_one address object lookup).1⟩,
    fun address object lookup => (reached.heap_singleThreaded_one address object lookup).2⟩

/--
`ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P function declaration
body code keep tagged shared room closures applyClosure`: the closure-owned claim with its initial
witness (`ModuleEntryClosureOwnedInitialRefines`), and, at every source run of `body` that meets the
source premises of the claim on its arguments, the Clight call of `function` from every memory
reached from the initial memory by emitted closure placements and constructor objects
(`ClosureReachedRun`), with no further premise on that memory or on the counts of the source state
(`CountsFit`).
-/
def ModuleEntryClosureOwnedReachedRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureOwnedInitialRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure ∧
    ∀ arguments state entryState result bodyState,
      CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList arguments)
          state closures →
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

/-- **The closure-owned claim at reached memories.** `ModuleEntryClosureOwnedInitialRefines` gives
`ModuleEntryClosureOwnedReachedRefines` at every room with `1 + room < 2 ^ 31`, by
`ModuleEntryClosureOwnedRefinesAt.reached` and `ClosureEntryReached.countsFit`. For every program,
function and body. -/
theorem ModuleEntryClosureOwnedInitialRefines.reachedRefines {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {body : Code .impure} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {room : Nat} {closures : Bool}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : ModuleEntryClosureOwnedInitialRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure)
    (fits : 1 + room < 2 ^ 31) :
    ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure := by
  refine ⟨refines, ?_⟩
  intro _ _ _ _ _ ready discriminants shared typed bound execution allocation memory
    argumentValues reached
  exact refines.2.reached ready (reached.countsFit fits) discriminants shared typed bound execution
    allocation memory argumentValues reached

/--
`ModuleEntryClosureCountedReachedRefines program runtime projectionIds globals P function
declaration body code applyClosure`: the counted closure claim with its initial witness
(`ModuleEntryClosureCountedInitialRefines`), and, at every typed source run of `body`, the Clight
call of `function` from every memory reached from the initial memory by emitted closure placements
and constructor objects (`ClosureReachedRun`), with no further premise on that memory.
-/
def ModuleEntryClosureCountedReachedRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureCountedInitialRefines program runtime projectionIds globals P function
      declaration body code applyClosure ∧
    ∀ arguments state entryState result bodyState,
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

/-- **The counted closure claim at reached memories.** `ModuleEntryClosureCountedInitialRefines`
gives `ModuleEntryClosureCountedReachedRefines`, by `ClosureReachedRun.of_callRun`. For every
program, function and body. -/
theorem ModuleEntryClosureCountedInitialRefines.reachedRefines {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {body : Code .impure} {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : ModuleEntryClosureCountedInitialRefines program runtime projectionIds globals P
      function declaration body code applyClosure) :
    ModuleEntryClosureCountedReachedRefines program runtime projectionIds globals P function
      declaration body code applyClosure :=
  ⟨refines, fun arguments state entryState result bodyState typed bound execution =>
    .of_callRun (refines.2 arguments state entryState result bodyState typed bound execution)⟩

/--
`ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P function declaration
body code keep tagged shared spines room closures applyClosure`: the closure claim at spine
arguments with its initial witness (`ModuleEntryClosureSpinesInitialRefines`), and, at every source
run of `body` that meets the source premises of the claim on its arguments, the Clight call of
`function` from every memory reached from the initial memory by emitted closure placements and
constructor objects (`ClosureReachedRun`), with no further premise on that memory or on the counts
of the source state.
-/
def ModuleEntryClosureSpinesReachedRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureSpinesInitialRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure ∧
    ∀ arguments state entryState result bodyState,
      CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList arguments)
          state closures →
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
        state (Source.Model.leave state bodyState) result

/-- **The spine closure claim at reached memories.** `ModuleEntryClosureSpinesInitialRefines` gives
`ModuleEntryClosureSpinesReachedRefines` at every room with `1 + room < 2 ^ 31`, by
`ClosureReachedRun.of_callRun` and `ClosureEntryReached.countsFit`. For every program, function and
body. -/
theorem ModuleEntryClosureSpinesInitialRefines.reachedRefines {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {body : Code .impure} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {spines : List (FVarId × List Nat)} {room : Nat}
    {closures : Bool}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : ModuleEntryClosureSpinesInitialRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure)
    (fits : 1 + room < 2 ^ 31) :
    ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure := by
  refine ⟨refines, ?_⟩
  intro arguments state entryState result bodyState ready discriminants shared spinesReady typed
    bound execution allocation memory argumentValues reached
  exact ClosureReachedRun.of_callRun (refines.2 arguments state entryState result bodyState ready
    (reached.countsFit fits) discriminants shared spinesReady typed bound execution) allocation
    memory argumentValues reached

/-- **The initial memory is reached.** A program with an initial world of no statics
(`GroundValueInitialWorld … [] [] []`, which every closing input has by
`Closing.Input.emptyInitialWorld`) has, for every code map, a world and source state at which its
initial memory is reached (`ClosureEntryReached.initial`). So each claim at reached memories states
the run from the initial memory of the program, with no further premise on that memory. For every
program. -/
theorem ClosureEntryReached.of_found {program : CheckedProgram}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (code : Name → Value) :
    ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ allocation state, ClosureEntryReached program code allocation state memory := by
  obtain ⟨memory, initialized, _, allocation, _, world⟩ := found
  exact ⟨memory, initialized, allocation, _, .initial initialized world⟩

end CertiLean.EndToEnd
