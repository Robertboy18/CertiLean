/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureRootsReached
import CertiLean.Simulation.Concrete.Body.RunTarget
import CertiLean.Simulation.Concrete.Closure.Restart

/-!
# Closure calls at shared arguments built from the initial memory

`ClosureRootsReached` (`EndToEnd/Closing/ClosureRootsReached.lean`) holds the values that the
caller owns after emitted allocations from the initial memory, every object with the count 1.
A caller that passes a value while it keeps another name of it first increments it: the emitted
`lean_inc` (or `lean_inc_n`) of a value that its roots reach. This module adds these increments,
for every program:

* `ClosureSharedReached projectionIds program code closures increments allocation state memory
  roots`: the world, source state and memory of some roots (`roots`), followed by emitted increments
  of values that the roots reach, each paired with its count write (`share`), the roots holding a
  new name of the value for each increment, any part of the roots dropped (`sub`), and constructor
  objects and closures allocated after increments, from fields and fixed arguments that the roots
  hold (`construct`, `place`), non-final decrements of a root (`drop`), final decrements of a root
  with the `lean_del_core` cascade (`free`), and returns of calls, recorded abstractly: the step
  holds no function, source call execution or Clight execution between the two memories, only a
  source return that keeps the other roots ready beside the result, counts that grow by at most
  `extra`, and a destination memory whose caller conditions at `projectionIds` it assumes
  (`returned`; the Clight steps of a call come from the claim runs,
  `ClosureSharedReached.exists_call` and `ModuleEntryClosureSpinesRefinesTo.sharedReturn`;
  `ClosureSharedReached.called` for a call that releases its arguments and returns a scalar,
  `ClosureSharedReached.calledReady` for a call of a relation whose calls keep worklists ready,
  `CallsKeepReady`, and `ClosureSharedReached.applied` for a closure application of a relation that
  keeps worklists ready, `ApplicationsKeepReady`, both with released closures, and
  `ClosureSharedReached.calledRun` for a call of a relation whose runs keep their caller's counted
  frame, `RunCallsKeep`, without released closures, and `ClosureSharedReached.calledSingle` for such
  a call that keeps the heap single-threaded, with the count bound of its return derived from the
  room `RunCallsKeep` gives, `RunCallsKeep.heapCountsAtMost`; a body run keeps single-threaded heaps
  when its body does, `RunCallTarget.bodyRuns_singleThreaded`); `increments` is the total of the
  increments;
* `HeapCountsAtMost`, `HeapCountsAtMost.increment` (an increment raises the bound by its
  count, below saturation), `HeapCountsAtMost.allocate` and
  `HeapCountsAtMost.constructorAllocation`, `HeapCountsAtMost.replaceObject` (a
  write that keeps the count), `HeapCountsAtMost.mono` (a larger bound),
  `HeapCountsAtMost.of_heap` (a step that keeps the heap and the frontier),
  `SynchronousRelease.heapCountsAtMost`,
  `ClosureCallerReady.keepsDecrement` and `ClosureCallerReady.keepsRelease`: the count bound is
  kept by decrements, erasures and releases, and the caller conditions are premises kept by
  decrements and frees; a heap within a count bound is single-threaded
  (`HeapCountsAtMost.singleThreaded`);
* `HeapBudget spent state later`: every count bound `bound ≥ 1` of `state` gives the bound
  `bound + spent` at `later`, below saturation; `HeapBudget.trans` (budgets add),
  `HeapBudget.of_heap`, `HeapBudget.of_counts`, `HeapBudget.allocate` (an object of count 1) and
  `HeapBudget.increment` (the budget of an increment is its count); `HeapBudget.bounded`: a
  budget `extra` of a call gives the premise `bounded` of `ClosureSharedReached.returned`;
* `Primitives.Budgeted primitives`: every primitive step has a budget; `Exec.heapBudget`: then
  every run of every code in `model primitives` has one (a budget of the run, not of the code: a
  join point entered again spends its increments again); `Source.Model.prims_budgeted`: the
  source primitives are budgeted (`LiteralEvaluation.heapBudget`, `BoxEvaluation.heapBudget`,
  `UnboxEvaluation.heapBudget`, `ReferenceDecrement.heapBudget`, `DeleteObject.heapBudget`, with
  `ConstructorReleaseFields.heapCountsAtMost`, and `Source.Model.Prim.heapBudget` for the
  modeled externs, with `Source.Model.NatAbsKept.heapBudget`);
  `Primitives.Budgeted.withPartialApply` (`closurePartialApply.heapBudget`),
  `Primitives.Budgeted.withApplyClosure` and `Primitives.Budgeted.closeCallsAt`: the closed models
  of every program are budgeted when their primitives are, so every run of the closed source
  model of every program has a budget; `HeapBudget.ofCall`: a call that runs a body from the
  frame of its caller has the budget of the body run, which gives the premise `bounded` of
  `ClosureSharedReached.exists_returnRun` with `HeapBudget.bounded`;
  `saturatingApplyClosure.heapBudget` (with `Increments.heapBudget`) and
  `MatchedApplyClosure.heapBudget`: closure applications have budgets when their calls do;
* `ClosureSharedReached.counts`: every object of the source heap is single-threaded with a count
  at most `1 + increments`, and lies below the frontier, while `1 + increments < 2 ^ 31`;
* `ClosureSharedReached.countsFit`: `CountsFit room` when `1 + increments + room < 2 ^ 31`;
* `ClosureSharedReached.ready`: the caller conditions of the closure claims (`ClosureCallerReady`:
  the state relation, the counts at headroom 0 and the closure heap relation) hold at
  `projectionIds`; after a `returned` step they are that step's assumed field, so this does not
  prove them after an arbitrary emitted call;
* `ClosureSharedReached.argumentsReady`: the roots are `ArgumentsReady` when
  `1 + increments < 2 ^ 31`;
* `ClosureSharedReached.exists_share`: the increment of a held object can be taken from every such
  memory; `ClosureSharedReached.exists_project`: so can the increment of an object field of a held
  constructor object, after its projection; `ClosureSharedReached.exists_drop`: so can the
  non-final decrement of an object that the roots name twice (whose count is above 1,
  `ClosureSharedReached.above_of_twice`); `ClosureSharedReached.exists_reset`: every source reset
  of such an object is the shared reset, a drop that returns the erased value;
  `ClosureSharedReached.exists_reuse`: every source reuse of a scalar token (no cell to reuse)
  allocates the constructor object, a `construct` step; `ClosureSharedReached.exists_free`:
  so can the final decrement of a head root of count 1, at every source release of it, when the
  runtime header meets the premises of the cascade;
* `ClosureSharedReached.call`: every closure claim run (`ClightCallRunAt` at the invariant of the
  closure claims) under `ArgumentsReady` of its kept arguments and `CountsFit room` runs from every
  such memory whose roots are the kept arguments, when `1 + increments + room < 2 ^ 31`, with no
  further premise on the caller's memory or source state;
* `ModuleEntryClosureSpinesRefinesTo.sharedRun`: the spine closure claim, at every source run that
  meets its tag, sharing, spine and typing premises, runs from every such memory whose roots are the
  kept arguments; `ModuleEntryClosureOwnedRefinesAt.toSpines` gives it for the closure-owned claim
  (the spine claim at no spine);
* `ClosureSharedReached.exists_return`: such a run whose source return keeps the other roots ready
  beside the result and whose counts grow by at most `extra` ends in such a memory again, the
  result in place of the kept arguments; `ClosureSharedReached.exists_call`: so does a run whose
  source call releases the kept arguments and returns a tagged word;
  `ClosureSharedReached.exists_returnRun`: without released closures, so does a run from a memory
  whose roots are all the arguments followed by the other roots, when the body runs keep their
  caller's counted frame (`RunCallsKeep`, as `RunCallTarget.bodyRuns_keeps` proves for every body
  with a strict `LocalsRunReady`), the source return taken from the body run itself; its count
  bound premise follows when every terminating execution of the body from a heap within the count
  bound ends in a single-threaded heap (`ClosureSharedReached.runBounded`);
  `ClosureSharedReached.exists_returnBudget`: with that premise derived when the closure
  applications have budgets, for the budget `extra` of the body run (`HeapBudget.ofCall`);
  `ClosureSharedReached.exists_returnReady`: with released closures, so does a run from a memory
  whose roots are all the arguments, when the body runs keep worklists ready (`CallsKeepReady`,
  which `RunCallTarget.bodyRuns_keepsReadyWith` derives from the law of the body,
  `BodyKeepsReady`, with the erased closure kept in place (`BodyKeepsReady.returned` for a body
  that returns its one owned local), and
  `RunCallTarget.bodyRuns_keepsReadyClosed` in the closed model of every module from the laws of
  its bodies at calls that keep worklists ready, `Primitives.closeCallsAt_keepsReady`).
  The three take their final step of the class from
  `ModuleEntryClosureSpinesRefinesTo.sharedReturn`.
* `ClosureSharedRun`, `ModuleEntryClosureSpinesSharedRefines` and
  `ModuleEntryClosureOwnedSharedRefines`: the claims at reached memories together with the run
  from every such memory whose roots are the kept arguments, with no `ArgumentsReady` or
  `CountsFit` premise there; `ModuleEntryClosureSpinesReachedRefines.sharedRefines` and
  `ModuleEntryClosureOwnedReachedRefines.sharedRefines` give them from the claims at reached
  memories.
* `ClosureSharedInitial`, `ModuleEntryClosureSpinesSharedInitialRefines` and
  `ModuleEntryClosureOwnedSharedInitialRefines`: those claims together with the fact that the
  initial memory of the program is a memory of the class with no roots;
  `ClosureSharedInitial.of_found` proves that fact for every program with an initial world of no
  statics (every closing input has one), and `….sharedInitialRefines` gives the claims from the
  claims at reached memories and that world.

The bound `1 + increments + room < 2 ^ 31` is the limit of a 32-bit single-threaded count. Like
`ClosureRootsReached`, this is a restricted class of construction histories: a call of other
emitted code enters it only with the source facts of its return as premises (`returned`), which
the closure claims do not give (`ClosureSharedReached.called` proves them for a call that releases
its arguments and returns a scalar; `calledReady`, `applied` and `calledRun` take the source half
from the call or application relation, and still take the count bound and the caller conditions of
the return as premises). These are restricted reached-memory theorems. Nothing here
shows that an arbitrary emitted execution from the initial memory stays in the class, and the
claim runs return no final witness of it (only `ClosureSharedReached.exists_return`,
`ClosureSharedReached.exists_returnRun` and `ClosureSharedReached.exists_returnReady` do, under
those source facts, the last two with the source return from the body run and the count bound of
the return state as their premise). So the class
does not cover the memory of an arbitrary call, and `ArgumentsReady` of the kept arguments stays a
premise of the closure claims for such a call.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- `HeapCountsAtMost bound state`: every object of the source heap of `state` is single-threaded
with a count at most `bound` and lies below the frontier. -/
def HeapCountsAtMost (bound : Nat) (state : CertiLean.Runtime.State) : Prop :=
  ∀ address object, state.heap address = some object →
    ∃ references, object.header.references = .singleThreaded references ∧
      references ≤ bound ∧ address < state.next

/--
`ClosureSharedReached projectionIds program code closures increments allocation state memory roots`:
the world, the source state and the memory are reached with roots from the initial memory of
`program` (`ClosureRootsReached`, `roots`), then by emitted increments: the source increment of a
value that the roots reach by `count ≤ LEAN_RC_INC_MAX`, paired with its count write
`IncrementTarget`, adds `count` names of the value to the roots and `count` to `increments`
(`share`); any part of the roots can be dropped (`sub`, counted with multiplicity); the emitted
`lean_alloc_ctor` and the stores of its object fields take the fields from the roots and hold the
fresh object in their place (`construct`, as in `ClosureRootsReached.construct`), and so do the
emitted `lean_alloc_closure` and the `lean_closure_set` stores of its fixed arguments when closures
are released (`place`, as in `ClosureRootsReached.place`), also after increments; the emitted
non-final `lean_dec_ref` of the head root, paired with its count write `DecrementMemory`, drops that
name (`drop`); a source release of the head root to the empty worklist, paired with a memory that
keeps every premise kept by decrements and frees (`KeepsDecrement`, `KeepsRelease`), as the emitted
`lean_dec_ref` with its `lean_del_core` cascade gives it (`ClosureSharedReached.exists_free`), drops
that root (`free`); the return of a call, recorded abstractly, replaces the arguments with the
result and adds `extra` to the increments (`returned`): its fields are a source return state that
holds the result and the other roots as a ready worklist when the source state held the arguments
and the other roots as one (`ArgumentsReady`), source counts that grow by at most `extra`
(`HeapCountsAtMost`), a world that extends the old one and a destination memory whose caller
conditions at `projectionIds` (`ClosureCallerReady`) are assumed; it holds no function, source call
execution or Clight execution between the two memories. The Clight steps of a call, and the caller
conditions of its destination, come from the claim runs (`ClosureSharedReached.exists_call`,
`ModuleEntryClosureSpinesRefinesTo.sharedReturn`, where
`ModuleEntryClosureSpinesRefinesTo.sharedRun` gives them); a call that releases its arguments and
returns a tagged word has such a return, `ClosureSharedReached.called`. These are the only steps:
the class is not shown to contain every memory that an emitted execution reaches.
-/
inductive ClosureSharedReached (projectionIds : ProjectionHeaderClight.Identifiers)
    (program : CheckedProgram) (code : Name → Value) (closures : Bool) :
    Nat → BlockAllocation → CertiLean.Runtime.State → Memory.State →
      List CertiLean.Runtime.Value → Prop
  | roots {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State} {roots : List CertiLean.Runtime.Value}
      (reached : ClosureRootsReached program code closures allocation state memory roots) :
      ClosureSharedReached projectionIds program code closures 0 allocation state memory roots
  | share {increments : Nat} {allocation : BlockAllocation}
      {state later : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
      {roots : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value} {count : USize}
      {check : Bool}
      (reached :
        ClosureSharedReached projectionIds program code closures increments allocation state memory
          roots)
      (held : ∀ address, value = .heap address → CertiLean.Runtime.Reaches state roots address)
      (small : count ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
      (step : CertiLean.Runtime.Increment value count.toNat check false state later)
      (effect : IncrementTarget allocation value count memory laterMemory) :
      ClosureSharedReached projectionIds program code closures (increments + count.toNat) allocation
        later laterMemory (List.replicate count.toNat value ++ roots)
  | sub {increments : Nat} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State} {roots fewerRoots : List CertiLean.Runtime.Value}
      (reached :
        ClosureSharedReached projectionIds program code closures increments allocation state memory
          roots)
      (fewer : ∀ value, fewerRoots.count value ≤ roots.count value) :
      ClosureSharedReached projectionIds program code closures increments allocation state memory
        fewerRoots
  | construct {increments : Nat} {allocation : BlockAllocation}
      {state : CertiLean.Runtime.State} {memory allocatedMemory : Memory.State}
      {info : Lean.Compiler.LCNF.CtorInfo} {fields rest : List SourceValue} {targets : List Value}
      (reached : ClosureSharedReached projectionIds program code closures increments allocation
        state memory (fields ++ rest))
      (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
      (lengths : targets.length = fields.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fields)
      (allocated :
        ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize
          info.ssize) :
      ClosureSharedReached projectionIds program code closures increments allocation.extend
        (state.allocateConstructor info fields).1
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory) (.heap state.next :: rest)
  | place {increments : Nat} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory finalMemory : Memory.State} {function : Name} {arity : Nat}
      {fixedArgs rest : List SourceValue} {targets : List Value} {functionBlock : Block}
      {functionOffset : Offset}
      (reached : ClosureSharedReached projectionIds program code closures increments allocation
        state memory (fixedArgs ++ rest))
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
      ClosureSharedReached projectionIds program code closures increments allocation.extend
        (state.allocateClosure function arity fixedArgs).1 finalMemory (.heap state.next :: rest)
  | drop {increments : Nat} {allocation : BlockAllocation}
      {state later : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
      {address : CertiLean.Runtime.Address} {rest : List CertiLean.Runtime.Value}
      {check : Bool} {knownObjects : Option Nat}
      (reached : ClosureSharedReached projectionIds program code closures increments allocation
        state memory (.heap address :: rest))
      (step :
        CertiLean.Runtime.DecrementNonfinal (.heap address) check false knownObjects state later)
      (effect : DecrementMemory memory (allocation.embedding address) laterMemory) :
      ClosureSharedReached projectionIds program code closures increments allocation later
        laterMemory rest
  | free {increments : Nat} {allocation : BlockAllocation}
      {state later : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
      {address : CertiLean.Runtime.Address} {rest : List CertiLean.Runtime.Value}
      (reached : ClosureSharedReached projectionIds program code closures increments allocation
        state memory (.heap address :: rest))
      (release : CertiLean.Runtime.SynchronousRelease [.heap address] state [] later)
      (keeps : ∀ premise, KeepsDecrement premise → KeepsRelease premise →
        premise allocation state memory → premise allocation later laterMemory) :
      ClosureSharedReached projectionIds program code closures increments allocation later
        laterMemory rest
  /-- The return of a call, recorded abstractly: the source return facts (`keeps`, `bounded`), the
  world extension (`grown`) and the caller conditions of the destination memory (`ready`) are
  assumed, and no call execution links the two memories. -/
  | returned {increments extra : Nat} {allocation later : BlockAllocation}
      {state returnState : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
      {arguments rest : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}
      (reached : ClosureSharedReached projectionIds program code closures increments allocation
        state memory (arguments ++ rest))
      (keeps : CertiLean.Runtime.ArgumentsReady (arguments ++ rest) state closures →
        CertiLean.Runtime.ArgumentsReady (result :: rest) returnState closures)
      (bounded : HeapCountsAtMost (1 + increments) state →
        HeapCountsAtMost (1 + (increments + extra)) returnState)
      (grown : allocation.Extends later)
      (ready : ClosureCallerReady projectionIds code later returnState laterMemory) :
      ClosureSharedReached projectionIds program code closures (increments + extra) later
        returnState laterMemory (result :: rest)

/-- A heap whose counts are at most a bound is single-threaded. -/
theorem HeapCountsAtMost.singleThreaded {bound : Nat} {state : CertiLean.Runtime.State}
    (bounded : HeapCountsAtMost bound state) : state.SingleThreadedHeap :=
  fun address object lookup =>
    have ⟨references, single, _⟩ := bounded address object lookup
    ⟨references, single⟩

/-- A non-final source decrement keeps `HeapCountsAtMost bound`: it lowers one count from
`n + 2` to `n + 1` and keeps the frontier. -/
theorem HeapCountsAtMost.decrement {bound : Nat} {state later : CertiLean.Runtime.State}
    {target : CertiLean.Runtime.Address} {check : Bool} {knownObjects : Option Nat}
    (earlier : HeapCountsAtMost bound state)
    (step : CertiLean.Runtime.DecrementNonfinal (.heap target) check false knownObjects state
      later) :
    HeapCountsAtMost bound later := by
  intro address object lookup
  cases step with
  | @heap held references _ _ _ _ heldLookup decremented =>
      by_cases same : address = target
      · subst same
        simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        obtain ⟨count, single, bounded, below⟩ := earlier address held heldLookup
        rw [single] at decremented
        rcases count with _ | _ | count <;>
          simp [CertiLean.Runtime.RefCount.decrementNonfinal] at decremented
        subst decremented
        exact ⟨count + 1, rfl, by omega, below⟩
      · simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at lookup
        exact earlier address object lookup

/-- A source increment by `count` takes `HeapCountsAtMost bound` to
`HeapCountsAtMost (bound + count)` while `bound + count < 2 ^ 31`: it raises at most one count by
`count`, below the saturation point of `RefCount.increment`, and keeps the frontier. -/
theorem HeapCountsAtMost.increment {bound count : Nat} {value : CertiLean.Runtime.Value}
    {check persistent : Bool} {state later : CertiLean.Runtime.State}
    (earlier : HeapCountsAtMost bound state) (room : bound + count < 2 ^ 31)
    (step : CertiLean.Runtime.Increment value count check persistent state later) :
    HeapCountsAtMost (bound + count) later := by
  intro address object lookup
  cases step with
  | persistent | taggedChecked =>
      obtain ⟨references, single, bounded, below⟩ := earlier address object lookup
      exact ⟨references, single, by omega, below⟩
  | heap heldLookup =>
      obtain ⟨references, single, bounded, below⟩ := earlier _ _ heldLookup
      simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert] at lookup
      split at lookup
      · subst_vars
        cases lookup
        refine ⟨references + count, ?_, by omega, below⟩
        simp only [CertiLean.Runtime.HeapObject.withReferences, single,
          CertiLean.Runtime.RefCount.increment]
        simp only [show references + count < 2 ^ 31 by omega, ↓reduceIte]
      · obtain ⟨references, single, bounded, below⟩ := earlier address object lookup
        exact ⟨references, single, by omega, below⟩

/-- A source allocation of an object whose count is single-threaded and at most `bound` keeps
`HeapCountsAtMost bound`: it writes the object at the frontier and moves the frontier past it.
Every constructor allocation of the source (`State.allocateConstructor`, count 1) is one when
`1 ≤ bound`. -/
theorem HeapCountsAtMost.allocate {bound references : Nat} {state : CertiLean.Runtime.State}
    (earlier : HeapCountsAtMost bound state) {object : CertiLean.Runtime.HeapObject}
    (counted : object.header.references = .singleThreaded references) (small : references ≤ bound) :
    HeapCountsAtMost bound (state.allocate object).1 := by
  intro address found lookup
  simp only [CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert] at lookup
  split at lookup
  · subst_vars
    cases lookup
    exact ⟨references, counted, small, Nat.lt_succ_self _⟩
  · obtain ⟨count, single, bounded, below⟩ := earlier address found lookup
    exact ⟨count, single, bounded, Nat.lt_succ_of_lt below⟩

/-- Every source constructor step (`ConstructorAllocation`: a scalar constructor keeps the state,
any other one allocates an object of count 1) keeps `HeapCountsAtMost bound` when `1 ≤ bound`. -/
theorem HeapCountsAtMost.constructorAllocation {bound : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (earlier : HeapCountsAtMost bound state)
    (positive : 1 ≤ bound)
    (step : CertiLean.Runtime.ConstructorAllocation info fields state later result) :
    HeapCountsAtMost bound later := by
  unfold CertiLean.Runtime.ConstructorAllocation at step
  split at step
  · rw [step.1]
    exact earlier
  · obtain rfl : (state.allocateConstructor info fields).1 = later := congrArg Prod.fst step
    exact earlier.allocate (references := 1) rfl positive

/-- A source write that keeps the count of the object it replaces keeps `HeapCountsAtMost bound`:
the frontier is unchanged, and so is every other object. Every field, scalar field and tag set of
the source (`ObjectSet`, `USizeSet`, `SetTag`) is one: they keep the header. -/
theorem HeapCountsAtMost.replaceObject {bound : Nat} {state : CertiLean.Runtime.State}
    (earlier : HeapCountsAtMost bound state) {address : CertiLean.Runtime.Address}
    {old replacement : CertiLean.Runtime.HeapObject} (held : state.heap address = some old)
    (same : replacement.header.references = old.header.references) :
    HeapCountsAtMost bound (state.replaceObject address replacement) := by
  intro target found lookup
  simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert] at lookup
  split at lookup
  · subst_vars
    cases lookup
    obtain ⟨count, single, bounded, below⟩ := earlier _ _ held
    exact ⟨count, same.trans single, bounded, below⟩
  · exact earlier target found lookup

/-- A count bound holds at every larger bound: the budget of a branching code is the largest
budget of its branches. -/
theorem HeapCountsAtMost.mono {small large : Nat} {state : CertiLean.Runtime.State}
    (earlier : HeapCountsAtMost small state) (le : small ≤ large) :
    HeapCountsAtMost large state := by
  intro address found lookup
  obtain ⟨count, single, bounded, below⟩ := earlier address found lookup
  exact ⟨count, single, Nat.le_trans bounded le, below⟩

/-- A step that keeps the heap and the frontier keeps every count bound: local writes, parameter
bindings, projections and sharing tests are such steps. -/
theorem HeapCountsAtMost.of_heap {bound : Nat} {state later : CertiLean.Runtime.State}
    (earlier : HeapCountsAtMost bound state) (heap : later.heap = state.heap)
    (next : later.next = state.next) : HeapCountsAtMost bound later := by
  intro address found lookup
  rw [heap] at lookup
  obtain ⟨count, single, bounded, below⟩ := earlier address found lookup
  exact ⟨count, single, bounded, by rw [next]; exact below⟩

/-- The source erasure of a heap object keeps `HeapCountsAtMost bound`: every other object is
unchanged, and so is the frontier. -/
theorem HeapCountsAtMost.erase {bound : Nat} {state : CertiLean.Runtime.State}
    (earlier : HeapCountsAtMost bound state) (target : CertiLean.Runtime.Address) :
    HeapCountsAtMost bound (state.eraseObject target) := by
  intro address object lookup
  have different : address ≠ target := by
    rintro rfl
    simp [CertiLean.Runtime.State.eraseObject] at lookup
  exact earlier address object (by
    simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, different]
      using lookup)

/-- A source release keeps `HeapCountsAtMost bound`: each step keeps the state, lowers one count
(`HeapCountsAtMost.decrement`) or erases one object (`HeapCountsAtMost.erase`). -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.heapCountsAtMost {bound : Nat}
    {worklist rest : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (release : CertiLean.Runtime.SynchronousRelease worklist state rest later)
    (counts : HeapCountsAtMost bound state) : HeapCountsAtMost bound later := by
  induction release with
  | refl => exact counts
  | tail step _ ih =>
      apply ih
      cases step with
      | tagged => exact counts
      | uncounted => exact counts
      | nonfinal lookup decremented =>
          exact HeapCountsAtMost.decrement (check := false) (knownObjects := none) counts
            (.heap lookup decremented)
      | final => exact counts.erase _

/-- `HeapBudget spent state later`: from every count bound `bound ≥ 1` of `state` with
`bound + spent < 2 ^ 31`, the counts of `later` are at most `bound + spent` (`HeapCountsAtMost`).
A step or run from `state` to `later` with this budget raises the counts by at most `spent`
in total. -/
def HeapBudget (spent : Nat) (state later : CertiLean.Runtime.State) : Prop :=
  ∀ bound, 1 ≤ bound → bound + spent < 2 ^ 31 → HeapCountsAtMost bound state →
    HeapCountsAtMost (bound + spent) later

/-- A step that keeps the heap and the frontier has the budget 0 (`HeapCountsAtMost.of_heap`). -/
theorem HeapBudget.of_heap {state later : CertiLean.Runtime.State}
    (heap : later.heap = state.heap) (next : later.next = state.next) : HeapBudget 0 state later :=
  fun _ _ _ counts => counts.of_heap heap next

/-- Budgets add along a sequence of steps. -/
theorem HeapBudget.trans {first second : Nat} {state middle later : CertiLean.Runtime.State}
    (before : HeapBudget first state middle) (after : HeapBudget second middle later) :
    HeapBudget (first + second) state later := fun bound positive room counts => by
  rw [← Nat.add_assoc]
  exact after (bound + first) (by omega) (by omega) (before bound positive (by omega) counts)

/-- A step that keeps every count bound `bound ≥ 1` has the budget 0. -/
theorem HeapBudget.of_counts {state later : CertiLean.Runtime.State}
    (keeps : ∀ bound, 1 ≤ bound → HeapCountsAtMost bound state → HeapCountsAtMost bound later) :
    HeapBudget 0 state later :=
  fun bound positive _ counts => keeps bound positive counts

/-- The allocation of an object of count 1 has the budget 0 (`HeapCountsAtMost.allocate`): every
fresh string, MPZ, boxed scalar and closure object of the source is one. -/
theorem HeapBudget.allocate {state : CertiLean.Runtime.State}
    {object : CertiLean.Runtime.HeapObject}
    (counted : object.header.references = .singleThreaded 1) :
    HeapBudget 0 state (state.allocate object).1 :=
  .of_counts fun _ positive counts => counts.allocate counted positive

/-- An increment by `count` has the budget `count` (`HeapCountsAtMost.increment`). -/
theorem HeapBudget.increment {value : CertiLean.Runtime.Value} {count : Nat}
    {check persistent : Bool} {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check persistent state later) :
    HeapBudget count state later :=
  fun _ _ room counts => counts.increment room step

/-- A call whose source run has the budget `extra` meets the premise `bounded` of
`ClosureSharedReached.returned` after `increments` increments, while
`1 + (increments + extra) < 2 ^ 31`. -/
theorem HeapBudget.bounded {increments extra : Nat} {state later : CertiLean.Runtime.State}
    (budget : HeapBudget extra state later) (room : 1 + (increments + extra) < 2 ^ 31)
    (counts : HeapCountsAtMost (1 + increments) state) :
    HeapCountsAtMost (1 + (increments + extra)) later := by
  rw [← Nat.add_assoc] at room ⊢
  exact budget _ (by omega) room counts

/-- `primitives.Budgeted`: every step of the primitives `primitives` has a count budget
(`HeapBudget`), whatever its arguments. -/
structure _root_.CertiLean.Runtime.Primitives.Budgeted
    (primitives : CertiLean.Runtime.Primitives) : Prop where
  /-- Literals have a budget. -/
  literal : ∀ {literal state later result}, primitives.literal literal state later result →
    ∃ spent, HeapBudget spent state later
  /-- Calls have a budget. -/
  call : ∀ {name arguments state later result},
    primitives.call name arguments state later result → ∃ spent, HeapBudget spent state later
  /-- Partial applications have a budget. -/
  partialApply : ∀ {name arguments state later result},
    primitives.partialApply name arguments state later result →
      ∃ spent, HeapBudget spent state later
  /-- Closure applications have a budget. -/
  applyClosure : ∀ {closure arguments state later result},
    primitives.applyClosure closure arguments state later result →
      ∃ spent, HeapBudget spent state later
  /-- Resets have a budget. -/
  reset : ∀ {fields object state later result}, primitives.reset fields object state later result →
    ∃ spent, HeapBudget spent state later
  /-- Reuses have a budget. -/
  reuse : ∀ {object info updateHeader arguments state later result},
    primitives.reuse object info updateHeader arguments state later result →
      ∃ spent, HeapBudget spent state later
  /-- Boxing has a budget. -/
  box : ∀ {type value state later result}, primitives.box type value state later result →
    ∃ spent, HeapBudget spent state later
  /-- Unboxing has a budget. -/
  unbox : ∀ {type value state later result}, primitives.unbox type value state later result →
    ∃ spent, HeapBudget spent state later
  /-- Decrements have a budget. -/
  decrement : ∀ {value count check persistent objects state later},
    primitives.decrement value count check persistent objects state later →
      ∃ spent, HeapBudget spent state later
  /-- Deletions have a budget. -/
  delete : ∀ {value state later}, primitives.delete value state later →
    ∃ spent, HeapBudget spent state later

/-- **Every run has a count budget.** Every run of every code in the model of primitives whose
steps have count budgets (`Primitives.Budgeted`), in every join environment, has a count budget
from its first state to its last (`HeapBudget`): the steps that the model defines have one (writes,
projections and sharing tests keep the heap and the frontier, a constructor allocates a count 1,
`HeapCountsAtMost.constructorAllocation`, field and tag updates keep the counts,
`HeapCountsAtMost.replaceObject`, and an increment by `count` spends `count`,
`HeapCountsAtMost.increment`), and budgets add (`HeapBudget.trans`, through `Exec.keeps`). The
budget is a measure of the run, not of the code: a join point that is entered again spends its
increments again. For every program, code and run. -/
theorem _root_.CertiLean.Exec.heapBudget {primitives : CertiLean.Runtime.Primitives}
    (budgeted : primitives.Budgeted) {joins : JoinEnv} {state : CertiLean.Runtime.State}
    {code : Code .impure} {result : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code result) :
    ∃ spent, HeapBudget spent state result.state := by
  have same : ∀ {state : CertiLean.Runtime.State}, ∃ spent, HeapBudget spent state state :=
    ⟨0, HeapBudget.of_heap rfl rfl⟩
  refine (CertiLean.Exec.keeps (rt := CertiLean.Runtime.model primitives) (fun _ => True)
    (fun state later => ∃ spent, HeapBudget spent state later) (fun _ => same)
    (fun ⟨_, first⟩ ⟨_, second⟩ => ⟨_, first.trans second⟩)
    (fun _ _ _ => ⟨trivial, 0, HeapBudget.of_heap rfl rfl⟩) ?_
    (fun set _ => ⟨trivial, 0, fun _ _ _ counts => by
      cases set; exact counts.replaceObject ‹_› (by
        unfold CertiLean.Runtime.HeapObject.withObjectField; split <;> rfl)⟩)
    (fun set _ => ⟨trivial, 0, fun _ _ _ counts => by
      cases set; exact counts.replaceObject ‹_› (by
        unfold CertiLean.Runtime.HeapObject.withUSizeField; split <;> rfl)⟩)
    (fun set _ => ⟨trivial, 0, fun _ _ _ counts => by
      cases set; exact counts.replaceObject ‹_› (by
        unfold CertiLean.Runtime.HeapObject.withScalarBytes; split <;> rfl)⟩)
    (fun set _ => ⟨trivial, 0, fun _ _ _ counts => by
      cases set with | constructor held => exact counts.replaceObject held rfl⟩)
    (fun step _ => ⟨trivial, _, .increment step⟩)
    (fun step _ => ⟨trivial, budgeted.decrement step⟩) execution
    (.inl fun step _ => ⟨trivial, budgeted.delete step⟩) trivial).1.2
  intro state type value later result evaluated _
  refine ⟨trivial, ?_⟩
  cases evaluated with
  | literal step => exact budgeted.literal step
  | erased => exact same
  | closureApply _ _ step => exact budgeted.applyClosure step
  | constructor _ allocation =>
      exact ⟨0, fun _ positive _ counts => counts.constructorAllocation positive allocation⟩
  | objectProjection _ projection =>
      rw [CertiLean.Runtime.ObjectProjection.preservesState projection]; exact same
  | usizeProjection _ projection =>
      rw [CertiLean.Runtime.USizeProjection.preservesState projection]; exact same
  | scalarProjection _ projection =>
      rw [CertiLean.Runtime.ScalarProjection.preservesState projection]; exact same
  | fullApply _ step => exact budgeted.call step
  | partialApply _ step => exact budgeted.partialApply step
  | reset _ step => exact budgeted.reset step
  | reuse _ _ step => exact budgeted.reuse step
  | box _ step => exact budgeted.box step
  | unbox _ step => exact budgeted.unbox step
  | isShared _ step => rw [CertiLean.Runtime.IsShared.preservesState step]; exact same

/-- A call that runs a body from the frame of its caller (`Source.Model.enter`, then `bindParams`,
which keep the heap and the frontier) and returns to it (`Source.Model.leave`, the heap of the
body run) has the budget of the body run (`Exec.heapBudget`). For every budgeted primitives,
parameters, arguments and body. -/
theorem HeapBudget.ofCall {primitives : CertiLean.Runtime.Primitives}
    (budgeted : primitives.Budgeted) {params : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {body : Code .impure}
    {result : CertiLean.Runtime.Value}
    (bound : bindParams (CertiLean.Runtime.model primitives) params arguments
      (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model primitives) .empty entryState body
      (.returned result bodyState)) :
    ∃ spent, HeapBudget spent state (Source.Model.leave state bodyState) :=
  have ⟨spent, budget⟩ := CertiLean.Exec.heapBudget budgeted execution
  have ⟨heap, next⟩ := CertiLean.bindParams_invariant
    (fun later : CertiLean.Runtime.State => later.heap = state.heap ∧ later.next = state.next)
    (fun _ _ _ same => same) bound ⟨rfl, rfl⟩
  ⟨0 + (spent + 0), (HeapBudget.of_heap heap next).trans (budget.trans (.of_heap rfl rfl))⟩

/-- A source literal has the budget 0: it keeps the state or allocates one object of count 1. -/
theorem _root_.CertiLean.Runtime.LiteralEvaluation.heapBudget {limits literal state later result}
    (step : CertiLean.Runtime.LiteralEvaluation limits literal state later result) :
    HeapBudget 0 state later := by
  cases step with
  | natMPZ | string => exact .allocate rfl
  | _ => exact .of_heap rfl rfl

/-- A source box has the budget 0: it keeps the state or allocates one object of count 1. -/
theorem _root_.CertiLean.Runtime.BoxEvaluation.heapBudget
    {byteOrder type value state later result}
    (step : CertiLean.Runtime.BoxEvaluation byteOrder type value state later result) :
    HeapBudget 0 state later := by
  cases step with
  | uint8 | uint16 | uint32 => exact .of_heap rfl rfl
  | _ => exact .allocate rfl

/-- A source unbox has the budget 0: it keeps the state. -/
theorem _root_.CertiLean.Runtime.UnboxEvaluation.heapBudget
    {byteOrder type value state later result}
    (step : CertiLean.Runtime.UnboxEvaluation byteOrder type value state later result) :
    HeapBudget 0 state later := by
  cases step <;> exact .of_heap rfl rfl

/-- A source delete has the budget 0: it keeps the state or erases one object. -/
theorem _root_.CertiLean.Runtime.DeleteObject.heapBudget {value state later}
    (step : CertiLean.Runtime.DeleteObject value state later) : HeapBudget 0 state later := by
  cases step with
  | heap => exact .of_counts fun _ _ counts => counts.erase _
  | _ => exact .of_heap rfl rfl

/-- The release of one constructor field keeps `HeapCountsAtMost bound`: a release of the field
(`SynchronousRelease.heapCountsAtMost`), then a field write that keeps the header. -/
theorem _root_.CertiLean.Runtime.ConstructorReleaseField.heapCountsAtMost {bound : Nat}
    {address index state later}
    (step : CertiLean.Runtime.ConstructorReleaseField address index state later)
    (counts : HeapCountsAtMost bound state) : HeapCountsAtMost bound later := by
  cases step with
  | intro _ _ _ release lookup _ _ =>
      exact (release.heapCountsAtMost counts).replaceObject lookup (by
        unfold CertiLean.Runtime.HeapObject.withObjectField; split <;> rfl)

/-- The release of a run of constructor fields keeps `HeapCountsAtMost bound`. -/
theorem _root_.CertiLean.Runtime.ConstructorReleaseFields.heapCountsAtMost {bound : Nat}
    {address start count state later}
    (steps : CertiLean.Runtime.ConstructorReleaseFields address start count state later)
    (counts : HeapCountsAtMost bound state) : HeapCountsAtMost bound later := by
  induction steps with
  | zero => exact counts
  | succ field _ rest => exact rest (field.heapCountsAtMost counts)

/-- A source decrement (`ReferenceDecrement`) has the budget 0: it keeps the state, releases
(`SynchronousRelease.heapCountsAtMost`), or releases the fields of an exclusive constructor and
erases it. -/
theorem _root_.CertiLean.Runtime.ReferenceDecrement.heapBudget
    {value count check persistent knownObjects state later}
    (step : CertiLean.Runtime.ReferenceDecrement value count check persistent knownObjects state
      later) : HeapBudget 0 state later := by
  cases step with
  | persistent | taggedChecked => exact .of_heap rfl rfl
  | genericHeap _ release | knownShared _ _ _ release =>
      exact .of_counts fun _ _ counts => release.heapCountsAtMost counts
  | knownExclusive _ _ _ _ _ release =>
      exact .of_counts fun _ _ counts => (release.heapCountsAtMost counts).erase _

/-- A partial application of the closed models has the budget 0: it allocates one closure of
count 1 (`closurePartialApply_iff`). -/
theorem _root_.CertiLean.Runtime.closurePartialApply.heapBudget
    {globals function fixedArgs state later result}
    (step : CertiLean.Runtime.closurePartialApply globals function fixedArgs state later result) :
    HeapBudget 0 state later := by
  obtain ⟨_, _, _, _, rfl, _⟩ := CertiLean.Runtime.closurePartialApply_iff.1 step
  exact .allocate rfl

/-- The reference step of `Int.natAbs` (`Source.Model.NatAbsKept`) has a budget: it keeps the
state, or increments the argument by one and drops it again (`HeapCountsAtMost.decrement`). -/
theorem _root_.CertiLean.Source.Model.NatAbsKept.heapBudget {i value state kept}
    (step : CertiLean.Source.Model.NatAbsKept i value state kept) :
    ∃ spent, HeapBudget spent state kept := by
  cases value with
  | heap =>
      by_cases nonneg : 0 ≤ i
      · simp only [CertiLean.Source.Model.NatAbsKept, nonneg, ↓reduceIte] at step
        obtain ⟨_, increment, decrement⟩ := step
        exact ⟨1 + 0, (HeapBudget.increment increment).trans
          (.of_counts fun _ _ counts => counts.decrement decrement)⟩
      · simp only [CertiLean.Source.Model.NatAbsKept, nonneg, ↓reduceIte] at step
        exact ⟨0, step ▸ .of_heap rfl rfl⟩
  | _ =>
      simp only [CertiLean.Source.Model.NatAbsKept] at step
      exact ⟨0, step ▸ .of_heap rfl rfl⟩

/-- Every modeled extern (`Source.Model.Prim`) has a budget: it keeps the state, allocates one
object of count 1, or adds one reference to an argument (a retained `Int` or `Nat.mod` argument,
or the increment of `Int.natAbs` before its non-final drop). -/
theorem _root_.CertiLean.Source.Model.Prim.heapBudget {name arguments state later result}
    (step : CertiLean.Source.Model.Prim name arguments state later result) :
    ∃ spent, HeapBudget spent state later := by
  induction step with
  | natAdd _ _ step | natSub _ _ step | natMul _ _ step | natDiv _ _ step | natLand _ _ step
  | natLor _ _ step | natXor _ _ step | natShiftRight _ _ _ step =>
      exact ⟨0, CertiLean.Runtime.LiteralEvaluation.heapBudget step⟩
  | intOfNat _ step =>
      rcases step with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
      · exact ⟨0, .of_heap rfl rfl⟩
      · exact ⟨0, .allocate rfl⟩
  | intArith _ _ step =>
      unfold CertiLean.Source.Model.IntOp.Result at step
      split at step
      · exact ⟨1, .increment step.2⟩
      · rcases step with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact ⟨0, .of_heap rfl rfl⟩
        · exact ⟨0, .allocate rfl⟩
  | natMod _ _ step =>
      unfold CertiLean.Source.Model.NatModResult at step
      split at step
      · exact ⟨1, .increment step.2⟩
      · exact ⟨0, CertiLean.Runtime.LiteralEvaluation.heapBudget step⟩
  | intNatAbs _ kept step =>
      have ⟨spent, budget⟩ := CertiLean.Source.Model.NatAbsKept.heapBudget kept
      exact ⟨spent + 0, budget.trans (CertiLean.Runtime.LiteralEvaluation.heapBudget step)⟩
  | cAlias _ _ _ alias => exact alias
  | _ => exact ⟨0, .of_heap rfl rfl⟩

/-- The source primitives (`Source.Model.prims`) are budgeted: literals, boxes, unboxes,
decrements and deletes have the budget 0, every modeled extern has one (`Prim.heapBudget`), and
the other steps have none. -/
theorem _root_.CertiLean.Source.Model.prims_budgeted :
    CertiLean.Source.Model.prims.Budgeted where
  literal step := ⟨0, CertiLean.Runtime.LiteralEvaluation.heapBudget step⟩
  call step := CertiLean.Source.Model.Prim.heapBudget step
  partialApply step := step.elim
  applyClosure step := step.elim
  reset step := step.elim
  reuse step := step.elim
  box step := ⟨0, CertiLean.Runtime.BoxEvaluation.heapBudget step⟩
  unbox step := ⟨0, CertiLean.Runtime.UnboxEvaluation.heapBudget step⟩
  decrement step := ⟨0, CertiLean.Runtime.ReferenceDecrement.heapBudget step⟩
  delete step := ⟨0, CertiLean.Runtime.DeleteObject.heapBudget step⟩

/-- Budgeted primitives stay budgeted with the partial applications of the closed models
(`closurePartialApply`, budget 0). -/
theorem _root_.CertiLean.Runtime.Primitives.Budgeted.withPartialApply
    {primitives : CertiLean.Runtime.Primitives} (budgeted : primitives.Budgeted)
    (globals : GlobalInfo) : (primitives.withPartialApply globals).Budgeted :=
  { budgeted with
    partialApply := fun step => ⟨0, CertiLean.Runtime.closurePartialApply.heapBudget step⟩ }

/-- Budgeted primitives stay budgeted with closure applications that have a budget. -/
theorem _root_.CertiLean.Runtime.Primitives.Budgeted.withApplyClosure
    {primitives : CertiLean.Runtime.Primitives} (budgeted : primitives.Budgeted)
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (applied : ∀ {closure arguments state later result}, applyClosure closure arguments state later
      result → ∃ spent, HeapBudget spent state later) :
    (primitives.withApplyClosure applyClosure).Budgeted :=
  { budgeted with applyClosure := applied }

/-- **Closed models are budgeted.** When `primitives` is budgeted, so is
`primitives.closeCallsAt globals P`, for every program `P` and arities `globals`: a call of a
declaration of `P` runs its body from the caller's heap (`Source.Model.enter`, `bindParams`) and
returns its heap (`Source.Model.leave`), so it has the budget of the run of the body
(`HeapBudget.ofCall`, by induction over closed calls, `Source.closedCall_induction`). -/
theorem _root_.CertiLean.Runtime.Primitives.Budgeted.closeCallsAt
    {primitives : CertiLean.Runtime.Primitives} (budgeted : primitives.Budgeted)
    (globals : GlobalInfo) (P : List (Decl .impure)) :
    (primitives.closeCallsAt globals P).Budgeted :=
  { budgeted.withPartialApply globals with
    call := fun step => CertiLean.Source.closedCall_induction
      (T := fun _ _ state later _ => ∃ spent, HeapBudget spent state later)
      (fun _ _ _ _ _ step => budgeted.call step)
      (fun R _ inner _ _ _ _ _ _ _ _ _ bound run => by
        have closed : CertiLean.Runtime.Primitives.Budgeted
            { primitives.withPartialApply globals with call := R } :=
          { budgeted.withPartialApply globals with call := fun step => inner _ _ _ _ _ step }
        exact HeapBudget.ofCall closed
          ((CertiLean.Source.bindParams_withCall (rt := CertiLean.Runtime.model
            (primitives.withPartialApply globals)) R _ _ _).trans bound) run) step }

/-- The increments of `lean_inc` on a list of values (`Increments`, one each) have the budget of
its length. -/
theorem _root_.CertiLean.Runtime.Increments.heapBudget {values state later}
    (steps : CertiLean.Runtime.Increments values state later) :
    HeapBudget values.length state later := by
  induction steps with
  | nil => exact .of_heap rfl rfl
  | cons first _ rest =>
      rw [List.length_cons, Nat.add_comm]
      exact (HeapBudget.increment first).trans rest

/-- A saturating closure application of `lean_apply_n` (`saturatingApplyClosure call`) has a
budget when every call of `call` has one: the exclusive application is the call, then the erasure
of the closure; the shared one increments the fixed arguments (`Increments.heapBudget`), calls,
then releases the closure (`SynchronousRelease.heapCountsAtMost`). For every call relation. -/
theorem _root_.CertiLean.Runtime.saturatingApplyClosure.heapBudget
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ {function arguments state later result}, call function arguments state later result →
      ∃ spent, HeapBudget spent state later)
    {closure arguments state later result}
    (step : CertiLean.Runtime.saturatingApplyClosure call closure arguments state later result) :
    ∃ spent, HeapBudget spent state later := by
  rcases step with ⟨_, _, _, _, _, _, _, _, _, _, _, called, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, increments, called, decrement⟩
  · have ⟨spent, budget⟩ := calls called
    exact ⟨spent + 0, budget.trans (.of_counts fun _ _ counts => counts.erase _)⟩
  · have ⟨spent, budget⟩ := calls called
    exact ⟨_, (increments.heapBudget.trans budget).trans
      (.of_counts fun _ _ counts => decrement.heapCountsAtMost counts)⟩

/-- A matched closure application (`MatchedApplyClosure call`, a saturating application with its
heap side conditions) has a budget when every call of `call` has one. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.heapBudget
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ {function arguments state later result}, call function arguments state later result →
      ∃ spent, HeapBudget spent state later)
    {closure arguments state later result}
    (step : MatchedApplyClosure call closure arguments state later result) :
    ∃ spent, HeapBudget spent state later :=
  CertiLean.Runtime.saturatingApplyClosure.heapBudget calls
    (step.imp (fun matched => matched.1) (fun matched => matched.1))

/-- The caller conditions of the closure claims (`ClosureCallerReady`) are an entry premise kept by
the pair of a non-final source decrement and its count write, at every projection identifiers and
code map: `AllocationStateRelation.decrement`, `CountsReady.decrement` and
`EmbeddedClosureHeapRelation.keepsDecrement`. -/
theorem ClosureCallerReady.keepsDecrement (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) :
    KeepsDecrement fun allocation state memory =>
      ClosureCallerReady projectionIds code allocation state memory := by
  intro _ _ _ _ _ _ _ _ _ _ _ step effect ready
  obtain ⟨relation, counts, closures⟩ := ready
  exact ⟨relation.decrement step effect, counts.decrement relation step effect,
    EmbeddedClosureHeapRelation.keepsDecrement code relation step effect closures⟩

/-- The caller conditions of the closure claims (`ClosureCallerReady`) are an entry premise kept by
the pair of the source erasure of a heap object and the free of a range of its block, at every
projection identifiers and code map: `AllocationStateRelation.release`, `CountsReady.release` and
`EmbeddedClosureHeapRelation.keepsRelease`. -/
theorem ClosureCallerReady.keepsRelease (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) :
    KeepsRelease fun allocation state memory =>
      ClosureCallerReady projectionIds code allocation state memory := by
  intro _ _ _ _ _ _ _ _ _ _ _ lookup freedEquation ready
  obtain ⟨relation, counts, closures⟩ := ready
  exact ⟨relation.release lookup freedEquation, counts.release relation lookup freedEquation,
    EmbeddedClosureHeapRelation.keepsRelease code relation lookup freedEquation closures⟩

section Shared

variable {projectionIds : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {code : Name → Value} {closures : Bool} {increments : Nat} {allocation : BlockAllocation}
  {state : CertiLean.Runtime.State} {memory : Memory.State}
  {roots : List CertiLean.Runtime.Value}

/-- **A call that releases its arguments and returns a word.** From every `ClosureSharedReached`
whose roots are the arguments of a call followed by `rest`, a call of other emitted code that
releases its arguments in the source and returns a tagged word, at a world that extends the old
one and a memory with the caller conditions at `projectionIds`, reaches the memory whose roots are
the word followed by `rest`, with no more increments (`ClosureSharedReached.returned`: the release
keeps the other roots ready, `ArgumentsReady.release` and `ArgumentsReady.tagged`, and the counts
bounded, `SynchronousRelease.heapCountsAtMost`). For every program and code map. -/
theorem ClosureSharedReached.called {later : BlockAllocation}
    {returnState : CertiLean.Runtime.State} {laterMemory : Memory.State}
    {arguments rest : List CertiLean.Runtime.Value} {word : Nat}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation
      state memory (arguments ++ rest))
    (release : CertiLean.Runtime.SynchronousRelease arguments state [] returnState)
    (grown : allocation.Extends later)
    (ready : ClosureCallerReady projectionIds code later returnState laterMemory) :
    ClosureSharedReached projectionIds program code closures increments later returnState
      laterMemory (.tagged word :: rest) :=
  .returned (extra := 0) reached
    (fun argumentsReady =>
      (argumentsReady.release (release.append rest)).tagged (values := []) word)
    release.heapCountsAtMost grown ready

/-- **A call of a relation whose calls keep worklists ready.** From every `ClosureSharedReached`
with released closures whose roots are the arguments of a call followed by `rest`, a source call
of a call relation that keeps worklists ready (`CallsKeepReady`, which `ReleasingWordCalls` and
`TaggedWordCalls` meet), at a return state whose counts meet the bound with `extra` more
increments, a world that extends the old one and a memory with the caller conditions at
`projectionIds`, reaches the memory whose roots are the result followed by `rest`
(`ClosureSharedReached.returned`, its source fact from the call relation at the frame `rest`). The
result may be an object. For every program, code map and call relation. -/
theorem ClosureSharedReached.calledReady
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReady call) {function : Lean.Name} {extra : Nat} {later : BlockAllocation}
    {returnState : CertiLean.Runtime.State} {laterMemory : Memory.State}
    {arguments rest : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code true increments allocation state
      memory (arguments ++ rest))
    (called : call function arguments state returnState result)
    (bounded : HeapCountsAtMost (1 + increments) state →
      HeapCountsAtMost (1 + (increments + extra)) returnState)
    (grown : allocation.Extends later)
    (ready : ClosureCallerReady projectionIds code later returnState laterMemory) :
    ClosureSharedReached projectionIds program code true (increments + extra) later returnState
      laterMemory (result :: rest) :=
  .returned reached (calls called none rest fun _ none => nomatch none) bounded grown ready

/-- **A closure application that keeps worklists ready.** From every `ClosureSharedReached` with
released closures whose roots are a closure, its arguments and `rest`, a source application of a
relation that keeps worklists ready (`ApplicationsKeepReady`, which the matched exclusive and
shared applications of calls that keep worklists ready and take no stopped count meet,
`MatchedApplyClosure.keepsReady`), at a return state whose counts meet the bound with `extra` more
increments, a world that extends the old one and a memory with the caller conditions at
`projectionIds`, reaches the memory whose roots are the result followed by `rest`
(`ClosureSharedReached.returned` at the arguments `closure :: values`). For every program, code
map and application relation. -/
theorem ClosureSharedReached.applied
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (applications : CertiLean.Runtime.ApplicationsKeepReady applyClosure) {extra : Nat}
    {later : BlockAllocation} {returnState : CertiLean.Runtime.State}
    {laterMemory : Memory.State} {closure result : CertiLean.Runtime.Value}
    {values rest : List CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code true increments allocation state
      memory (closure :: values ++ rest))
    (application : applyClosure closure values state returnState result)
    (bounded : HeapCountsAtMost (1 + increments) state →
      HeapCountsAtMost (1 + (increments + extra)) returnState)
    (grown : allocation.Extends later)
    (ready : ClosureCallerReady projectionIds code later returnState laterMemory) :
    ClosureSharedReached projectionIds program code true (increments + extra) later returnState
      laterMemory (result :: rest) :=
  .returned (arguments := closure :: values) reached (applications application rest) bounded grown
    ready

/-- **The counts of a shared state.** While `1 + increments < 2 ^ 31`, every object of the source
heap of a `ClosureSharedReached` state is single-threaded with a count at most `1 + increments`
and lies below the frontier: the roots' objects have the count 1
(`ClosureEntryReached.heap_singleThreaded_one`), an increment by `count` adds `count` to one
count below the 32-bit limit (`RefCount.increment_singleThreaded_of_lt`), and a constructor object
or closure has the count 1 at the old frontier, a non-final decrement lowers one count
(`HeapCountsAtMost.decrement`), a free keeps the bound (`SynchronousRelease.heapCountsAtMost`),
and a call raises it by its `extra` (its premise). For every program and code map. -/
theorem ClosureSharedReached.counts
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots)
    (fits : 1 + increments < 2 ^ 31) : HeapCountsAtMost (1 + increments) state := by
  induction reached with
  | roots reached =>
      intro address object lookup
      obtain ⟨single, below⟩ := reached.entry.heap_singleThreaded_one address object lookup
      exact ⟨1, single, Nat.le_refl _, below⟩
  | @share increments _ state _ _ _ _ _ count _ _ _ _ step _ ih =>
      have earlier := ih (by omega)
      intro address object lookup
      cases step with
      | taggedChecked =>
          obtain ⟨references, single, bounded, below⟩ := earlier address object lookup
          exact ⟨references, single, by omega, below⟩
      | @heap held target _ _ _ heldLookup =>
          by_cases same : address = target
          · subst same
            simp only [CertiLean.Runtime.State.replaceObject,
              CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
            subst lookup
            obtain ⟨references, single, bounded, below⟩ := earlier address held heldLookup
            refine ⟨references + count.toNat, ?_, by omega, below⟩
            simp only [CertiLean.Runtime.HeapObject.withReferences, single]
            exact CertiLean.Runtime.RefCount.increment_singleThreaded_of_lt (by omega)
          · simp only [CertiLean.Runtime.State.replaceObject,
              CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at lookup
            obtain ⟨references, single, bounded, below⟩ := earlier address object lookup
            exact ⟨references, single, by omega, below⟩
  | sub _ _ ih => exact ih fits
  | @construct _ _ state _ _ info fields _ _ _ _ _ _ _ _ _ ih =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_self,
          Option.some.injEq] at lookup
        subst lookup
        exact ⟨1, rfl, by omega, Nat.lt_succ_self _⟩
      · simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh]
          at lookup
        obtain ⟨references, single, bounded, below⟩ := ih fits address object lookup
        exact ⟨references, single, bounded, Nat.lt_succ_of_lt below⟩
  | @place _ _ state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateClosure,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_self,
          Option.some.injEq] at lookup
        subst lookup
        exact ⟨1, rfl, by omega, Nat.lt_succ_self _⟩
      · simp only [CertiLean.Runtime.State.allocateClosure,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh]
          at lookup
        obtain ⟨references, single, bounded, below⟩ := ih fits address object lookup
        exact ⟨references, single, bounded, Nat.lt_succ_of_lt below⟩
  | drop _ step _ ih => exact (ih fits).decrement step
  | free _ release _ ih => exact release.heapCountsAtMost (ih fits)
  | returned _ _ bounded _ _ ih => exact bounded (ih (by omega))

/-- **Shared states have room for the increments of a claim.** Every source state of a
`ClosureSharedReached` has room for increments by `room` in total (`CountsFit room`) when
`1 + increments + room < 2 ^ 31`, by `ClosureSharedReached.counts`. For every program, code map and
room. -/
theorem ClosureSharedReached.countsFit
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots)
    {room : Nat} (fits : 1 + increments + room < 2 ^ 31) : CountsFit room state := by
  intro address object lookup
  obtain ⟨references, single, bounded, _⟩ := reached.counts (by omega) address object lookup
  rw [single]
  show references + room < 2 ^ 31
  omega

/-- **A call of a relation whose runs keep their caller's frame.** From every
`ClosureSharedReached` without released closures whose roots are the arguments of a call followed
by `rest`, with room for `headroom` more increments (`1 + increments + headroom < 2 ^ 31`), a source
call of a call relation whose calls keep counted frames (`RunCallsKeep` from `headroom`, which the
body runs of a declaration with a strict `LocalsRunReady` meet, `RunCallTarget.bodyRuns_keeps`),
at a return state whose counts meet the bound with `extra` more increments, at a world that
extends the old one and a memory with the caller conditions at `projectionIds`, reaches the memory
whose roots are the result followed by `rest` (`ClosureSharedReached.returned`: the roots are
`ArgumentsReady`, so `CountedArgumentsReady`, the call keeps that beside `rest`, and the bound
makes the return heap single-threaded, `HeapCountsAtMost.singleThreaded`). The result may be an
object. For every program, code map and call relation. -/
theorem ClosureSharedReached.calledRun
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {function : Lean.Name} {headroom finalHeadroom : Nat}
    (calls : CertiLean.Runtime.RunCallsKeep call function headroom finalHeadroom) {extra : Nat}
    {later : BlockAllocation} {returnState : CertiLean.Runtime.State}
    {laterMemory : Memory.State} {arguments rest : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code false increments allocation state
      memory (arguments ++ rest))
    (room : 1 + increments + headroom < 2 ^ 31)
    (called : call function arguments state returnState result)
    (bounded : HeapCountsAtMost (1 + increments) state →
      HeapCountsAtMost (1 + (increments + extra)) returnState)
    (grown : allocation.Extends later)
    (ready : ClosureCallerReady projectionIds code later returnState laterMemory) :
    ClosureSharedReached projectionIds program code false (increments + extra) later returnState
      laterMemory (result :: rest) :=
  .returned reached
    (fun argumentsReady =>
      have kept := ((calls called).2 rest argumentsReady.counted (reached.countsFit room)).1
      ⟨kept.1, kept.2.1, (bounded (reached.counts (by omega))).singleThreaded, kept.2.2.2.1⟩)
    bounded grown ready

/-- **Every shared memory meets the caller conditions.** Every world, source state and memory of a
`ClosureSharedReached` meet `ClosureCallerReady` at its projection identifiers: the roots by
`ClosureEntryReached.ready`, each increment with its count write by
`AllocationStateRelation.increment`, `CountsReady.increment_zero` and
`EmbeddedClosureHeapRelation.keepsIncrementZero`, each constructor object by
`ClosureCallerReady.construct`, each closure by `ClosureRuntimeLayer.closureInitialization_memory`
and `ClosureCallerReady.closureBlock`, each decrement with its count write by
`ClosureCallerReady.keepsDecrement`, each free by `ClosureCallerReady.keepsDecrement` and
`ClosureCallerReady.keepsRelease`, each return of a call by its assumed field `ready` (so this does
not prove the conditions after an arbitrary emitted call: whoever builds a `returned` step supplies
them, as `ModuleEntryClosureSpinesRefinesTo.sharedRun` does). For every program and code map. -/
theorem ClosureSharedReached.ready
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots) :
    ClosureCallerReady projectionIds code allocation state memory := by
  induction reached with
  | roots reached => exact reached.entry.ready projectionIds
  | share _ _ small step effect ready =>
      obtain ⟨relation, counts, closures⟩ := ready
      exact ⟨relation.increment small step effect, counts.increment_zero relation small step effect,
        EmbeddedClosureHeapRelation.keepsIncrementZero code relation small step effect closures⟩
  | sub _ _ ready => exact ready
  | construct _ readiness arity lengths related objects allocated ready =>
      exact (ready.construct readiness arity lengths related objects allocated).1
  | place _ _ _ numFixedFit codePointer lengths related objects allocated set ready =>
      obtain ⟨fresh, preservation, frontier⟩ :=
        ClosureRuntimeLayer.closureInitialization_memory codePointer lengths related objects
          allocated set
      exact (ready.closureBlock numFixedFit objects fresh preservation frontier).1
  | drop _ step effect ready =>
      exact ClosureCallerReady.keepsDecrement projectionIds code ready.1 step effect ready
  | free _ _ keeps ready =>
      exact keeps _ (ClosureCallerReady.keepsDecrement projectionIds code)
        (ClosureCallerReady.keepsRelease projectionIds code) ready
  | returned _ _ _ _ ready => exact ready

/-- **Shared roots are ready arguments.** While `1 + increments < 2 ^ 31`, the roots of every
`ClosureSharedReached` meet `ArgumentsReady` at its source state: the roots by
`ClosureRootsReached.argumentsReady`, each increment by `ArgumentsReady.increment` (the counts
have room, `ClosureSharedReached.counts`), each drop by `ReleaseReady.sub`, each constructor object
by `ReleaseReady.allocateConstructor` and `State.FieldsBelowNext.allocateConstructor`, each
closure by `ReleaseReady.allocateClosure` and `State.FieldsBelowNext.allocate` (its fields or
fixed arguments are reached, so below the frontier), each decrement by `ArgumentsReady.release` (a
non-final release step), each free by `ArgumentsReady.release` of its release, each call by its
premise on the source return. For every program and code map. -/
theorem ClosureSharedReached.argumentsReady
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots)
    (fits : 1 + increments < 2 ^ 31) :
    CertiLean.Runtime.ArgumentsReady roots state closures := by
  induction reached with
  | roots reached => exact reached.argumentsReady
  | @share increments _ state _ _ _ _ _ count _ prior held _ step _ ih =>
      have bound := prior.counts (by omega)
      exact (ih (by omega)).increment held
        (fun address object references _ lookup single => by
          obtain ⟨counted, same, bounded, _⟩ := bound address object lookup
          rw [single] at same
          cases same
          omega) step
  | sub _ fewer ih => exact ⟨(ih fits).1.sub fewer, (ih fits).2⟩
  | construct prior readiness arity lengths related objects allocated ih =>
      obtain ⟨release, bounded, _, fields⟩ := ih fits
      have counts :=
        (ClosureSharedReached.construct prior readiness arity lengths related objects
          allocated).counts fits
      refine ⟨release.allocateConstructor bounded fields, fun address object lookup => ?_,
        fun address object lookup => ?_, fields.allocateConstructor fun address member => ?_⟩
      · obtain ⟨_, _, _, below⟩ := counts address object lookup
        exact below
      · obtain ⟨references, single, _⟩ := counts address object lookup
        exact ⟨references, single⟩
      · obtain ⟨object, lookup, _⟩ := release address (.root (List.mem_append_left _ member))
        exact bounded address object lookup
  | place prior withClosures arityFit numFixedFit codePointer lengths related objects allocated set
      ih =>
      subst withClosures
      obtain ⟨release, bounded, _, fields⟩ := ih fits
      have counts :=
        (ClosureSharedReached.place prior rfl arityFit numFixedFit codePointer lengths related
          objects allocated set).counts fits
      refine ⟨release.allocateClosure bounded fields (Nat.lt_trans numFixedFit arityFit),
        fun address object lookup => ?_, fun address object lookup => ?_,
        @CertiLean.Runtime.State.FieldsBelowNext.allocate _
          (CertiLean.Runtime.HeapObject.initialClosure _ _ _) fields fun address named => ?_⟩
      · obtain ⟨_, _, _, below⟩ := counts address object lookup
        exact below
      · obtain ⟨references, single, _⟩ := counts address object lookup
        exact ⟨references, single⟩
      · obtain ⟨object, lookup, _⟩ :=
          release address (.root (List.mem_append_left _ (List.count_pos_iff.mp named)))
        exact bounded address object lookup
  | drop _ step _ ih =>
      cases step with
      | heap lookup decremented =>
          exact (ih fits).release (.tail (.nonfinal lookup decremented) (.refl _ _))
  | @free _ _ _ _ _ _ _ rest _ release _ ih => exact (ih fits).release (release.append rest)
  | returned _ keeps _ _ _ ih => exact keeps (ih (by omega))

/-- **A call that keeps its frame and a single-threaded heap bounds its counts.** For every call
of a relation whose calls keep counted frames (`RunCallsKeep` from `headroom` to
`finalHeadroom`), from `CountedArgumentsReady` arguments beside a frame with room for `headroom`
more increments, a return state whose heap is single-threaded has every count at most `bound`
when `2 ^ 31 ≤ 1 + bound + finalHeadroom`: the room `CountsFit finalHeadroom` at the return
bounds each count, and `CountedArgumentsReady` there gives the frontier. For every call
relation. -/
theorem _root_.CertiLean.Runtime.RunCallsKeep.heapCountsAtMost
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {function : Lean.Name} {headroom finalHeadroom bound : Nat}
    (calls : CertiLean.Runtime.RunCallsKeep call function headroom finalHeadroom)
    {arguments frame : List CertiLean.Runtime.Value}
    {state returnState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (called : call function arguments state returnState result)
    (counted : CertiLean.Runtime.CountedArgumentsReady (arguments ++ frame) state)
    (fits : CountsFit headroom state) (single : returnState.SingleThreadedHeap)
    (total : 2 ^ 31 ≤ 1 + bound + finalHeadroom) : HeapCountsAtMost bound returnState := by
  intro address object lookup
  have kept := (calls called).2 frame counted fits
  obtain ⟨references, threaded⟩ := single address object lookup
  have fit := kept.2 address object lookup
  rw [threaded] at fit
  change references + finalHeadroom < 2 ^ 31 at fit
  exact ⟨references, threaded, by omega, kept.1.2.1 address object lookup⟩

/-- **A body run keeps single-threaded heaps, from a law of its body.** Every body run of
`declaration` on `code` in the model of `primitives` from a state whose heap is single-threaded
ends in a state whose heap is single-threaded, when every terminating execution of `code` from
such a state does (`run`): the entry state of the run has the heap of the caller state, and the
caller's state after the run that of the body. It holds for every declaration and code. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_singleThreaded
    {primitives : CertiLean.Runtime.Primitives} {declaration : Decl .impure}
    {code : Code .impure}
    (run :
      ∀ {entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
            (.returned result bodyState) →
          entryState.SingleThreadedHeap → bodyState.SingleThreadedHeap)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called :
      RunCallTarget.bodyRuns primitives declaration code name values state finalState result)
    (single : state.SingleThreadedHeap) : finalState.SingleThreadedHeap := by
  obtain ⟨_, entryState, bodyState, bound, execution, rfl⟩ := called
  exact run (bodyState := bodyState) execution
    (CertiLean.bindParams_invariant (rt := CertiLean.Runtime.model primitives)
      CertiLean.Runtime.State.SingleThreadedHeap (fun _ _ _ holds => holds) bound single)

/-- `BodyKeepsReady primitives parameters code`: the law of a body with released closures. Every
terminating execution of `code` in the model of `primitives`, from an entry state where the values
of the locals `parameters` and a frame `frame` form an `ArgumentsReady` worklist, with the erased
closure `erased` (if any) erased from the state and kept in place by the execution, returns a
result that forms one with `frame`, in the final state with the same closure erased. -/
def BodyKeepsReady (primitives : CertiLean.Runtime.Primitives) (parameters : List FVarId)
    (code : Code .impure) : Prop :=
  ∀ ⦃entryState bodyState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄
    (erased : Option CertiLean.Runtime.Address) (frame : List CertiLean.Runtime.Value),
    (∀ address, erased = some address → bodyState.heap address = entryState.heap address) →
      CertiLean.Runtime.ArgumentsReady (parameters.filterMap entryState.read ++ frame)
          (erased.elim entryState entryState.eraseObject) true →
        Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
            (.returned result bodyState) →
          CertiLean.Runtime.ArgumentsReady (result :: frame)
            (erased.elim bodyState bodyState.eraseObject) true

/-- A body that returns its one owned local keeps worklists ready (`BodyKeepsReady`): its
execution keeps the state of its entry and returns the value of the local. For every primitives
and local. -/
theorem BodyKeepsReady.returned {primitives : CertiLean.Runtime.Primitives}
    (localId : FVarId) :
    BodyKeepsReady primitives [localId] (.return localId) := by
  intro entryState _ _ _ _ _ ready execution
  obtain ⟨value, readValue, returned⟩ := (CertiLean.Exec.return_iff _ _ _ _ _).1 execution
  have readValue : entryState.read localId = some value := readValue
  cases returned
  rw [List.filterMap_cons_some readValue, List.filterMap_nil] at ready
  exact ready

/-- **A body run keeps worklists ready, from a law of its body.** The body runs of `declaration`
on `code` in the model of `primitives` keep worklists ready with released closures
(`CallsKeepReady`, the premise `calls` of `ClosureSharedReached.exists_returnReady`) when the body
meets `BodyKeepsReady` on the parameters of `declaration` (`run`): the entry state of a run has the
heap and the frontier of the caller state and reads the arguments at the parameters (distinct
names), and the caller's state after the run has the heap and the frontier of the body's final
state. It holds for every declaration and code. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_keepsReadyWith
    {primitives : CertiLean.Runtime.Primitives} {declaration : Decl .impure}
    {code : Code .impure}
    (run : BodyKeepsReady primitives (declaration.params.toList.map Param.fvarId) code)
    (nodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup) :
    CallsKeepReady (RunCallTarget.bodyRuns primitives declaration code) := by
  intro _ arguments state _ result called erased frame inPlace ready
  obtain ⟨_, entryState, bodyState, bound, execution, rfl⟩ := called
  obtain ⟨read, heap, next, _⟩ :=
    CertiLean.Runtime.State.filterMap_read_of_bindParams nodup bound
  have entry :
      CertiLean.Runtime.ArgumentsReady
        ((declaration.params.toList.map Param.fvarId).filterMap entryState.read ++ frame)
        (erased.elim entryState entryState.eraseObject) true := by
    rw [read]
    cases erased with
    | none => exact ready.of_heap_eq heap next
    | some address =>
      exact ready.of_heap_eq
        (show entryState.heap.erase address = state.heap.erase address by rw [heap]; try rfl) next
  have after := run erased frame
    (fun address named => by rw [heap]; exact inPlace address named) entry execution
  cases erased with
  | none => exact after.of_heap_eq rfl rfl
  | some address => exact after.of_heap_eq rfl rfl

/-- **The closed model of a module keeps worklists ready, from the laws of its bodies.** Every call
of `primitives.closeCallsAt globals P` keeps worklists ready with released closures
(`CallsKeepReady`) when the calls of `primitives` do (`base`) and the body of every declaration of
`P` meets `BodyKeepsReady` on its parameters (distinct names) in the model whose calls are any
relation `R` that keeps worklists ready (`bodies`): by `Source.closedCall_induction`, a call of
the closed model is a call of `primitives` or a body run whose own calls keep worklists ready, and
`RunCallTarget.bodyRuns_keepsReadyWith` turns the law of the body into that of the run. For every
module, primitives and table of arities. -/
theorem _root_.CertiLean.Runtime.Primitives.closeCallsAt_keepsReady
    {primitives : CertiLean.Runtime.Primitives} (base : CallsKeepReady primitives.call)
    {globals : GlobalInfo} {P : List (Decl .impure)}
    (bodies :
      ∀ (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
          CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop),
        CallsKeepReady R → ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
          BodyKeepsReady { primitives.withPartialApply globals with call := R }
            (declaration.params.toList.map Param.fvarId) body)
    (nodup : ∀ declaration ∈ P,
      (declaration.params.toList.map fun param => param.fvarId.name).Nodup) :
    CallsKeepReady (primitives.closeCallsAt globals P).call := by
  intro _ _ _ _ _ called
  exact CertiLean.Source.closedCall_induction
    (rt := CertiLean.Runtime.model (primitives.withPartialApply globals))
    (T := fun (_ : Name) (arguments : List CertiLean.Runtime.Value)
        (state returnState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) =>
      ∀ (erased : Option CertiLean.Runtime.Address) (frame : List CertiLean.Runtime.Value),
        (∀ address, erased = some address → returnState.heap address = state.heap address) →
          CertiLean.Runtime.ArgumentsReady (arguments ++ frame)
              (erased.elim state state.eraseObject) true →
            CertiLean.Runtime.ArgumentsReady (result :: frame)
              (erased.elim returnState returnState.eraseObject) true)
    (fun _ _ _ _ _ step => base step)
    (fun R _ inner declaration member body value arguments state entryState result bodyState
        bound run => by
      have called : RunCallTarget.bodyRuns { primitives.withPartialApply globals with call := R }
          declaration body declaration.name arguments state
          (CertiLean.Source.Model.leave state bodyState) result :=
        ⟨rfl, entryState, bodyState,
          (CertiLean.Source.bindParams_withCall (rt := CertiLean.Runtime.model
            (primitives.withPartialApply globals)) R _ _ _).trans bound, run, rfl⟩
      exact RunCallTarget.bodyRuns_keepsReadyWith
        (bodies R (fun _ _ _ _ _ step => inner _ _ _ _ _ step) declaration member body value)
        (nodup declaration member) called)
    called

/-- **The body runs of a closed model keep worklists ready, from the laws of the bodies.** Under
the premises of `Primitives.closeCallsAt_keepsReady`, the body runs of every declaration of `P`
with body `body` in `primitives.closeCallsAt globals P` keep worklists ready with released closures:
the premise `calls` of `ClosureSharedReached.exists_returnReady` (at the closed model of
`Source.Model.prims.withApplyClosure applyClosure`). For every module, declaration and body. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_keepsReadyClosed
    {primitives : CertiLean.Runtime.Primitives} (base : CallsKeepReady primitives.call)
    {globals : GlobalInfo} {P : List (Decl .impure)}
    (bodies :
      ∀ (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
          CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop),
        CallsKeepReady R → ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
          BodyKeepsReady { primitives.withPartialApply globals with call := R }
            (declaration.params.toList.map Param.fvarId) body)
    (nodup : ∀ declaration ∈ P,
      (declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    {declaration : Decl .impure} (member : declaration ∈ P) {body : Code .impure}
    (value : declaration.value = .code body) :
    CallsKeepReady (RunCallTarget.bodyRuns (primitives.closeCallsAt globals P) declaration body) :=
  RunCallTarget.bodyRuns_keepsReadyWith
    (bodies _ (CertiLean.Runtime.Primitives.closeCallsAt_keepsReady base bodies nodup)
      declaration member body value)
    (nodup declaration member)

/-- **A call of a relation whose runs keep frames and single-threaded heaps.** As
`ClosureSharedReached.calledRun`, with the count bound of the return state derived instead of
assumed: when the call keeps the heap single-threaded, the room `CountsFit finalHeadroom` that
`RunCallsKeep` gives at the return bounds every count there by `2 ^ 31 - 1 - finalHeadroom`, so the
class continues with `extra` more increments for every `extra` with
`2 ^ 31 ≤ 2 + increments + extra + finalHeadroom` (room for `finalHeadroom - 1` more
increments after the call; `RunCallsKeep.heapCountsAtMost`). For every program, code map and call
relation. -/
theorem ClosureSharedReached.calledSingle
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {function : Lean.Name} {headroom finalHeadroom : Nat}
    (calls : CertiLean.Runtime.RunCallsKeep call function headroom finalHeadroom) {extra : Nat}
    {later : BlockAllocation} {returnState : CertiLean.Runtime.State}
    {laterMemory : Memory.State} {arguments rest : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code false increments allocation state
      memory (arguments ++ rest))
    (room : 1 + increments + headroom < 2 ^ 31)
    (called : call function arguments state returnState result)
    (single : state.SingleThreadedHeap → returnState.SingleThreadedHeap)
    (total : 2 ^ 31 ≤ 2 + increments + extra + finalHeadroom)
    (grown : allocation.Extends later)
    (ready : ClosureCallerReady projectionIds code later returnState laterMemory) :
    ClosureSharedReached projectionIds program code false (increments + extra) later returnState
      laterMemory (result :: rest) :=
  reached.calledRun calls room called
    (fun counts =>
      calls.heapCountsAtMost called (reached.argumentsReady (by omega)).counted
        (reached.countsFit room) (single counts.singleThreaded) (by omega))
    grown ready

/-- **The count bound of a body run, from a single-threaded law of its body.** For a body run of
`declaration` on `body` from arguments at the front of the roots of a `ClosureSharedReached`
without closures, when the body runs keep their caller's counted frame (`Runtime.RunCallsKeep`)
and every terminating execution of `body` from a heap whose counts are at most `1 + increments`
ends in a single-threaded heap (`law`), the counts of the caller's state after the run meet the
bound with `extra` more increments for every `extra` with
`2 ^ 31 ≤ 2 + increments + extra + finalHeadroom`: the count bound premise of
`ClosureSharedReached.exists_returnRun` (`RunCallsKeep.heapCountsAtMost`; the entry state of the
run has the caller's heap). The law starts from the count bound, not from any single-threaded
heap: an increment of a count at `2 ^ 31 - 1` saturates it (`RefCount.increment`), so a body
with an increment keeps single-threaded heaps only within a count budget. For every program,
primitives, declaration and body. -/
theorem ClosureSharedReached.runBounded {primitives : CertiLean.Runtime.Primitives}
    {declaration : Decl .impure} {body : Code .impure} {headroom finalHeadroom extra : Nat}
    (calls : CertiLean.Runtime.RunCallsKeep (RunCallTarget.bodyRuns primitives declaration body)
      declaration.name headroom finalHeadroom)
    (law :
      ∀ {entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState body
            (.returned result bodyState) →
          HeapCountsAtMost (1 + increments) entryState → bodyState.SingleThreadedHeap)
    {arguments rest : List CertiLean.Runtime.Value}
    {entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound : bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
      (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState body
      (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code false increments allocation state
      memory (arguments ++ rest))
    (room : 1 + increments + headroom < 2 ^ 31)
    (total : 2 ^ 31 ≤ 2 + increments + extra + finalHeadroom) :
    HeapCountsAtMost (1 + increments) state →
      HeapCountsAtMost (1 + (increments + extra)) (Source.Model.leave state bodyState) :=
  fun counts =>
    calls.heapCountsAtMost ⟨rfl, entryState, bodyState, bound, execution, rfl⟩
      (reached.argumentsReady (by omega)).counted (reached.countsFit room)
      (law (bodyState := bodyState) execution
        (CertiLean.bindParams_invariant (rt := CertiLean.Runtime.model primitives)
          (HeapCountsAtMost (1 + increments)) (fun _ _ _ holds => holds) bound counts))
      (by omega)

/-- **An increment can be taken from every shared memory.** From every `ClosureSharedReached`
whose roots reach an object of its source heap, the emitted increment of that object by
`count ≤ LEAN_RC_INC_MAX` has a count write
(`RefCountRuntimeLayer.exists_incrementMemory_of_encodes` at the count word that `CountsReady 0`
of `ClosureSharedReached.ready` gives), so the memory with `count` more names of the object in
the roots is reached (`ClosureSharedReached.share`). For every program and code map. -/
theorem ClosureSharedReached.exists_share {address : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {count : USize} (check : Bool)
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots)
    (held : CertiLean.Runtime.Reaches state roots address)
    (lookup : state.heap address = some object)
    (small : count ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX) :
    ∃ laterMemory, ClosureSharedReached projectionIds program code closures
      (increments + count.toNat) allocation
      (state.replaceObject address
        (object.withReferences (object.header.references.increment count.toNat)))
      laterMemory (List.replicate count.toNat (.heap address) ++ roots) := by
  obtain ⟨_, counts, _⟩ := reached.ready
  obtain ⟨⟨_, countAt, encodes⟩, _, writable⟩ := counts address object lookup
  obtain ⟨laterMemory, effect⟩ :=
    RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := count) countAt encodes writable
  exact ⟨laterMemory, .share reached
    (fun _ same => CertiLean.Runtime.Value.heap.inj same ▸ held) small
    (.heap (check := check) lookup) effect⟩

/-- **A projected field can be shared from every shared memory.** From every
`ClosureSharedReached` whose roots reach a constructor object of its source heap, while
`1 + increments < 2 ^ 31`, every object field of that object is an allocated object that the roots
reach: the holder is single-threaded (`ClosureSharedReached.counts`) and every reached object is
allocated (`ClosureSharedReached.argumentsReady`). So the emitted increment by
`count ≤ LEAN_RC_INC_MAX` of the field that `lean_ctor_get` reads (a read, which keeps the memory)
has a count write, and the memory with `count` more names of the field in the roots is reached
(`ClosureSharedReached.exists_share`). For every program and code map. -/
theorem ClosureSharedReached.exists_project {holder address : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {objectFields : List CertiLean.Runtime.Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8} {count : USize} (check : Bool)
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots)
    (fits : 1 + increments < 2 ^ 31)
    (held : CertiLean.Runtime.Reaches state roots holder)
    (lookup : state.heap holder = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (member : .heap address ∈ objectFields)
    (small : count ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX) :
    ∃ field, state.heap address = some field ∧ ∃ laterMemory,
      ClosureSharedReached projectionIds program code closures (increments + count.toNat)
        allocation
        (state.replaceObject address
          (field.withReferences (field.header.references.increment count.toNat)))
        laterMemory (List.replicate count.toNat (.heap address) ++ roots) := by
  obtain ⟨references, single, -⟩ := reached.counts fits holder object lookup
  have fieldReached : CertiLean.Runtime.Reaches state roots address :=
    .field held lookup single payload member
  obtain ⟨release, -⟩ := reached.argumentsReady fits
  obtain ⟨field, fieldLookup, -⟩ := release address fieldReached
  exact ⟨field, fieldLookup, reached.exists_share check fieldReached fieldLookup small⟩

/-- **A root named twice has a count above 1.** In every `ClosureSharedReached` whose roots name an
object at their head and once more, while `1 + increments < 2 ^ 31`, that object is single-threaded
with a count above 1: its count covers its two names (`ClosureSharedReached.argumentsReady`) and
every object is single-threaded (`ClosureSharedReached.counts`). For every program and code map. -/
theorem ClosureSharedReached.above_of_twice {address : CertiLean.Runtime.Address}
    {rest : List CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory (.heap address :: rest))
    (fits : 1 + increments < 2 ^ 31) (again : .heap address ∈ rest) :
    ∃ object references, state.heap address = some object ∧
      object.header.references = .singleThreaded references ∧ 1 < references := by
  obtain ⟨release, -⟩ := reached.argumentsReady fits
  obtain ⟨object, lookup, counted⟩ := release address (.root (List.mem_cons_self ..))
  obtain ⟨references, single, -⟩ := reached.counts fits address object lookup
  have twice : 2 ≤ (CertiLean.Runtime.Value.heap address :: rest).count (.heap address) := by
    rw [List.count_cons_self]
    exact Nat.succ_le_succ (List.count_pos_iff.mpr again)
  refine ⟨object, references, lookup, single, ?_⟩
  rcases counted with uncounted | ⟨counted, same, -, bound⟩
  · rw [single] at uncounted
    cases uncounted
  · rw [single] at same
    cases same
    omega

/-- **A decrement can be taken from every shared memory.** From every `ClosureSharedReached`
whose roots name an object at their head and once more, while `1 + increments < 2 ^ 31`, the
emitted non-final `lean_dec_ref` of that object has a count write: the object's count covers its
two names (`ClosureSharedReached.argumentsReady`), so it is above 1, and its count word is ready
(`CountsReady.exists_decrementMemory` at the counts of `ClosureSharedReached.ready`). So the memory
with the head name dropped is reached (`ClosureSharedReached.drop`). For every program and code
map. -/
theorem ClosureSharedReached.exists_drop {address : CertiLean.Runtime.Address}
    {rest : List CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory
      (.heap address :: rest))
    (fits : 1 + increments < 2 ^ 31) (again : .heap address ∈ rest) :
    ∃ later laterMemory,
      ClosureSharedReached projectionIds program code closures increments allocation later
        laterMemory rest := by
  obtain ⟨object, references, lookup, single, above⟩ := reached.above_of_twice fits again
  obtain ⟨_, counts, _⟩ := reached.ready
  obtain ⟨laterMemory, effect⟩ := counts.exists_decrementMemory lookup single above
  obtain ⟨lower, rfl⟩ : ∃ lower, references = lower + 2 := ⟨references - 2, by omega⟩
  exact ⟨_, laterMemory, .drop reached
    (.heap (check := false) (knownObjects := none) lookup (by rw [single]; rfl)) effect⟩

/-- **A reset of a root named twice is a drop.** From every `ClosureSharedReached` whose roots name
an object at their head and once more, while `1 + increments < 2 ^ 31`, every source reset of that
object (`Runtime.ResetEvaluation`) takes its shared branch, since the object's count is above 1
(`ClosureSharedReached.above_of_twice`), so it is not exclusive: its result is the erased value,
and its release of the object is the non-final decrement
(`SynchronousRelease.decrementNonfinal_of_not_final`), whose emitted `lean_dec_ref` has a count
write as in `ClosureSharedReached.exists_drop`. So the memory with the head name dropped is
reached at the source state of the reset (`ClosureSharedReached.drop`). A reset of a root named
once (the exclusive branch, which keeps the object as a cell for reuse) is not covered. For every
program and code map. -/
theorem ClosureSharedReached.exists_reset {address : CertiLean.Runtime.Address}
    {rest : List CertiLean.Runtime.Value} {fieldCount : Nat}
    {later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory (.heap address :: rest))
    (fits : 1 + increments < 2 ^ 31) (again : .heap address ∈ rest)
    (reset : CertiLean.Runtime.ResetEvaluation fieldCount (.heap address) state later result) :
    result = .erased ∧ ∃ laterMemory,
      ClosureSharedReached projectionIds program code closures increments allocation later
        laterMemory rest := by
  obtain ⟨object, references, lookup, single, above⟩ := reached.above_of_twice fits again
  obtain ⟨_, counts, _⟩ := reached.ready
  obtain ⟨laterMemory, effect⟩ := counts.exists_decrementMemory lookup single above
  cases reset with
  | exclusive found _ exclusive _ _ =>
      cases lookup.symm.trans found
      rw [single] at exclusive
      cases exclusive
      omega
  | shared found _ release =>
      cases lookup.symm.trans found
      refine ⟨rfl, laterMemory, .drop reached
        (release.decrementNonfinal_of_not_final lookup ?_ false none) effect⟩
      rw [single]
      intro final
      cases final
      omega

/-- **A reuse of a scalar token is a construction.** Every source reuse (`ReuseEvaluation`, the
semantics of `reuse`) whose token is a scalar value (the reset found no cell to keep) allocates a
fresh constructor object of the reused fields at `state.next`. So from every
`ClosureSharedReached` with the fields at the front of the roots, the memory of the emitted
`lean_alloc_ctor` and of the stores of the fields is reached at the reuse's source state with the
fresh object in their place (`ClosureSharedReached.construct`), since `lean_alloc_ctor` succeeds
from every memory. A reuse of a cell (a heap token, the in-place branch) is not covered. For every
program and code map. -/
theorem ClosureSharedReached.exists_reuse {info : Lean.Compiler.LCNF.CtorInfo}
    {fields rest : List SourceValue} {targets : List Value} {payload : Nat}
    {updateHeader : Bool} {later : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory (fields ++ rest))
    (readiness : CtorReady RuntimeLimits.lean64 info) (lengths : targets.length = fields.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fields)
    (reuse : CertiLean.Runtime.ReuseEvaluation (.tagged payload) info updateHeader fields state
      later result) :
    result = .heap state.next ∧ ∃ laterMemory,
      ClosureSharedReached projectionIds program code closures increments allocation.extend later
        laterMemory (result :: rest) := by
  cases reuse with
  | allocate arity =>
      obtain ⟨allocatedMemory, allocated⟩ :=
        ConstructorAllocationMemory.exists_transition memory info.cidx info.size info.usize
          info.ssize
      exact ⟨rfl, _, .construct reached readiness arity lengths related objects allocated⟩

/-- **A final decrement can be taken from every shared memory.** From every `ClosureSharedReached`
whose head root names an object of count 1, while `1 + increments < 2 ^ 31`, the emitted
`lean_dec_ref` of that object with its `lean_del_core` cascade
(`DecRef.exists_decRefCascadeExecution`) runs to a memory that keeps every premise kept by
decrements and frees, at every source release of the object to the empty worklist: the caller
conditions of `ClosureSharedReached.ready` give the state relation (at no local), the counts and
the closure heap, and `ClosureSharedReached.argumentsReady` gives the release worklist. So the
memory with the head root released is reached (`ClosureSharedReached.free`). For every program
whose runtime header meets the premises of the cascade, and every code map. -/
theorem ClosureSharedReached.exists_free (runtime : Runtime.Interface)
    {ids : CtorReleaseHeaderClight.Identifiers} (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        ids.projection.objectPointerType)
    (objectLayout :
      program.composites ids.projection.objectComposite = some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (decRefColdMember :
      (ids.decRefCold,
          .function (CtorReleaseHeaderClight.decRefColdFundef LP64ClightContext.context ids)) ∈
        program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter)
    {address : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {rest : List CertiLean.Runtime.Value}
    {later : CertiLean.Runtime.State}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory
      (.heap address :: rest))
    (fits : 1 + increments < 2 ^ 31) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (release : CertiLean.Runtime.SynchronousRelease [.heap address] state [] later) :
    ∃ laterMemory,
      ClosureSharedReached projectionIds program code closures increments allocation later
        laterMemory rest := by
  obtain ⟨relation, counts, closureHeap⟩ := reached.ready
  have head := (reached.argumentsReady fits).1.sub (worklist' := [.heap address]) fun value => by
    simp only [List.count_cons, List.count_nil]
    exact Nat.add_le_add_right (Nat.zero_le _) _
  obtain ⟨cascadeMemory, -, -, -, keeps, -⟩ :=
    DecRef.exists_decRefCascadeExecution program runtime includes pointerType objectLayout
      namesNodup getRcMember decRefColdMember secondDistinct callDistinct getRcDistinct
      decRefColdDistinct (composites := CompositeEnvironment.empty)
      (locals := HeapImage.noLocals)
      ⟨{ relation with
          avoidsReserved := fun _ _ ⟨_, _, found⟩ => by simp [HeapImage.noLocals] at found },
        by constructor <;> intros <;> simp_all [HeapImage.noLocals]⟩
      counts lookup single head release fun _ => ⟨code, closureHeap⟩
  exact ⟨cascadeMemory, .free reached release keeps⟩

end Shared

/-- **Closure calls run from every shared memory.** A closure claim run (`ClightCallRunAt` at the
invariant of the closure claims, `WithCounts 0 …` of `EmbeddedClosureHeapRelation`) under
`ArgumentsReady kept state closures` and `CountsFit room state` runs from every world and memory of
a `ClosureSharedReached` with the roots `kept` and `1 + increments + room < 2 ^ 31`, at argument
values related and cast to the parameter types, at every caller frame: the Clight call steps back
to the caller with a result related to the source result, in an extended world whose final memory
meets `ClosureCallerReady`. The premises come from `ClosureSharedReached.argumentsReady`,
`ClosureSharedReached.countsFit` and `ClosureSharedReached.ready`, so the caller's memory and
source state carry no premise. For every program, runtime, projection identifiers, code map,
function and claim of this form (the owned, spine and contract closure claims). -/
theorem ClosureSharedReached.call {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {closures : Bool} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments kept : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {room increments : Nat} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (run : CertiLean.Runtime.ArgumentsReady kept state closures → CountsFit room state →
      ClightCallRunAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds function resultTyped arguments state finalState result)
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory kept)
    (fits : 1 + increments + room < 2 ^ 31)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      ClosureCallerReady projectionIds code finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧ resultTyped result :=
  (reached.ready).call
    (run (reached.argumentsReady (by omega)) (reached.countsFit fits)) argumentsRelated casted
    caller callerLocals callerTemps continuation temporary

section Claims

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
  {arguments : List CertiLean.Runtime.Value}
  {state entryState bodyState : CertiLean.Runtime.State}
  {result : CertiLean.Runtime.Value} {increments : Nat} {allocation : BlockAllocation}
  {memory : Memory.State} {argumentValues : List Value}

/-- **The spine closure claim runs from every shared memory.** At every source run of `body` that
meets the tag, sharing, spine and typing premises of the claim on its arguments, the Clight call of
`function` runs from every world and memory of a `ClosureSharedReached` whose roots are the kept
arguments, when `1 + increments + room < 2 ^ 31`, at argument values related and cast to the
parameter types, at every caller frame, back to a memory that meets `ClosureCallerReady`
(`ClosureSharedReached.call`). The premises `ArgumentsReady` and `CountsFit room` of the claim, the
counts and the closure heap relation at the caller all come from the shared memory. For every
program, function and body. -/
theorem ModuleEntryClosureSpinesRefinesTo.sharedRun
    (refines : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory
      (keptArguments keep declaration.params.toList arguments))
    (fits : 1 + increments + room < 2 ^ 31)
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      ClosureCallerReady projectionIds code finalAllocation (Source.Model.leave state bodyState)
        finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type :=
  reached.call
    (fun ready fitsRoom => refines _ _ _ _ _ ready fitsRoom tags sharedValues spined typed bound
      execution)
    fits argumentsRelated casted caller callerLocals callerTemps continuation temporary

/-- **A returning call of a spine closure claim gives a shared memory, from a step of the class.**
At every source run of `body` as in `ModuleEntryClosureSpinesRefinesTo.sharedRun`, from every world
and memory of a `ClosureSharedReached` whose roots `roots` hold the kept arguments as a sublist,
when every world that extends the old one and memory with the caller conditions at the return state
reach a `ClosureSharedReached` of roots `finalRoots` with `after` increments (`step`), the Clight
call of `function` runs back to the caller with a result related to the source result, in a world
and memory of that class. The returning calls of the class (`ClosureSharedReached.returned`,
`calledRun`, `calledReady`) are such steps. For every program, function and body. -/
theorem ModuleEntryClosureSpinesRefinesTo.sharedReturn
    {roots finalRoots : List CertiLean.Runtime.Value} {after : Nat}
    (refines : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory roots)
    (covers : (keptArguments keep declaration.params.toList arguments).Sublist roots)
    (fits : 1 + increments + room < 2 ^ 31)
    (step : ∀ {later : BlockAllocation} {laterMemory : Memory.State}, allocation.Extends later →
      ClosureCallerReady projectionIds code later (Source.Model.leave state bodyState) laterMemory →
      ClosureSharedReached projectionIds program code closures after later
        (Source.Model.leave state bodyState) laterMemory finalRoots)
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      ClosureSharedReached projectionIds program code closures after finalAllocation
        (Source.Model.leave state bodyState) finalMemory finalRoots ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, grown, ready, related,
    typedResult⟩ :=
    refines.sharedRun tags sharedValues spined typed bound execution
      (reached.sub covers.count_le) fits argumentsRelated casted caller callerLocals callerTemps
      continuation temporary
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, step grown ready, related,
    typedResult⟩


/-- **A returning call of a spine closure claim gives a shared memory.** At every source run of
`body` as in `ModuleEntryClosureSpinesRefinesTo.sharedRun`, from every world and memory of a
`ClosureSharedReached` whose roots are the kept arguments followed by `rest`, when the source return
state holds the result and `rest` as a ready worklist whenever the call state held the kept
arguments and `rest` as one, and its counts grow by at most `extra`, the Clight call of `function`
runs back to the caller with a result related to the source result, in a world and memory of a
`ClosureSharedReached` whose roots are the result followed by `rest`, with `extra` more increments
(`ClosureSharedReached.returned`). The two source facts are premises: the claims do not give them.
For every program, function and body. -/
theorem ClosureSharedReached.exists_return {rest : List CertiLean.Runtime.Value} {extra : Nat}
    (refines : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory (keptArguments keep declaration.params.toList arguments ++ rest))
    (fits : 1 + increments + room < 2 ^ 31)
    (keeps : CertiLean.Runtime.ArgumentsReady
        (keptArguments keep declaration.params.toList arguments ++ rest) state closures →
      CertiLean.Runtime.ArgumentsReady (result :: rest) (Source.Model.leave state bodyState)
        closures)
    (bounded : HeapCountsAtMost (1 + increments) state →
      HeapCountsAtMost (1 + (increments + extra)) (Source.Model.leave state bodyState))
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      ClosureSharedReached projectionIds program code closures (increments + extra)
        finalAllocation (Source.Model.leave state bodyState) finalMemory (result :: rest) ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type :=
  refines.sharedReturn tags sharedValues spined typed bound execution reached
    (List.sublist_append_left _ _) fits (.returned reached keeps bounded) argumentsRelated casted
    caller callerLocals callerTemps continuation temporary

/-- **A returning call of a spine closure claim whose body runs keep counted frames gives a shared
memory.** Without closures in the release cascade, at every source run of `body` as in
`ModuleEntryClosureSpinesRefinesTo.sharedRun`, from every world and memory of a
`ClosureSharedReached` whose roots are all the arguments of the call followed by `rest`, when the
body runs of `declaration` on `body` keep their caller's counted frame from room for `headroom`
increments (`Runtime.RunCallsKeep`, which `RunCallTarget.bodyRuns_keeps` gives for every body with a
strict `LocalsRunReady`) and the counts of the return state meet the bound with `extra` more
increments, the Clight call of `function` runs back to the caller with a result related to the
source result, in a world and memory of a `ClosureSharedReached` whose roots are the result followed
by `rest`. The claim runs at the kept arguments (`ClosureSharedReached.sub`), and the source fact of
the return is the body run itself (`ClosureSharedReached.calledRun`), so only the count bound stays
a premise of the source side. For every program, function and body. -/
theorem ClosureSharedReached.exists_returnRun {rest : List CertiLean.Runtime.Value}
    {extra headroom finalHeadroom : Nat}
    (refines : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room false applyClosure)
    (calls : CertiLean.Runtime.RunCallsKeep
      (RunCallTarget.bodyRuns
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P) declaration
        body)
      declaration.name headroom finalHeadroom)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code false increments allocation state
      memory (arguments ++ rest))
    (fits : 1 + increments + room < 2 ^ 31) (room' : 1 + increments + headroom < 2 ^ 31)
    (bounded : HeapCountsAtMost (1 + increments) state →
      HeapCountsAtMost (1 + (increments + extra)) (Source.Model.leave state bodyState))
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      ClosureSharedReached projectionIds program code false (increments + extra)
        finalAllocation (Source.Model.leave state bodyState) finalMemory (result :: rest) ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type :=
  refines.sharedReturn tags sharedValues spined typed bound execution reached
    ((keptArguments_sublist keep _ _).trans (List.sublist_append_left _ _)) fits
    (reached.calledRun calls room' ⟨rfl, entryState, bodyState, bound, execution, rfl⟩ bounded)
    argumentsRelated casted caller callerLocals callerTemps continuation temporary

/-- **A returning call of a spine closure claim whose body runs keep worklists ready gives a shared
memory.** With closures in the release cascade, at every source run of `body` as in
`ModuleEntryClosureSpinesRefinesTo.sharedRun`, from every world and memory of a
`ClosureSharedReached` whose roots are all the arguments of the call followed by `rest`, when the
body runs of `declaration` on `body` keep worklists ready (`CallsKeepReady`) and the counts of the
return state meet the bound with `extra` more increments, the Clight call of `function` runs back
to the caller with a result related to the source result, in a world and memory of a
`ClosureSharedReached` with closures whose roots are the result followed by `rest`
(`ClosureSharedReached.calledReady` at the body run). For every program, function and body. -/
theorem ClosureSharedReached.exists_returnReady {rest : List CertiLean.Runtime.Value}
    {extra : Nat}
    (refines : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room true applyClosure)
    (calls : CallsKeepReady
      (RunCallTarget.bodyRuns
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P) declaration
        body))
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code true increments allocation state
      memory (arguments ++ rest))
    (fits : 1 + increments + room < 2 ^ 31)
    (bounded : HeapCountsAtMost (1 + increments) state →
      HeapCountsAtMost (1 + (increments + extra)) (Source.Model.leave state bodyState))
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      ClosureSharedReached projectionIds program code true (increments + extra)
        finalAllocation (Source.Model.leave state bodyState) finalMemory (result :: rest) ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type :=
  refines.sharedReturn tags sharedValues spined typed bound execution reached
    ((keptArguments_sublist keep _ _).trans (List.sublist_append_left _ _)) fits
    (reached.calledReady calls ⟨rfl, entryState, bodyState, bound, execution, rfl⟩ bounded)
    argumentsRelated casted caller callerLocals callerTemps continuation temporary

/-- **A returning call of a spine closure claim with budgeted closure applications gives a shared
memory.** As `ClosureSharedReached.exists_returnRun`, with its count bound premise derived: when
every closure application of `applyClosure` has a count budget (`applied`, which
`MatchedApplyClosure.heapBudget` gives for the matched applications of budgeted calls), the body
run has a budget `extra` (`HeapBudget.ofCall` in the closed source model,
`Primitives.Budgeted.closeCallsAt` of `Source.Model.prims_budgeted.withApplyClosure`), and the call
runs back to a shared memory with `extra` more increments whenever
`1 + (increments + extra) < 2 ^ 31` (`HeapBudget.bounded`). For every program, function, body and
closure application relation with budgets. -/
theorem ClosureSharedReached.exists_returnBudget {rest : List CertiLean.Runtime.Value}
    {headroom finalHeadroom : Nat}
    (refines : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room false applyClosure)
    (applied : ∀ {closure arguments state later result}, applyClosure closure arguments state later
      result → ∃ spent, HeapBudget spent state later)
    (calls : CertiLean.Runtime.RunCallsKeep
      (RunCallTarget.bodyRuns
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P) declaration
        body)
      declaration.name headroom finalHeadroom)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code false increments allocation state
      memory (arguments ++ rest))
    (fits : 1 + increments + room < 2 ^ 31) (room' : 1 + increments + headroom < 2 ^ 31)
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ extra, 1 + (increments + extra) < 2 ^ 31 →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        ClosureSharedReached projectionIds program code false (increments + extra)
          finalAllocation (Source.Model.leave state bodyState) finalMemory (result :: rest) ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type :=
  have ⟨extra, budget⟩ := HeapBudget.ofCall
    ((Source.Model.prims_budgeted.withApplyClosure applied).closeCallsAt globals P) bound execution
  ⟨extra, fun total => ClosureSharedReached.exists_returnRun refines calls tags sharedValues spined
    typed bound execution reached fits room' (budget.bounded total) argumentsRelated casted caller
    callerLocals callerTemps continuation temporary⟩

/-- **A call of a spine closure claim gives a shared memory.** At every source run of `body` as in
`ModuleEntryClosureSpinesRefinesTo.sharedRun`, from every world and memory of a
`ClosureSharedReached` whose roots are the kept arguments followed by `rest`, when the source call
releases the kept arguments and returns a tagged word (as every call of `ReleasingWordCalls` does),
the Clight call of `function` runs back to the caller with a result related to the word, in a
world and memory of a `ClosureSharedReached` whose roots are the word followed by `rest`
(`ClosureSharedReached.exists_return` with the release, as in `ClosureSharedReached.called`). For
every program, function and body. -/
theorem ClosureSharedReached.exists_call {rest : List CertiLean.Runtime.Value} {word : Nat}
    (refines : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (tags : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues :
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state)
    (spined : ParametersSpines spines state declaration.params.toList arguments)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState body (.returned result bodyState))
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory (keptArguments keep declaration.params.toList arguments ++ rest))
    (fits : 1 + increments + room < 2 ^ 31)
    (release : CertiLean.Runtime.SynchronousRelease
      (keptArguments keep declaration.params.toList arguments) state []
      (Source.Model.leave state bodyState))
    (returned : result = .tagged word)
    (argumentsRelated : allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      ClosureSharedReached projectionIds program code closures increments finalAllocation
        (Source.Model.leave state bodyState) finalMemory (.tagged word :: rest) ∧
      finalAllocation.ValueRelation (.tagged word) resultValue := by
  subst returned
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, reachedAfter, related, -⟩ :=
    reached.exists_return (extra := 0) refines tags sharedValues spined typed bound execution fits
      (fun argumentsReady =>
        (argumentsReady.release (release.append rest)).tagged (values := []) word)
      release.heapCountsAtMost argumentsRelated casted caller callerLocals callerTemps continuation
      temporary
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, reachedAfter, related⟩

/-- **The closure-owned claim is the spine claim at no spine**: the converse of
`ModuleEntryClosureSpinesRefinesTo.owned`, so `ModuleEntryClosureSpinesRefinesTo.sharedRun` applies
to every closure-owned claim. For every program, function and body. -/
theorem ModuleEntryClosureOwnedRefinesAt.toSpines
    (refines : ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure) :
    ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared [] room closures applyClosure :=
  fun _ _ _ _ _ ready fitsRoom tags sharedValues _ =>
    refines _ _ _ _ _ ready fitsRoom tags sharedValues

end Claims

/--
`ClosureSharedRun program runtime projectionIds code closures room function resultTyped arguments
kept state finalState result`: from every world and memory of a `ClosureSharedReached` with the
source state `state` and the roots `kept` whose increments leave room for `room` more
(`1 + increments + room < 2 ^ 31`), at argument values related to `arguments` and cast to the
parameter types, at every caller frame, the Clight call of `function` steps back to the caller with
a result related to `result` that meets `resultTyped`, in an extended world whose final memory meets
`ClosureCallerReady` at `finalState`.
-/
def ClosureSharedRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) (closures : Bool)
    (room : Nat) (function : Clight.Function) (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments kept : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (increments : Nat) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    ClosureSharedReached projectionIds program code closures increments allocation state memory
      kept →
    1 + increments + room < 2 ^ 31 →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∀ (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        ClosureCallerReady projectionIds code finalAllocation finalState finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧ resultTyped result

/--
`ModuleEntryClosureOwnedSharedRefines program runtime projectionIds globals P function declaration
body code keep tagged shared room closures applyClosure`: `ModuleEntryClosureOwnedReachedRefines`
(under `ArgumentsReady` on the kept arguments), and, at every source run of `body` that meets the
tag, sharing and typing premises on its arguments, the Clight call of `function` from every memory
of the shared closure class whose roots are the kept arguments and whose increments leave room for
`room` (`ClosureSharedRun`), with no further premise on the heap of the source state.
-/
def ModuleEntryClosureOwnedSharedRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure ∧
    ∀ arguments state entryState result bodyState,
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
      ClosureSharedRun program runtime projectionIds code closures room function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        (keptArguments keep declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result

/--
`ModuleEntryClosureSpinesSharedRefines program runtime projectionIds globals P function declaration
body code keep tagged shared spines room closures applyClosure`:
`ModuleEntryClosureSpinesReachedRefines` (under `ArgumentsReady` on the kept arguments), and, at
every source run of `body` that meets the tag, sharing, spine and typing premises on its arguments,
the Clight call of `function` from every memory of the shared closure class whose roots are the
kept arguments and whose increments leave room for `room` (`ClosureSharedRun`), with no further
premise on the heap of the source state.
-/
def ModuleEntryClosureSpinesSharedRefines (program : CheckedProgram)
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
    ∀ arguments state entryState result bodyState,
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
      ClosureSharedRun program runtime projectionIds code closures room function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        (keptArguments keep declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result

section SharedClaims

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The spine closure claim at shared memories.** Every spine closure claim at reached memories
gives the claim from every memory of the shared closure class whose roots are the kept arguments
and whose increments leave room for the claim's room, with no `ArgumentsReady` or `CountsFit`
premise there, by `ModuleEntryClosureSpinesRefinesTo.sharedRun`. For every program, function and
body. -/
theorem ModuleEntryClosureSpinesReachedRefines.sharedRefines
    (refines : ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure) :
    ModuleEntryClosureSpinesSharedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure :=
  ⟨refines, fun _ _ _ _ _ tags sharedValues spined typed bound execution _ _ _ _ reached fits
      argumentsRelated casted caller callerLocals callerTemps continuation temporary =>
    refines.1.2.sharedRun tags sharedValues spined typed bound execution reached fits
      argumentsRelated casted caller callerLocals callerTemps continuation temporary⟩

/-- **The closure-owned claim at shared memories.** Every closure-owned claim at reached memories
gives the claim from every memory of the shared closure class whose roots are the kept arguments
and whose increments leave room for the claim's room, with no `ArgumentsReady` or `CountsFit`
premise there, by `ModuleEntryClosureSpinesRefinesTo.sharedRun` of the spine claim at no spine
(`ModuleEntryClosureOwnedRefinesAt.toSpines`). For every program, function and body. -/
theorem ModuleEntryClosureOwnedReachedRefines.sharedRefines
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure) :
    ModuleEntryClosureOwnedSharedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure :=
  ⟨refines, fun _ _ _ _ _ tags sharedValues typed bound execution _ _ _ _ reached fits
      argumentsRelated casted caller callerLocals callerTemps continuation temporary =>
    refines.1.2.toSpines.sharedRun tags sharedValues (fun _ _ _ _ member => nomatch member) typed
      bound execution reached fits argumentsRelated casted caller callerLocals callerTemps
      continuation temporary⟩

end SharedClaims

/--
`ClosureSharedInitial projectionIds program code closures`: the initial memory of `program`
(`Global.initialMemory`) is a memory of the shared closure class with no roots and no increments,
at some world and source state. It does not say that the memory of a call made by a run from the
initial memory is in the class: a memory whose roots are kept arguments is in it only through the
steps of `ClosureSharedReached`.
-/
def ClosureSharedInitial (projectionIds : ProjectionHeaderClight.Identifiers)
    (program : CheckedProgram) (code : Name → Value) (closures : Bool) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ allocation state,
      ClosureSharedReached projectionIds program code closures 0 allocation state memory []

/-- **The initial memory is a shared memory.** A program with an initial world of no statics
(`GroundValueInitialWorld … [] [] []`, which every closing input has by
`Closing.Input.emptyInitialWorld`) has its initial memory in the shared closure class with no
roots (`ClosureSharedReached.roots` of `ClosureRootsReached.reached` of
`ClosureEntryReached.of_found`), for every projection identifiers and code map. For every
program. -/
theorem ClosureSharedInitial.of_found {program : CheckedProgram}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) (closures : Bool) :
    ClosureSharedInitial projectionIds program code closures := by
  obtain ⟨memory, initialized, allocation, state, reached⟩ :=
    ClosureEntryReached.of_found found code
  exact ⟨memory, initialized, allocation, state, .roots (.reached reached)⟩

/--
`ModuleEntryClosureOwnedSharedInitialRefines program runtime projectionIds globals P function
declaration body code keep tagged shared room closures applyClosure`:
`ModuleEntryClosureOwnedSharedRefines` (the run from every memory of the shared closure class
whose roots are the kept arguments) together with `ClosureSharedInitial` (the initial memory of
the program is in that class), so the class is the one built from the program's initial memory.
It is a claim at restricted reached memories: for a call at any other memory, `ArgumentsReady` of
the kept arguments stays the premise of its first part.
-/
def ModuleEntryClosureOwnedSharedInitialRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureOwnedSharedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure ∧
    ClosureSharedInitial projectionIds program code closures

/--
`ModuleEntryClosureSpinesSharedInitialRefines program runtime projectionIds globals P function
declaration body code keep tagged shared spines room closures applyClosure`:
`ModuleEntryClosureSpinesSharedRefines` (the run from every memory of the shared closure class
whose roots are the kept arguments) together with `ClosureSharedInitial` (the initial memory of
the program is in that class), so the class is the one built from the program's initial memory.
It is a claim at restricted reached memories: for a call at any other memory, `ArgumentsReady` of
the kept arguments stays the premise of its first part.
-/
def ModuleEntryClosureSpinesSharedInitialRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureSpinesSharedRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure ∧
    ClosureSharedInitial projectionIds program code closures

section SharedInitialClaims

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The spine closure claim from the initial memory.** Every spine closure claim at reached
memories of a program with an initial world of no statics gives the claim from every memory of
the shared closure class whose roots are the kept arguments, with the initial memory of the
program in that class: `ModuleEntryClosureSpinesReachedRefines.sharedRefines` and
`ClosureSharedInitial.of_found`. For every program, function and body. -/
theorem ModuleEntryClosureSpinesReachedRefines.sharedInitialRefines
    (refines : ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects) :
    ModuleEntryClosureSpinesSharedInitialRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure :=
  ⟨refines.sharedRefines, .of_found found projectionIds code closures⟩

/-- **The closure-owned claim from the initial memory.** Every closure-owned claim at reached
memories of a program with an initial world of no statics gives the claim from every memory of
the shared closure class whose roots are the kept arguments, with the initial memory of the
program in that class: `ModuleEntryClosureOwnedReachedRefines.sharedRefines` and
`ClosureSharedInitial.of_found`. For every program, function and body. -/
theorem ModuleEntryClosureOwnedReachedRefines.sharedInitialRefines
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects) :
    ModuleEntryClosureOwnedSharedInitialRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure :=
  ⟨refines.sharedRefines, .of_found found projectionIds code closures⟩

end SharedInitialClaims

end CertiLean.EndToEnd
