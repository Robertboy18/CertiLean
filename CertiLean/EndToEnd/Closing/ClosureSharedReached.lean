/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureRootsReached

/-!
# Closure calls at shared arguments built from the initial memory

`ClosureRootsReached` (`EndToEnd/Closing/ClosureRootsReached.lean`) holds the values that the
caller owns after emitted allocations from the initial memory, every object with the count 1.
A caller that passes a value while it keeps another name of it first increments it: the emitted
`lean_inc` (or `lean_inc_n`) of a value that its roots reach. This module adds these increments,
for every program:

* `ClosureSharedReached projectionIds program code closures increments allocation state memory
  roots`: the world, source state and memory of some roots (`roots`), followed by emitted
  increments of values that the roots reach, each paired with its count write (`share`), the roots
  holding a new name of the value for each increment, any part of the roots dropped (`sub`), and
  constructor objects and closures allocated after increments, from fields and fixed arguments
  that the roots hold (`construct`, `place`), non-final decrements of a root (`drop`), final
  decrements of a root with the `lean_del_core` cascade (`free`), and calls that release their
  arguments and return a scalar, to a memory with the caller conditions at `projectionIds`
  (`called`); `increments` is the total of the increments;
* `HeapCountsAtMost`, `SynchronousRelease.heapCountsAtMost`, `ClosureCallerReady.keepsDecrement`
  and `ClosureCallerReady.keepsRelease`: the count bound is kept by decrements, erasures and
  releases, and the caller conditions are premises kept by decrements and frees;
* `ClosureSharedReached.counts`: every object of the source heap is single-threaded with a count
  at most `1 + increments`, and lies below the frontier, while `1 + increments < 2 ^ 31`;
* `ClosureSharedReached.countsFit`: `CountsFit room` when `1 + increments + room < 2 ^ 31`;
* `ClosureSharedReached.ready`: the caller conditions of the closure claims (`ClosureCallerReady`:
  the state relation, the counts at headroom 0 and the closure heap relation) hold at
  `projectionIds`;
* `ClosureSharedReached.argumentsReady`: the roots are `ArgumentsReady` when
  `1 + increments < 2 ^ 31`;
* `ClosureSharedReached.exists_share`: the increment of a held object can be taken from every such
  memory; `ClosureSharedReached.exists_drop`: so can the non-final decrement of an object that the
  roots name twice; `ClosureSharedReached.exists_free`: so can the final decrement of a head root
  of count 1, at every source release of it, when the runtime header meets the premises of the
  cascade;
* `ClosureSharedReached.call`: every closure claim run (`ClightCallRunAt` at the invariant of the
  closure claims) under `ArgumentsReady` of its kept arguments and `CountsFit room` runs from every
  such memory whose roots are the kept arguments, when `1 + increments + room < 2 ^ 31`, with no
  further premise on the caller's memory or source state;
* `ModuleEntryClosureSpinesRefinesTo.sharedRun`: the spine closure claim, at every source run that
  meets its tag, sharing, spine and typing premises, runs from every such memory whose roots are the
  kept arguments; `ModuleEntryClosureOwnedRefinesAt.toSpines` gives it for the closure-owned claim
  (the spine claim at no spine);
* `ClosureSharedReached.exists_call`: such a run whose source call releases the kept arguments and
  returns a tagged word ends in such a memory again, the word in place of the kept arguments.
* `ClosureSharedRun`, `ModuleEntryClosureSpinesSharedRefines` and
  `ModuleEntryClosureOwnedSharedRefines`: the claims at reached memories together with the run
  from every such memory whose roots are the kept arguments, with no `ArgumentsReady` or
  `CountsFit` premise there; `ModuleEntryClosureSpinesReachedRefines.sharedRefines` and
  `ModuleEntryClosureOwnedReachedRefines.sharedRefines` give them from the claims at reached
  memories.

The bound `1 + increments + room < 2 ^ 31` is the limit of a 32-bit single-threaded count. Like
`ClosureRootsReached`, this is a restricted class of construction histories: the only calls of
other emitted code are those that release their arguments and return a scalar (`called`).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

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
that root (`free`); a call of other emitted code that releases its arguments in the source and
returns a tagged word, at a world that extends the old one and a memory with the caller conditions
at `projectionIds` (`ClosureCallerReady`, as `ModuleEntryClosureSpinesRefinesTo.sharedRun` gives
it), replaces the arguments with the word (`called`).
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
  | called {increments : Nat} {allocation later : BlockAllocation}
      {state returnState : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
      {arguments rest : List CertiLean.Runtime.Value} {word : Nat}
      (reached : ClosureSharedReached projectionIds program code closures increments allocation
        state memory (arguments ++ rest))
      (release : CertiLean.Runtime.SynchronousRelease arguments state [] returnState)
      (grown : allocation.Extends later)
      (ready : ClosureCallerReady projectionIds code later returnState laterMemory) :
      ClosureSharedReached projectionIds program code closures increments later returnState
        laterMemory (.tagged word :: rest)

/-- `HeapCountsAtMost bound state`: every object of the source heap of `state` is single-threaded
with a count at most `bound` and lies below the frontier. -/
def HeapCountsAtMost (bound : Nat) (state : CertiLean.Runtime.State) : Prop :=
  ∀ address object, state.heap address = some object →
    ∃ references, object.header.references = .singleThreaded references ∧
      references ≤ bound ∧ address < state.next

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

/-- **The counts of a shared state.** While `1 + increments < 2 ^ 31`, every object of the source
heap of a `ClosureSharedReached` state is single-threaded with a count at most `1 + increments`
and lies below the frontier: the roots' objects have the count 1
(`ClosureEntryReached.heap_singleThreaded_one`), an increment by `count` adds `count` to one
count below the 32-bit limit (`RefCount.increment_singleThreaded_of_lt`), and a constructor object
or closure has the count 1 at the old frontier, a non-final decrement lowers one count
(`HeapCountsAtMost.decrement`), and a free or the release of the arguments of a call keeps the
bound (`SynchronousRelease.heapCountsAtMost`). For every program and code map. -/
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
  | called _ release _ _ ih => exact release.heapCountsAtMost (ih fits)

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

/-- **Every shared memory meets the caller conditions.** Every world, source state and memory of a
`ClosureSharedReached` meet `ClosureCallerReady` at its projection identifiers: the roots by
`ClosureEntryReached.ready`, each increment with its count write by
`AllocationStateRelation.increment`, `CountsReady.increment_zero` and
`EmbeddedClosureHeapRelation.keepsIncrementZero`, each constructor object by
`ClosureCallerReady.construct`, each closure by `ClosureRuntimeLayer.closureInitialization_memory`
and `ClosureCallerReady.closureBlock`, each decrement with its count write by
`ClosureCallerReady.keepsDecrement`, each free by `ClosureCallerReady.keepsDecrement` and
`ClosureCallerReady.keepsRelease`, each call by its field. For every program and code map. -/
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
  | called _ _ _ ready => exact ready

/-- **Shared roots are ready arguments.** While `1 + increments < 2 ^ 31`, the roots of every
`ClosureSharedReached` meet `ArgumentsReady` at its source state: the roots by
`ClosureRootsReached.argumentsReady`, each increment by `ArgumentsReady.increment` (the counts
have room, `ClosureSharedReached.counts`), each drop by `ReleaseReady.sub`, each constructor object
by `ReleaseReady.allocateConstructor` and `State.FieldsBelowNext.allocateConstructor`, each
closure by `ReleaseReady.allocateClosure` and `State.FieldsBelowNext.allocate` (its fields or
fixed arguments are reached, so below the frontier), each decrement by `ArgumentsReady.release` (a
non-final release step), each free by `ArgumentsReady.release` of its release, each call by
`ArgumentsReady.release` of the release of its arguments and `ArgumentsReady.tagged`. For every
program and code map. -/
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
  | @called _ _ _ _ _ _ _ _ rest word _ release _ _ ih =>
      exact ((ih fits).release (release.append rest)).tagged (values := []) word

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
  obtain ⟨release, -⟩ := reached.argumentsReady fits
  obtain ⟨object, lookup, counted⟩ := release address (.root (List.mem_cons_self ..))
  obtain ⟨references, single, -⟩ := reached.counts fits address object lookup
  have twice : 2 ≤ (CertiLean.Runtime.Value.heap address :: rest).count (.heap address) := by
    rw [List.count_cons_self]
    exact Nat.succ_le_succ (List.count_pos_iff.mpr again)
  have above : 1 < references := by
    rcases counted with uncounted | ⟨counted, same, -, bound⟩
    · rw [single] at uncounted
      cases uncounted
    · rw [single] at same
      cases same
      omega
  obtain ⟨_, counts, _⟩ := reached.ready
  obtain ⟨laterMemory, effect⟩ := counts.exists_decrementMemory lookup single above
  obtain ⟨lower, rfl⟩ : ∃ lower, references = lower + 2 := ⟨references - 2, by omega⟩
  exact ⟨_, laterMemory, .drop reached
    (.heap (check := false) (knownObjects := none) lookup (by rw [single]; rfl)) effect⟩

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

/-- **A call of a spine closure claim gives a shared memory.** At every source run of `body` as in
`ModuleEntryClosureSpinesRefinesTo.sharedRun`, from every world and memory of a
`ClosureSharedReached` whose roots are the kept arguments followed by `rest`, when the source call
releases the kept arguments and returns a tagged word (as every call of `ReleasingWordCalls` does),
the Clight call of `function` runs back to the caller with a result related to the word, in a
world and memory of a `ClosureSharedReached` whose roots are the word followed by `rest`
(`ClosureSharedReached.called`). For every program, function and body. -/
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
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, grown, ready, related, -⟩ :=
    refines.sharedRun tags sharedValues spined typed bound execution
      (reached.sub fun value => by rw [List.count_append]; exact Nat.le_add_right _ _) fits
      argumentsRelated casted caller callerLocals callerTemps continuation temporary
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps,
    .called reached release grown ready, returned ▸ related⟩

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

end CertiLean.EndToEnd
