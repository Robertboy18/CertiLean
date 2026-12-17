/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureReachedScalars
import CertiLean.EndToEnd.Closing.ClosureReachedSteps

/-!
# Closure claims at owned arguments built from the initial memory

The closure-owned and spine claims at reached memories (`ModuleEntryClosureOwnedReachedRefines`,
`ModuleEntryClosureSpinesReachedRefines`) take `ArgumentsReady` on their kept arguments: the
caller owns them, with counts that cover every name of them in the arguments and in the heap.
This module proves that premise for every list of values built from the initial memory by
emitted allocations that consume the references they store:

* `ClosureRootsReached program code closures allocation state memory roots`: the world, source
  state and memory are reached from the initial memory by emitted closure placements and
  constructor objects (`ClosureRootsReached.entry` gives `ClosureEntryReached`), and `roots` are
  values held by the caller: scalars, and each allocated object, whose object fields or fixed
  arguments are taken from the roots of the step before; any part of the roots may be dropped;
* `ReleaseReady.allocateClosure`: `ReleaseReady` after the allocation of a closure whose fixed
  arguments leave the worklist (with `closures`), as `ReleaseReady.allocateConstructor` for a
  constructor;
* `ClosureRootsReached.argumentsReady`: the roots are `ArgumentsReady`, for every program and
  code map;
* `ClosureRootsReached.exists_construct`, `ClosureRootsReached.exists_place`: each step can be
  taken from every such memory;
* `ModuleEntryClosureOwnedRootsRefines`, `ModuleEntryClosureSpinesRootsRefines`: the claims at
  reached memories and, at every source run that meets the tag, sharing (and spine) and typing
  premises, the call from every reached memory when the kept arguments are roots
  (`ClosureRootsRun`), with no premise `ArgumentsReady` there; `….rootsRefines` derive them from
  the claims at reached memories, for every program, function and body.

Increments are not steps: an argument that the caller passes while it still holds another name of
it is outside these roots. Like `ClosureEntryReached`, `ClosureRootsReached` is a restricted class
of construction histories (no increment, no call of other emitted code, every object with the
count 1), not every memory an execution reaches, so a claim that takes `ClosureRootsRun` states its
run under that restriction on the caller's memory and kept arguments.
-/

namespace CertiLean.Runtime

/-- `ReleaseReady` after the allocation of a closure whose fixed arguments leave the worklist: the
fresh closure, of count 1, joins the worklist in their place, on a heap below its frontier whose
fields name only addresses below it, with fewer than `2 ^ 16` fixed arguments and closures in the
release cascade. -/
theorem ReleaseReady.allocateClosure {state : State} {worklist fixedArgs : List Value}
    {function : Lean.Name} {arity : Nat}
    (ready : ReleaseReady state (fixedArgs ++ worklist) true) (bounded : state.HeapBelowNext)
    (fields : state.FieldsBelowNext) (fit : fixedArgs.length < 2 ^ 16) :
    ReleaseReady (state.allocateClosure function arity fixedArgs).1
      (.heap state.next :: worklist) true := by
  have notNamed : ∀ {values : List Value},
      (∀ address, Value.heap address ∈ values → Value.heap address ∈ fixedArgs ++ worklist) →
        Value.heap state.next ∉ values := by
    intro values names named
    obtain ⟨object, lookup, _⟩ := ready state.next (.root (names _ named))
    exact Nat.lt_irrefl _ (bounded _ object lookup)
  have reachesOf :
      ∀ {target : Address},
        Reaches (state.allocateClosure function arity fixedArgs).1 (.heap state.next :: worklist)
            target →
          target = state.next ∨ Reaches state (fixedArgs ++ worklist) target := by
    intro target reaches
    induction reaches with
    | root member =>
      rcases List.mem_cons.mp member with same | inWorklist
      · exact .inl (Value.heap.inj same)
      · exact .inr (.root (List.mem_append_right _ inWorklist))
    | @field holder target holderObject _ _ _ _ _ holderLookup holderSingle holderPayload member
        reaches =>
      by_cases same : holder = state.next
      · subst same
        simp only [State.allocateClosure_lookup, Option.some.injEq] at holderLookup
        subst holderLookup
        simp [HeapObject.initialClosure] at holderPayload
      · have lookup : state.heap holder = some holderObject := by
          simpa [State.allocateClosure, State.allocate, Heap.insert, same] using holderLookup
        rcases reaches with equal | reached
        · exact absurd equal same
        · exact .inr (.field reached lookup holderSingle holderPayload member)
    | @closureField holder target holderObject _ _ _ _ _ holderLookup holderSingle holderPayload
        member reaches =>
      by_cases same : holder = state.next
      · subst same
        simp only [State.allocateClosure_lookup, Option.some.injEq] at holderLookup
        subst holderLookup
        simp only [HeapObject.initialClosure, Payload.closure.injEq] at holderPayload
        obtain ⟨-, -, same⟩ := holderPayload
        subst same
        exact .inr (.root (List.mem_append_left _ member))
      · have lookup : state.heap holder = some holderObject := by
          simpa [State.allocateClosure, State.allocate, Heap.insert, same] using holderLookup
        rcases reaches with equal | reached
        · exact absurd equal same
        · exact .inr (.closureField reached lookup holderSingle holderPayload member)
  have refs : ∀ target,
      (state.allocateClosure function arity fixedArgs).1.heapRefs target =
        state.heapRefs target + fixedArgs.count (.heap target) :=
    fun target => State.heapRefs_allocate target
  intro target reaches
  rcases reachesOf reaches with rfl | reached
  · refine ⟨HeapObject.initialClosure function arity fixedArgs,
      State.allocateClosure_lookup .., .inr ⟨1, rfl, .inr (.inl ⟨rfl, _, _, _, rfl, fit⟩), ?_⟩⟩
    have inWorklist := List.count_eq_zero.mpr
      (notNamed (values := worklist) fun _ member => List.mem_append_right _ member)
    have inFields := List.count_eq_zero.mpr
      (notNamed (values := fixedArgs) fun _ member => List.mem_append_left _ member)
    have nothing := State.heapRefs_next fields
    rw [refs, List.count_cons_self]
    omega
  · obtain ⟨object, lookup, counted⟩ := ready target reached
    have different : target ≠ state.next := Nat.ne_of_lt (bounded _ _ lookup)
    refine ⟨object, by simp [State.allocateClosure, State.allocate, Heap.insert, different,
      lookup], counted.imp id fun ⟨references, single, cascades, bound⟩ =>
        ⟨references, single, cascades, ?_⟩⟩
    have once : (Value.heap state.next :: worklist).count (.heap target) =
        worklist.count (.heap target) := by
      simp [Ne.symm different]
    rw [List.count_append] at bound
    rw [refs, once]
    omega

end CertiLean.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`ClosureRootsReached program code closures allocation state memory roots`: the world, the source
state and the memory are reached from the initial memory of `program` by emitted closure
placements and constructor objects, and the caller holds the values `roots`. A reached world,
state and memory (`ClosureEntryReached`) hold no roots (`reached`); a scalar can be held at any
point (`scalar`); any part of the roots can be dropped (`sub`, counted with multiplicity); the
emitted `lean_alloc_ctor` and the stores of its object fields (as in
`ClosureEntryReached.construct`) take the fields from the roots and hold the fresh object in their
place (`construct`); the emitted `lean_alloc_closure` and the stores of its fixed arguments (as in
`ClosureEntryReached.place`) do the same for a closure, when closures are in the release cascade
(`closures = true`, `place`).
-/
inductive ClosureRootsReached (program : CheckedProgram) (code : Name → Value) (closures : Bool) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → List CertiLean.Runtime.Value →
      Prop
  | reached {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}
      (reached : ClosureEntryReached program code allocation state memory) :
      ClosureRootsReached program code closures allocation state memory []
  | scalar {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State} {roots : List CertiLean.Runtime.Value}
      {value : CertiLean.Runtime.Value}
      (reached : ClosureRootsReached program code closures allocation state memory roots)
      (scalar : ∀ address, value ≠ .heap address) :
      ClosureRootsReached program code closures allocation state memory (value :: roots)
  | sub {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State} {roots fewerRoots : List CertiLean.Runtime.Value}
      (reached : ClosureRootsReached program code closures allocation state memory roots)
      (fewer : ∀ value, fewerRoots.count value ≤ roots.count value) :
      ClosureRootsReached program code closures allocation state memory fewerRoots
  | construct {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory : Memory.State} {info : Lean.Compiler.LCNF.CtorInfo}
      {fields rest : List SourceValue} {targets : List Value}
      (reached : ClosureRootsReached program code closures allocation state memory (fields ++ rest))
      (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
      (lengths : targets.length = fields.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fields)
      (allocated :
        ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize
          info.ssize) :
      ClosureRootsReached program code closures allocation.extend
        (state.allocateConstructor info fields).1
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory) (.heap state.next :: rest)
  | place {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory finalMemory : Memory.State} {function : Name} {arity : Nat}
      {fixedArgs rest : List SourceValue} {targets : List Value} {functionBlock : Block}
      {functionOffset : Offset}
      (reached :
        ClosureRootsReached program code closures allocation state memory (fixedArgs ++ rest))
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
      ClosureRootsReached program code closures allocation.extend
        (state.allocateClosure function arity fixedArgs).1 finalMemory (.heap state.next :: rest)

section Roots

variable {program : CheckedProgram} {code : Name → Value} {closures : Bool}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
  {roots : List CertiLean.Runtime.Value}

/-- **Roots are reached.** The world, source state and memory of every `ClosureRootsReached` are
reached by emitted closure placements and constructor objects (`ClosureEntryReached`), by the
same steps. For every program and code map. -/
theorem ClosureRootsReached.entry
    (reached : ClosureRootsReached program code closures allocation state memory roots) :
    ClosureEntryReached program code allocation state memory := by
  induction reached with
  | reached reached => exact reached
  | scalar _ _ entry => exact entry
  | sub _ _ entry => exact entry
  | construct _ readiness arity lengths related objects allocated entry =>
      exact .construct entry readiness arity lengths related objects allocated
  | place _ _ arityFit numFixedFit codePointer lengths related objects allocated set entry =>
      exact .place entry arityFit numFixedFit codePointer lengths related objects allocated set

/-- **Roots are ready to release.** The roots of every `ClosureRootsReached` form a
`ReleaseReady` worklist of its source state: the counts of the objects they reach cover every name
of them in the roots and in the heap. By induction, with `ReleaseReady.allocateConstructor` and
`ReleaseReady.allocateClosure` at the allocations. For every program and code map. -/
theorem ClosureRootsReached.releaseReady
    (reached : ClosureRootsReached program code closures allocation state memory roots) :
    CertiLean.Runtime.ReleaseReady state roots closures := by
  induction reached with
  | reached reached =>
      exact (reached.argumentsReady_of_scalars (arguments := []) fun _ member => nomatch member).1
  | scalar _ scalar ready =>
      exact ready.append_unnamed (extra := [_])
        fun address member => scalar address (List.mem_singleton.mp member).symm
  | sub _ fewer ready => exact ready.sub fewer
  | construct prior _ _ _ _ _ _ ready =>
      have entry := prior.entry
      exact ready.allocateConstructor entry.singleThreaded_below.2 entry.fieldsBelowNext
  | place prior withClosures arityFit numFixedFit _ _ _ _ _ _ ready =>
      subst withClosures
      have entry := prior.entry
      exact ready.allocateClosure entry.singleThreaded_below.2 entry.fieldsBelowNext
        (Nat.lt_trans numFixedFit arityFit)

/-- **Roots are ready arguments.** The roots of every `ClosureRootsReached` meet `ArgumentsReady`
at its source state: `ClosureRootsReached.releaseReady`, and the heap of a reached state is
single-threaded, below its frontier, with fields below it
(`ClosureEntryReached.singleThreaded_below`, `ClosureEntryReached.fieldsBelowNext`). For every
program and code map. -/
theorem ClosureRootsReached.argumentsReady
    (reached : ClosureRootsReached program code closures allocation state memory roots) :
    CertiLean.Runtime.ArgumentsReady roots state closures :=
  ⟨reached.releaseReady, reached.entry.singleThreaded_below.2,
    reached.entry.singleThreaded_below.1, reached.entry.fieldsBelowNext⟩

/-- **A constructor object can be allocated from every roots.** From every `ClosureRootsReached`
with the object fields at the front of the roots, the memory of the emitted `lean_alloc_ctor` and
of the stores of its fields is reached with the fresh object in their place
(`ClosureRootsReached.construct`), since `lean_alloc_ctor` succeeds from every memory. For every
program and code map. -/
theorem ClosureRootsReached.exists_construct {info : Lean.Compiler.LCNF.CtorInfo}
    {fields rest : List SourceValue} {targets : List Value}
    (reached : ClosureRootsReached program code closures allocation state memory (fields ++ rest))
    (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
    (lengths : targets.length = fields.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fields) :
    ∃ finalMemory, ClosureRootsReached program code closures allocation.extend
      (state.allocateConstructor info fields).1 finalMemory (.heap state.next :: rest) := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    ConstructorAllocationMemory.exists_transition memory info.cidx info.size info.usize info.ssize
  exact ⟨_, .construct reached readiness arity lengths related objects allocated⟩

/-- **A closure can be placed from every roots.** From every `ClosureRootsReached` with closures
in the release cascade and the fixed arguments at the front of the roots, the memory of the
emitted `lean_alloc_closure(code function, arity, n)` and of the stores of the fixed arguments is
reached with the fresh closure in their place (`ClosureRootsReached.place`), for a function that
`code` points to and an arity below `2 ^ 16` above `n`. For every program and code map. -/
theorem ClosureRootsReached.exists_place {function : Name} {arity : Nat}
    {fixedArgs rest : List SourceValue} {targets : List Value} {functionBlock : Block}
    {functionOffset : Offset}
    (reached :
      ClosureRootsReached program code closures allocation state memory (fixedArgs ++ rest))
    (withClosures : closures = true) (arityFit : arity < 2 ^ 16)
    (numFixedFit : fixedArgs.length < arity)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ∃ finalMemory, ClosureRootsReached program code closures allocation.extend
      (state.allocateClosure function arity fixedArgs).1 finalMemory
        (.heap state.next :: rest) := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    exists_closureAllocationMemory memory (code function) arity fixedArgs.length
  obtain ⟨finalMemory, set⟩ := exists_closureSetMemory memory.nextBlock 0 targets allocatedMemory
    fun position inside => by
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (by omega)
  exact ⟨finalMemory, .place reached withClosures arityFit numFixedFit codePointer lengths related
    objects allocated set⟩

end Roots

/--
`ClosureRootsRun program runtime projectionIds code closures function resultTyped arguments kept
state finalState result`: when some world and memory are reached with the source state `state`
and the values `kept` as roots (`ClosureRootsReached`), the Clight call of `function` runs from
every reached memory (`ClosureReachedRun`).
-/
def ClosureRootsRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) (closures : Bool)
    (function : Clight.Function) (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments kept : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (allocation : BlockAllocation) (memory : Memory.State),
    ClosureRootsReached program code closures allocation state memory kept →
    ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
      finalState result

/-- **Runs at reached memories from roots.** A run from every reached memory under
`ArgumentsReady kept state closures` is a `ClosureRootsRun` at `kept`, by
`ClosureRootsReached.argumentsReady`. For every program, function and body. -/
theorem ClosureRootsRun.of_ready {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {closures : Bool} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments kept : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run : CertiLean.Runtime.ArgumentsReady kept state closures →
      ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
        finalState result) :
    ClosureRootsRun program runtime projectionIds code closures function resultTyped arguments kept
      state finalState result :=
  fun _ _ reached => run reached.argumentsReady

/--
`ModuleEntryClosureOwnedRootsRefines program runtime projectionIds globals P function declaration
body code keep tagged shared room closures applyClosure`: `ModuleEntryClosureOwnedReachedRefines`
(under `ArgumentsReady` on the kept arguments), and, at every source run of `body` that meets the
tag, sharing and typing premises on its arguments, the Clight call of `function` from every memory
reached from the initial memory by emitted closure placements and constructor objects whenever the
source state and the kept arguments are reached as roots by emitted allocations (`ClosureRootsRun`),
with no further premise on the heap of the source state.
-/
def ModuleEntryClosureOwnedRootsRefines (program : CheckedProgram)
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
      ClosureRootsRun program runtime projectionIds code closures function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        (keptArguments keep declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result

/--
`ModuleEntryClosureSpinesRootsRefines program runtime projectionIds globals P function declaration
body code keep tagged shared spines room closures applyClosure`:
`ModuleEntryClosureSpinesReachedRefines` (under `ArgumentsReady` on the kept arguments), and, at
every source run of `body` that meets the tag, sharing, spine and typing premises on its arguments,
the Clight call of `function` from every memory reached from the initial memory by emitted closure
placements and constructor objects whenever the source state and the kept arguments are reached as
roots by emitted allocations (`ClosureRootsRun`), with no further premise on the heap of the source
state.
-/
def ModuleEntryClosureSpinesRootsRefines (program : CheckedProgram)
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
      ClosureRootsRun program runtime projectionIds code closures function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        (keptArguments keep declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result

section Claims

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The closure-owned claim at roots.** Every closure-owned claim at reached memories gives the
claim at kept arguments held as roots, with no `ArgumentsReady` premise there, by
`ClosureRootsRun.of_ready`. For every program, function and body. -/
theorem ModuleEntryClosureOwnedReachedRefines.rootsRefines
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure) :
    ModuleEntryClosureOwnedRootsRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure :=
  ⟨refines, fun _ _ _ _ _ tags sharedValues typed bound execution =>
    .of_ready fun ready => refines.2 _ _ _ _ _ ready tags sharedValues typed bound execution⟩

/-- **The spine closure claim at roots.** Every spine closure claim at reached memories gives the
claim at kept arguments held as roots, with no `ArgumentsReady` premise there, by
`ClosureRootsRun.of_ready`. For every program, function and body. -/
theorem ModuleEntryClosureSpinesReachedRefines.rootsRefines
    (refines : ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure) :
    ModuleEntryClosureSpinesRootsRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure :=
  ⟨refines, fun _ _ _ _ _ tags sharedValues spined typed bound execution =>
    .of_ready fun ready =>
      refines.2 _ _ _ _ _ ready tags sharedValues spined typed bound execution⟩

end Claims

end CertiLean.EndToEnd
