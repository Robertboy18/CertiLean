/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ReleasedTie
import CertiLean.Simulation.Concrete.Body.ScalarHeapPost
import CertiLean.Simulation.Concrete.Heap.CountedSet
import CertiLean.Simulation.Concrete.Heap.ScalarHeapKeeps

/-!
# The laws of a tie at every node of a counted body

A tie is a predicate of the world, the source state and the memory that the simulation of a counted
body carries from node to node. This file states the laws that a tie needs at every node.

* `KeepsAllocation fresh good`: `good` survives the allocation of an object of any kind, when
  `fresh` holds of the new object at its block. `KeepsJumpUp.keepsAllocation` proves it from the
  law of a jump and the insertion of the new object into the heap at one memory.
* `KeepsClosureAllocation code good`: the case of a partial application, whose new object is a
  closure with its block at the code map `code` (`FreshClosure`).
* `KeepsJumpUp.keepsPreserveTarget`, `.keepsFree`, `.keepsLetAssign`: the law of a jump gives those
  of target activity, of the free of a dead block and of a `let` run as a call.
* `RouteKeeps projectionIds code good`: the laws of the drops (`DropsKeeps`) with those of a
  closure, a jump and an erasure. `RouteKeeps.and`, `RouteKeeps.flagged`: they hold of two ties
  together and of a tie that is asked only when a flag is set.
* `KeepsRouteStep scalars projectionIds code good`: `good` survives every step that keeps each tie
  with `RouteKeeps` and, at `scalars = true`, the scalar areas of the heap (`ScalarHeapReady`).

`ScalarHeapReady` does not have the laws `RouteKeeps`: a constructor object is allocated with
undefined scalar bytes when its area is not the zeroed last word of its block, and
`KeepsReplaceStore` lets the new object hold any payload. `KeepsRouteStep` is the law that it does
have, and a tie with `RouteKeeps` has it too (`RouteKeeps.step`). Every law of a node follows from
it (`KeepsRouteStep.increment` and the other theorems of its namespace); only the constructor and
the stores into one ask, at `scalars = true`, that the step keeps the scalar areas.

All results hold for every program, world, memory and tie.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-! ## The laws that follow from the law of a jump -/

section Jump

variable {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- A premise that survives a jump survives target activity that preserves every existing block. -/
theorem KeepsJumpUp.keepsPreserveTarget (keeps : KeepsJumpUp premise) :
    KeepsPreserveTarget premise :=
  fun relation extension preserved holds =>
    keeps relation rfl extension preserved.frontierMonotone
      (fun _ _ found => preserved.agrees _ (relation.heapBlockValid found)) holds

/-- A premise that survives a jump survives the free of a range of a block that holds no object of
the heap. -/
theorem KeepsJumpUp.keepsFree (keeps : KeepsJumpUp premise) : KeepsFree premise :=
  fun relation avoids freed holds =>
    keeps relation rfl (BlockAllocation.Extends.refl _)
      (by rw [Memory.State.nextBlock_free freed]; exact Nat.le_refl _)
      (fun _ _ found => Memory.State.free_agreesAt_of_ne (avoids found) freed) holds

/-- A premise that survives a jump survives a `let` run as a call that preserves every existing
block, followed by the assignment of a local block: no heap object has its block there
(`AllocationStateRelation.heapBlock_not_reserved`). -/
theorem KeepsJumpUp.keepsLetAssign (keeps : KeepsJumpUp premise) : KeepsLetAssign premise := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ relation laterRelation heap_eq extension preserved
    lookup assignment holds
  refine keeps relation heap_eq extension ?_ (fun address object found => ?_) holds
  · rw [Memory.nextBlock_assignLocation assignment]
    exact preserved.frontierMonotone
  · refine (preserved.agrees _ (relation.heapBlockValid found)).trans
      (Memory.assignLocation_agreesAt_of_ne (fun equal => ?_) assignment)
    refine laterRelation.heapBlock_not_reserved (address := address) (heap_eq ▸ found) ?_
    rw [extension.toBlock_eq (relation.heapAddressBelow found), equal]
    exact ⟨_, _, lookup⟩

end Jump

/-! ## The allocation of an object -/

/-- `KeepsAllocation fresh good`: the tie `good` survives the allocation of an object, from a state
with the allocation state relation to every later world, every later state whose heap is the earlier
one with the new object at the source frontier, and every later memory whose frontier is at least
the earlier one and that agrees with the earlier one at the block of every older object, when
`fresh` holds of the new object at its block. -/
def KeepsAllocation
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄
    ⦃memory laterMemory : Memory.State⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
    AllocationStateRelation ids reserved allocation state memory →
    later.heap = state.heap.insert state.next object →
    allocation.Extends laterAllocation →
    memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat →
    (∀ address found, state.heap address = some found →
      memory.AgreesAt laterMemory (allocation.embedding address)) →
    fresh laterAllocation object laterMemory (laterAllocation.embedding state.next) →
    good allocation state memory → good laterAllocation later laterMemory

section Allocation

variable
  {fresh other : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- **The law of an allocation from the law of a jump.** A tie that survives a jump and the
insertion of a new object into the heap, at one world and one memory, survives the allocation. -/
theorem KeepsJumpUp.keepsAllocation (jump : KeepsJumpUp good)
    (insert :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        later.heap = state.heap.insert state.next object →
          fresh allocation object memory (allocation.embedding state.next) →
            good allocation state memory → good allocation later memory) :
    KeepsAllocation fresh good :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh holds =>
    insert heap_eq isFresh (jump relation rfl extension frontier agrees holds)

/-- The law of an allocation at a stronger condition on the new object. -/
theorem KeepsAllocation.mono (keeps : KeepsAllocation fresh good)
    (weaker : ∀ ⦃allocation object memory block⦄,
      other allocation object memory block → fresh allocation object memory block) :
    KeepsAllocation other good :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh =>
    keeps relation heap_eq extension frontier agrees (weaker isFresh)

/-- Two ties that survive an allocation survive it together, under both conditions. -/
theorem KeepsAllocation.and (keeps : KeepsAllocation fresh good)
    (keepsSecond : KeepsAllocation other second) :
    KeepsAllocation
      (fun allocation object memory block =>
        fresh allocation object memory block ∧ other allocation object memory block)
      fun allocation state memory =>
        good allocation state memory ∧ second allocation state memory :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh both =>
    ⟨keeps relation heap_eq extension frontier agrees isFresh.1 both.1,
      keepsSecond relation heap_eq extension frontier agrees isFresh.2 both.2⟩

end Allocation

/-- The new object is the closure that a partial application allocates, with fewer than `2 ^ 16`
fixed arguments, and its block is related to it at the code map `code` (`ClosureBlockRelation`). -/
def FreshClosure (code : Name → Value) (allocation : BlockAllocation)
    (object : CertiLean.Runtime.HeapObject) (memory : Memory.State) (block : Block) : Prop :=
  ∃ function arity fixedArgs,
    object = CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs ∧
      fixedArgs.length < 2 ^ 16 ∧
        ClosureBlockRelation allocation.embedding code object.header function arity fixedArgs memory
          block

/-- `KeepsClosureAllocation code good`: the tie `good` survives the allocation of a closure at the
code map `code`, the step of a partial application (`KeepsAllocation` at `FreshClosure code`). -/
def KeepsClosureAllocation (code : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  KeepsAllocation (FreshClosure code) good

/-! ## The laws of the route -/

/-- **The laws of a tie at every node of a counted body**: those of the drops (`DropsKeeps`), the
allocation of a closure at the code map `code`, a jump, and the erasure of an object before its
block is freed. The laws of a `let` run as a call and of the free of a dead block follow
(`RouteKeeps.letAssign`, `RouteKeeps.free`). -/
structure RouteKeeps (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop
    extends DropsKeeps projectionIds good where
  closure : KeepsClosureAllocation code good
  jump : KeepsJumpUp good
  erase : KeepsErase good

namespace RouteKeeps

variable {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
  {good second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- The tie survives a `let` run as a call (`KeepsJumpUp.keepsLetAssign`). -/
theorem letAssign (keeps : RouteKeeps projectionIds code good) : KeepsLetAssign good :=
  KeepsJumpUp.keepsLetAssign keeps.jump

/-- The tie survives the free of a dead block (`KeepsJumpUp.keepsFree`). -/
theorem free (keeps : RouteKeeps projectionIds code good) : KeepsFree good :=
  KeepsJumpUp.keepsFree keeps.jump

/-- Two ties with the laws of the route have them together. -/
theorem and (keeps : RouteKeeps projectionIds code good)
    (keepsSecond : RouteKeeps projectionIds code second) :
    RouteKeeps projectionIds code fun allocation state memory =>
      good allocation state memory ∧ second allocation state memory where
  toDropsKeeps := keeps.toDropsKeeps.and keepsSecond.toDropsKeeps
  closure := (KeepsAllocation.and keeps.closure keepsSecond.closure).mono
    fun _ _ _ _ isFresh => ⟨isFresh, isFresh⟩
  jump := KeepsJumpUp.and keeps.jump keepsSecond.jump
  erase := fun relation lookup both =>
    ⟨keeps.erase relation lookup both.1, keepsSecond.erase relation lookup both.2⟩

/-- The tie that always holds has the laws of the route. -/
theorem trivial : RouteKeeps projectionIds code fun _ _ _ => True where
  keeps := by constructor <;> intros <;> exact True.intro
  increment := fun _ _ _ _ _ => True.intro
  replaceStore := fun _ _ _ _ _ _ _ => True.intro
  decrement := fun _ _ _ _ => True.intro
  release := fun _ _ _ _ => True.intro
  preserveTarget := fun _ _ _ _ => True.intro
  closure := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro
  jump := fun _ _ _ _ _ _ => True.intro
  erase := fun _ _ _ => True.intro

end RouteKeeps

/-- A tie that is asked only when a flag is set is the tie at `true` and always holds at `false`. -/
theorem flagged_eq (flag : Bool)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    (fun allocation state memory => flag = true → good allocation state memory) =
      bif flag then good else fun _ _ _ => True := by
  cases flag <;> simp

/-- A tie that is asked only when a flag is set has the laws of the route when it has them at a set
flag. -/
theorem RouteKeeps.flagged {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {flag : Bool}
    (keeps : flag = true → RouteKeeps projectionIds code good) :
    RouteKeeps projectionIds code fun allocation state memory =>
      flag = true → good allocation state memory := by
  rw [flagged_eq]
  cases flag
  · exact RouteKeeps.trivial
  · exact keeps rfl

/-! ## The scalar areas -/

/-- **The step law of a tie that may read the scalar areas.** `good` survives every step, from a
world, a source state and a memory to later ones, that keeps each tie with the laws of the route
(`RouteKeeps`) and, at `scalars = true`, `ScalarHeapReady`. A tie with the laws of the route has it
(`RouteKeeps.step`), and so has `ScalarHeapReady` (`ScalarHeapReady.keepsRouteStep`), which does
not have those laws. -/
def KeepsRouteStep (scalars : Bool) (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄
    ⦃memory laterMemory : Memory.State⦄,
    (scalars = true → ScalarHeapReady allocation state memory →
      ScalarHeapReady laterAllocation later laterMemory) →
    (∀ other, RouteKeeps projectionIds code other → other allocation state memory →
      other laterAllocation later laterMemory) →
    good allocation state memory → good laterAllocation later laterMemory

section Steps

variable {scalars : Bool} {projectionIds : ProjectionHeaderClight.Identifiers}
  {code : Name → Value}
  {good second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- A tie with the laws of the route survives every step of the route, at both values of
`scalars`. -/
theorem RouteKeeps.step (keeps : RouteKeeps projectionIds code good) :
    KeepsRouteStep scalars projectionIds code good :=
  fun _ _ _ _ _ _ _ others holds => others good keeps holds

/-- The scalar areas survive every step of the route that keeps them. -/
theorem ScalarHeapReady.keepsRouteStep : KeepsRouteStep true projectionIds code ScalarHeapReady :=
  fun _ _ _ _ _ _ scalarHeap _ holds => scalarHeap rfl holds

/-- Two ties that survive every step of the route survive it together. -/
theorem KeepsRouteStep.and (keeps : KeepsRouteStep scalars projectionIds code good)
    (keepsSecond : KeepsRouteStep scalars projectionIds code second) :
    KeepsRouteStep scalars projectionIds code fun allocation state memory =>
      good allocation state memory ∧ second allocation state memory :=
  fun _ _ _ _ _ _ scalarHeap others both =>
    ⟨keeps scalarHeap others both.1, keepsSecond scalarHeap others both.2⟩

/-- A tie that is asked only when a flag is set survives every step of the route when it does at a
set flag. -/
theorem KeepsRouteStep.flagged {flag : Bool}
    (keeps : flag = true → KeepsRouteStep scalars projectionIds code good) :
    KeepsRouteStep scalars projectionIds code fun allocation state memory =>
      flag = true → good allocation state memory :=
  fun _ _ _ _ _ _ scalarHeap others holds on => keeps on scalarHeap others (holds on)

end Steps

/-- A lookup in a heap with a new object finds the new object at its address, or an older one. -/
theorem _root_.CertiLean.Runtime.Heap.insert_cases {heap : CertiLean.Runtime.Heap}
    {fresh address : CertiLean.Runtime.Address} {object found : CertiLean.Runtime.HeapObject}
    (lookup : heap.insert fresh object address = some found) :
    address = fresh ∧ found = object ∨ heap address = some found := by
  by_cases here : address = fresh
  · subst here
    rw [CertiLean.Runtime.Heap.insert_self] at lookup
    exact .inl ⟨rfl, (Option.some.inj lookup).symm⟩
  · exact .inr (by rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at lookup)

/-- The scalar areas survive the allocation of an object when the new object is no constructor or
its scalar area is related at its block. -/
theorem ScalarHeapReady.keepsAllocation :
    KeepsAllocation
      (fun _ object memory block => ∀ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes →
          ConstructorScalarRelation objectFields usizeFields scalarBytes memory block)
      ScalarHeapReady :=
  KeepsJumpUp.keepsAllocation (KeepsJump.up ScalarHeapReady.keepsJump)
    fun _ _ _ _ _ heap_eq isFresh ready _ _ _ _ _ lookup payload => by
      rw [heap_eq] at lookup
      rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
      · exact isFresh _ _ _ payload
      · exact ready _ _ _ _ _ old payload

/-- The scalar areas survive the allocation of a closure, which is no constructor. -/
theorem ScalarHeapReady.keepsClosureAllocation (code : Name → Value) :
    KeepsClosureAllocation code ScalarHeapReady :=
  ScalarHeapReady.keepsAllocation.mono fun _ _ _ _ isFresh _ _ _ payload => by
    obtain ⟨_, _, _, rfl, _⟩ := isFresh
    cases payload

namespace KeepsRouteStep

/-! ### The law of each node -/

variable {scalars : Bool} {projectionIds : ProjectionHeaderClight.Identifiers}
  {code : Name → Value} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  (keeps : KeepsRouteStep scalars projectionIds code good)

include keeps

/-- The tie survives an increment with its count write. -/
theorem increment : KeepsIncrementZero good :=
  fun relation small step effect =>
    keeps (fun _ => ScalarHeapReady.keepsIncrementZero relation small step effect)
      fun _ laws => laws.increment relation small step effect

/-- The tie survives a decrement that is not final, with its count write. -/
theorem decrement : KeepsDecrement good :=
  fun relation step effect =>
    keeps (fun _ => ScalarHeapReady.keepsDecrement relation step effect)
      fun _ laws => laws.decrement relation step effect

/-- The tie survives the erasure of an object with the free of its block. -/
theorem release : KeepsRelease good :=
  fun relation lookup freed =>
    keeps (fun _ => ScalarHeapReady.keepsRelease relation lookup freed)
      fun _ laws => laws.release relation lookup freed

/-- The tie survives the erasure of an object before its block is freed. -/
theorem erase : KeepsErase good :=
  fun relation lookup =>
    keeps (fun _ => ScalarHeapReady.keepsErase relation lookup)
      fun _ laws => laws.erase relation lookup

/-- The tie survives a jump. -/
theorem jump : KeepsJumpUp good :=
  fun relation heap_eq extension frontier agrees =>
    keeps (fun _ => ScalarHeapReady.keepsJump relation heap_eq extension agrees)
      fun _ laws => laws.jump relation heap_eq extension frontier agrees

/-- The tie survives target activity that preserves every existing block. -/
theorem preserveTarget : KeepsPreserveTarget good :=
  KeepsJumpUp.keepsPreserveTarget keeps.jump

/-- The tie survives a `let` run as a call and the assignment of its local. -/
theorem letAssign : KeepsLetAssign good :=
  KeepsJumpUp.keepsLetAssign keeps.jump

/-- The tie survives the free of a dead block. -/
theorem free : KeepsFree good :=
  KeepsJumpUp.keepsFree keeps.jump

/-- The tie survives the allocation of a closure at the code map `code`. -/
theorem closure : KeepsClosureAllocation code good :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh =>
    keeps
      (fun _ => ScalarHeapReady.keepsClosureAllocation code relation heap_eq extension frontier
        agrees isFresh)
      fun _ laws => laws.closure relation heap_eq extension frontier agrees isFresh

/-- The tie survives the setter of a scalar or `size_t` field, whose step keeps the scalar areas. -/
theorem scalarStore : KeepsScalarStoreExtend good :=
  fun scalarHeap others =>
    keeps (fun _ => scalarHeap)
      fun other laws => others other laws.replaceStore laws.preserveTarget

/-- The tie reads the source state only through its heap. -/
theorem heap {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (holds : good allocation state memory)
    (same : later.heap = state.heap) : good allocation later memory :=
  keeps (fun _ ready => by unfold ScalarHeapReady; rw [same]; exact ready)
    (fun _ laws held => laws.keeps.heap held same) holds

/-- The tie survives the write of a source local with the assignment of a local block. -/
theorem write {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value} {identifier : Clight.Ident} {block : Block}
    {localType assignedType : Clight.CType} {offset : Offset} {bitfield : Bitfield}
    {assigned : Value} (holds : good allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation
        (state.write fvarId value) laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    good allocation (state.write fvarId value) laterMemory :=
  keeps (fun _ ready => ready.write_of_assignLocation laterRelation lookup assignment)
    (fun _ laws held => laws.keeps.write held laterRelation lookup assignment) holds

/-- The tie survives the release of blocks that the world avoids. -/
theorem freeList {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory freed : Memory.State}
    {ranges : List (Block × Int × Int)} (holds : good allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) : good allocation state freed :=
  keeps (fun _ ready => ready.freeList relation freedReserved freedEquation)
    (fun _ laws held => laws.keeps.freeList held relation freedReserved freedEquation) holds

/-- The tie survives the allocation of a constructor object and the write of a source local, when at
`scalars = true` the step keeps the scalar areas (`scalarHeap`). -/
theorem allocateConstructor {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State} {info : CtorInfo}
    {fields : List CertiLean.Runtime.Value} {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : good allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (frames :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.PreservesReservedBlocks (· = allocation.embedding address) laterMemory)
    (scalarHeap :
      scalars = true → ScalarHeapReady allocation state memory →
        ScalarHeapReady laterAllocation
          ((state.allocateConstructor info fields).1.write fvarId value) laterMemory) :
    good laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
      laterMemory :=
  keeps scalarHeap
    (fun _ laws held => laws.keeps.allocateConstructor held relation extension frames) holds

/-- The tie survives the replacement of a heap object by a constructor object of the same count
with a store at byte 4 or above into its block, when at `scalars = true` the step keeps the scalar
areas (`scalarHeap`). -/
theorem replaceStore {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory stored : Memory.State} {address : SourceAddress}
    {object replacement : CertiLean.Runtime.HeapObject} {chunk : Clight.MemoryChunk} {offset : Int}
    {value : Value} (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (references : replacement.header.references = object.header.references)
    (constructor : ∃ objectFields usizeFields scalarBytes,
      replacement.payload = .constructor objectFields usizeFields scalarBytes)
    (above : 4 ≤ offset)
    (storedEquation : memory.store chunk (allocation.embedding address) offset value = some stored)
    (scalarHeap :
      scalars = true → ScalarHeapReady allocation source memory →
        ScalarHeapReady allocation (source.replaceObject address replacement) stored)
    (holds : good allocation source memory) :
    good allocation (source.replaceObject address replacement) stored :=
  keeps scalarHeap
    (fun _ laws => laws.replaceStore relation lookup references constructor above storedEquation)
    holds

end KeepsRouteStep

/-- **At `scalars = false` the step law is the laws of the route.** -/
theorem KeepsRouteStep.routeKeeps {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsRouteStep false projectionIds code good) :
    RouteKeeps projectionIds code good where
  keeps :=
    { preserve := fun _ _ _ _ _ _ holds relation extension preserved =>
        keeps.preserveTarget relation extension preserved holds
      write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ holds => keeps.write holds
      freeList := fun _ _ _ _ _ _ holds => keeps.freeList holds
      heap := fun _ _ _ _ holds => keeps.heap holds
      allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ holds relation extension frames =>
        keeps.allocateConstructor holds relation extension frames nofun }
  increment := keeps.increment
  replaceStore := fun relation lookup references constructor above stored =>
    keeps.replaceStore relation lookup references constructor above stored nofun
  decrement := keeps.decrement
  release := keeps.release
  preserveTarget := keeps.preserveTarget
  closure := keeps.closure
  jump := keeps.jump
  erase := keeps.erase

end CertiLean.CompCert.V318.Concrete.Runtime
