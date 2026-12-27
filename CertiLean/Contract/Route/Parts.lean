/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closure.Compare
public import CertiLean.Contract.Counted.Shaped
public import CertiLean.Contract.Route.Keeps
public import CertiLean.Simulation.Concrete.Heap.Header.Steps

/-!
# The parts of the tie of a counted body have the laws of the route

Each part survives a new object of any kind at an address of the heap when the object meets the
condition of the part at its block (`keepsInsert`). So it survives the allocation of such an object
(`keepsAllocation`), and of a closure (`keepsClosureAllocation`), and has all the laws of the route
(`RouteKeeps`):

| part | condition on a new object |
|---|---|
| `MpzTied ghost entry` | the ghost reads a big number at its block |
| `ReleasedObjects` | `HeapObject.Released`; a counted array, thunk or reference has its words |
| `AtBlocks held` | `held` at its block |
| `PayloadHeaders select counted` | the header of its kind, if `select` picks it |
| `EmbeddedClosureHeapRelation` at `code` | a closure is related to its block |
| `OtherHeaders` | a block of another kind than a constructor holds its tag |

A new closure has the count 1 and fewer than `2 ^ 16` fixed arguments (`FreshClosure`), which is
what `ReleasedObjects` asks of a closure that a release may free. `PayloadHeaders` has the laws at
every selection that picks neither a constructor nor a closure, `Payload.ScalarOf` (strings, scalar
arrays, files and locks) for one, and `AtBlocks held` at every fact of a block (`BlockFact`) that holds of the
constructors and the closures, `HeldContainer` for one.

All results hold for every program, world, memory, ghost with the frame law and code map.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-! ## The big numbers of the ghost -/

/-- The tie of a ghost survives a new object, when the ghost reads a new big number at its block. -/
theorem MpzTied.keepsInsert (ghost : MpzGhost) (entry : BlockAllocation) :
    KeepsInsert
      (fun _ object memory block => ∀ value, object.payload = .mpz value →
        ghost.mpzOf memory block = some value)
      (MpzTied ghost entry) :=
  fun _ _ _ _ _ _ heap_eq isFresh tied => ⟨tied.1, fun _ _ _ below lookup payload => by
    rw [heap_eq] at lookup
    rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
    · exact isFresh _ payload
    · exact tied.2 below old payload⟩

/-- The tie of a framed ghost survives the allocation of an object, when the ghost reads a new big
number at its block. -/
theorem MpzGhost.Framed.keepsAllocation {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) :
    KeepsAllocation
      (fun _ object memory block => ∀ value, object.payload = .mpz value →
        ghost.mpzOf memory block = some value)
      (MpzTied ghost entry) :=
  (MpzTied.keepsInsert ghost entry).keepsAllocation (KeepsJump.up (framed.keepsJump entry))

/-- The tie of a framed ghost has the laws of the route, at every code map. -/
theorem MpzGhost.Framed.routeKeeps {ghost : MpzGhost} (framed : ghost.Framed)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (entry : BlockAllocation) : RouteKeeps projectionIds code (MpzTied ghost entry) where
  toDropsKeeps := framed.dropsKeeps projectionIds entry
  closure := (framed.keepsAllocation entry).mono fun _ _ _ _ isFresh _ payload => by
    obtain ⟨_, _, _, rfl, _⟩ := isFresh
    cases payload
  jump := KeepsJump.up (framed.keepsJump entry)
  erase := ghost.keepsErase entry

/-! ## The facts of the heap objects at their blocks -/

section AtBlocks

variable {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- The facts of the heap objects at their blocks survive a new object that has the fact at its
block. -/
theorem AtBlocks.keepsInsert : KeepsInsert held (AtBlocks held) :=
  fun _ _ _ _ _ _ heap_eq isFresh holds _ _ found => by
    rw [heap_eq] at found
    rcases CertiLean.Runtime.Heap.insert_cases found with ⟨rfl, rfl⟩ | old
    · exact isFresh
    · exact holds _ _ old

/-- The facts of the heap objects at their blocks survive the allocation of an object that has the
fact at its block. -/
theorem AtBlocks.keepsAllocation (transport : BlockLocal held) :
    KeepsAllocation held (AtBlocks held) :=
  AtBlocks.keepsInsert.keepsAllocation (KeepsJump.up (AtBlocks.keepsJump transport))

/-- The facts of the heap objects at their blocks have the laws of the route, at every code map,
when they survive the count writes (`BlockFact`) and every constructor object and every closure has
the fact at every block. -/
theorem AtBlocks.routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) (fact : BlockFact held)
    (constructors : ∀ {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
      {memory : Memory.State} {block : Block} {objectFields : List SourceValue}
      {usizeFields : List UInt64} {scalarBytes : List UInt8},
        object.payload = .constructor objectFields usizeFields scalarBytes →
          held allocation object memory block)
    (closures : ∀ {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
      {memory : Memory.State} {block : Block} {function : Name} {arity : Nat}
      {fixedArgs : List SourceValue},
        object.payload = .closure function arity fixedArgs →
          held allocation object memory block) :
    RouteKeeps projectionIds code (AtBlocks held) where
  toDropsKeeps := AtBlocks.dropsKeeps projectionIds fact constructors
  closure := (AtBlocks.keepsAllocation fact.transport).mono fun _ _ _ _ isFresh => by
    obtain ⟨_, _, _, rfl, _⟩ := isFresh
    exact closures rfl
  jump := KeepsJump.up (AtBlocks.keepsJump fact.transport)
  erase := AtBlocks.keepsErase fact.transport

end AtBlocks

/-! ## The kinds that a release frees -/

/-- **What `ReleasedObjects` asks of a new object at its block**: the C loop frees the object if it
is counted and a release of the source model can free it (`HeapObject.Released`). At
`containers = false` the object is no array, thunk or reference that a release may free, and the
condition says nothing of the block. At `containers = true` it may be one, which has its header and
the words of its children at the block (`HeldContainer`). -/
def ReleasedObjects.Fresh (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject)
    (memory : Memory.State) (block : Block) (containers : Bool := false) : Prop :=
  match containers with
  | false => object.Released true true true
  | true => object.Released true true true true true ∧ HeldContainer allocation object memory block

/-- The condition at `containers = false` is the stronger one: an object that is no array, thunk or
reference that a release may free has nothing to hold at its block. -/
theorem ReleasedObjects.Fresh.withContainers {allocation : BlockAllocation}
    {object : CertiLean.Runtime.HeapObject} {memory : Memory.State} {block : Block}
    {containers : Bool} (fresh : ReleasedObjects.Fresh allocation object memory block containers) :
    ReleasedObjects.Fresh allocation object memory block true := by
  cases containers with
  | true => exact fresh
  | false => exact ⟨CertiLean.Runtime.HeapObject.Released.containers_true fresh,
      CertiLean.Runtime.HeapObject.Released.heldContainer fresh⟩

/-- `ReleasedObjects` survives a new object that a release never frees, or that the C loop frees and
that has at its block the words that the loop reads, at both values of the switch of
`ReleasedObjects.Fresh`. -/
theorem ReleasedObjects.keepsInsert (containers : Bool := false) :
    KeepsInsert
      (fun allocation object memory block =>
        ReleasedObjects.Fresh allocation object memory block containers) ReleasedObjects :=
  fun _ _ _ _ _ _ heap_eq isFresh held =>
    have ⟨released, words⟩ := isFresh.withContainers
    ⟨held.1.insert heap_eq released, AtBlocks.keepsInsert heap_eq words held.2⟩

/-- `ReleasedObjects` survives the allocation of such an object. -/
theorem ReleasedObjects.keepsAllocation (containers : Bool := false) :
    KeepsAllocation
      (fun allocation object memory block =>
        ReleasedObjects.Fresh allocation object memory block containers) ReleasedObjects :=
  (ReleasedObjects.keepsInsert containers).keepsAllocation (KeepsJump.up ReleasedObjects.keepsJump)

/-- **`ReleasedObjects` survives the allocation of a closure**: the new closure has the count 1 and
fewer than `2 ^ 16` fixed arguments. -/
theorem ReleasedObjects.keepsClosureAllocation (code : Name → Value) :
    KeepsClosureAllocation code ReleasedObjects :=
  (ReleasedObjects.keepsAllocation false).mono fun _ _ _ _ isFresh => by
    obtain ⟨_, _, _, rfl, fits, _⟩ := isFresh
    exact .of_cascades (.inr (.inl ⟨rfl, _, _, _, rfl, fits⟩))

/-- `ReleasedObjects` has the laws of the route, at every code map. -/
theorem ReleasedObjects.routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) : RouteKeeps projectionIds code ReleasedObjects where
  toDropsKeeps := ReleasedObjects.dropsKeeps projectionIds
  closure := ReleasedObjects.keepsClosureAllocation code
  jump := KeepsJump.up ReleasedObjects.keepsJump
  erase := fun relation lookup held => ⟨held.1.eraseObject _,
    AtBlocks.keepsErase HeldContainer.blockFact.transport relation lookup held.2⟩

/-! ## The headers of the strings, scalar arrays, files and locks -/

/-- A closure is no object of `Payload.ScalarOf`. -/
theorem _root_.CertiLean.Runtime.Payload.ScalarOf.not_closure {function : Name} {arity : Nat}
    {fixedArgs : List CertiLean.Runtime.Value} {kind : CertiLean.Runtime.SpecialTag} :
    ¬ (CertiLean.Runtime.Payload.closure function arity fixedArgs).ScalarOf kind := by
  rintro (⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, payload, _⟩) <;>
    cases payload

section PayloadHeaders

variable {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
  {counted : Bool}

/-- The headers of the objects that `select` picks survive a new object that, if picked, has the
header of its kind at its block. -/
theorem PayloadHeaders.keepsInsert :
    KeepsInsert
      (fun _ object memory block => ∀ kind, select object.payload kind →
        (counted = true → object.header.references ≠ .uncounted) → SpecialHeader kind memory block)
      (PayloadHeaders select counted) :=
  fun _ _ _ _ _ _ heap_eq isFresh headers _ _ kind lookup selected isCounted below => by
    rw [heap_eq] at lookup
    rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
    · exact isFresh kind selected isCounted
    · exact headers _ _ kind old selected isCounted below

/-- The headers of the objects that `select` picks survive the allocation of an object that, if
picked, has the header of its kind at its block. -/
theorem PayloadHeaders.keepsAllocation :
    KeepsAllocation
      (fun _ object memory block => ∀ kind, select object.payload kind →
        (counted = true → object.header.references ≠ .uncounted) → SpecialHeader kind memory block)
      (PayloadHeaders select counted) :=
  PayloadHeaders.keepsInsert.keepsAllocation (KeepsJump.up PayloadHeaders.keepsJump)

/-- **The headers of the objects that `select` picks survive the allocation of a closure**, when
`select` picks no closure. -/
theorem PayloadHeaders.keepsClosureAllocation (code : Name → Value)
    (closures : ∀ function arity fixedArgs kind,
      ¬ select (.closure function arity fixedArgs) kind) :
    KeepsClosureAllocation code (PayloadHeaders select counted) :=
  PayloadHeaders.keepsAllocation.mono fun _ _ _ _ isFresh _ selected => by
    obtain ⟨_, _, _, rfl, _⟩ := isFresh
    exact absurd selected (closures _ _ _ _)

/-- The headers of the objects that `select` picks have the laws of the route, at every code map,
when `select` picks no constructor and no closure. -/
theorem PayloadHeaders.routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value)
    (constructors : ∀ objectFields usizeFields scalarBytes kind,
      ¬ select (.constructor objectFields usizeFields scalarBytes) kind)
    (closures : ∀ function arity fixedArgs kind,
      ¬ select (.closure function arity fixedArgs) kind) :
    RouteKeeps projectionIds code (PayloadHeaders select counted) where
  toDropsKeeps := PayloadHeaders.dropsKeeps projectionIds constructors
  closure := PayloadHeaders.keepsClosureAllocation code closures
  jump := KeepsJump.up PayloadHeaders.keepsJump
  erase := PayloadHeaders.keepsErase

end PayloadHeaders

/-! ## The closures -/

namespace EmbeddedClosureHeapRelation

variable (code : Name → Value)

/-- The closures of the heap survive a new object that, if it is a closure, is related to its block
at the same code map. -/
theorem keepsInsert :
    KeepsInsert
      (fun allocation object memory block => ∀ function arity fixedArgs,
        object.payload = .closure function arity fixedArgs →
          ClosureBlockRelation allocation.embedding code object.header function arity fixedArgs
            memory block)
      fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory :=
  fun _ _ _ _ _ _ heap_eq isFresh closures _ _ _ _ _ lookup payload => by
    rw [heap_eq] at lookup
    rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
    · exact isFresh _ _ _ payload
    · exact closures _ _ _ _ _ old payload

/-- The closures of the heap survive the allocation of an object that, if it is a closure, is
related to its block at the same code map. -/
theorem keepsAllocation :
    KeepsAllocation
      (fun allocation object memory block => ∀ function arity fixedArgs,
        object.payload = .closure function arity fixedArgs →
          ClosureBlockRelation allocation.embedding code object.header function arity fixedArgs
            memory block)
      fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory :=
  (keepsInsert code).keepsAllocation (keepsJumpUp code)

/-- The closures of the heap have the laws of the route at their own code map. -/
theorem routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    RouteKeeps projectionIds code fun allocation state memory =>
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory where
  keeps := tieKeeps projectionIds code
  increment := keepsIncrementZero code
  replaceStore := keepsReplaceStore code
  decrement := keepsDecrement code
  release := keepsRelease code
  preserveTarget := keepsPreserveTarget code
  closure := (keepsAllocation code).mono fun _ _ _ _ isFresh _ _ _ payload => by
    obtain ⟨_, _, _, rfl, _, related⟩ := isFresh
    cases payload
    exact related
  jump := keepsJumpUp code
  erase := keepsErase code

end EmbeddedClosureHeapRelation

/-! ## The header tags -/

/-- The block of a closure whose tag is below 256 holds its tag. -/
theorem ClosureBlockRelation.headerTag {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}
    (related : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (small : header.tag < 256) : HeaderTagRelation memory block header.tag where
  validBlock := related.validBlock
  tagFits := Nat.lt_of_lt_of_le small (by decide)
  tagRead := related.tagLoad small

namespace OtherHeaders

/-- The header tags of the objects other than constructors survive a new object whose block, if it
is no constructor, holds its tag. -/
theorem keepsInsert :
    KeepsInsert
      (fun _ object memory block =>
        (¬ ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) →
          memory.validBlock block → HeaderTagRelation memory block object.header.tag)
      fun allocation state memory => OtherHeaders allocation.embedding state.heap memory :=
  fun _ _ _ _ _ _ heap_eq isFresh others _ _ lookup kind valid => by
    rw [heap_eq] at lookup
    rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
    · exact isFresh kind valid
    · exact others _ _ old kind valid

/-- The header tags of the objects other than constructors survive the allocation of an object
whose block, if it is no constructor, holds its tag. -/
theorem keepsAllocation :
    KeepsAllocation
      (fun _ object memory block =>
        (¬ ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) →
          memory.validBlock block → HeaderTagRelation memory block object.header.tag)
      fun allocation state memory => OtherHeaders allocation.embedding state.heap memory :=
  keepsInsert.keepsAllocation (KeepsJump.up keepsJump)

/-- The header tags of the objects other than constructors have the laws of the route, at every code
map: the block of a new closure holds the tag of a closure. -/
theorem routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) :
    RouteKeeps projectionIds code fun allocation state memory =>
      OtherHeaders allocation.embedding state.heap memory where
  keeps := tieKeeps projectionIds
  increment := keepsIncrementZero
  replaceStore := keepsReplaceStore
  decrement := keepsDecrement
  release := keepsRelease
  preserveTarget := keepsPreserveTarget
  closure := keepsAllocation.mono fun _ _ _ _ isFresh _ _ => by
    obtain ⟨_, _, _, rfl, _, related⟩ := isFresh
    exact related.headerTag (show CertiLean.Runtime.SpecialTag.closure.encode < 256 by decide)
  jump := KeepsJump.up keepsJump
  erase := keepsErase

end OtherHeaders

end CertiLean.CompCert.V318.Concrete.Runtime
