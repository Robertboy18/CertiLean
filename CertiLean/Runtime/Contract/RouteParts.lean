/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.RouteKeeps
import CertiLean.Runtime.Contract.ClosureCompare
import CertiLean.Runtime.Contract.CountedShaped
import CertiLean.Simulation.Concrete.Heap.HeaderSteps

/-!
# The parts of the tie of a counted body have the laws of the route

Each part survives the allocation of an object of any kind when the new object meets the condition
of the part at its block (`keepsAllocation`), and so the allocation of a closure
(`keepsClosureAllocation`), and has all the laws of the route (`RouteKeeps`):

| part | condition on a new object |
|---|---|
| `MpzTied ghost entry` | the ghost reads a big number at its block |
| `ReleasedObjects` | `HeapObject.Released` |
| `PayloadHeaders select counted` | the header of its kind, if `select` picks it |
| `EmbeddedClosureHeapRelation` at `code` | a closure is related to its block |
| `OtherHeaders` | a block of another kind than a constructor holds its tag |

A new closure has the count 1 and fewer than `2 ^ 16` fixed arguments (`FreshClosure`), which is
what `ReleasedObjects` asks of a closure that a release may free. `PayloadHeaders` has the laws at
every selection that picks neither a constructor nor a closure, `Payload.ScalarOf` (strings and
scalar arrays) for one.

All results hold for every program, world, memory, ghost with the frame law and code map.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-! ## The big numbers of the ghost -/

/-- The tie of a framed ghost survives the allocation of an object, when the ghost reads a new big
number at its block. -/
theorem MpzGhost.Framed.keepsAllocation {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) :
    KeepsAllocation
      (fun _ object memory block => ∀ value, object.payload = .mpz value →
        ghost.mpzOf memory block = some value)
      (MpzTied ghost entry) :=
  KeepsJumpUp.keepsAllocation (KeepsJump.up (framed.keepsJump entry))
    fun _ _ _ _ _ heap_eq isFresh tied => ⟨tied.1, fun _ _ _ below lookup payload => by
      rw [heap_eq] at lookup
      rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
      · exact isFresh _ payload
      · exact tied.2 below old payload⟩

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

/-! ## The kinds that a release frees -/

/-- The kinds of the heap survive a jump, which keeps the source heap. -/
theorem ReleasedObjects.keepsJump : KeepsJump ReleasedObjects :=
  fun _ same _ _ held address object lookup => held address object (same ▸ lookup)

/-- The kinds of the heap survive the allocation of an object that a release never frees or that
the C cascade frees. -/
theorem ReleasedObjects.keepsAllocation :
    KeepsAllocation (fun _ object _ _ => object.Released true true true) ReleasedObjects :=
  fun _ _ _ _ _ _ _ _ _ _ heap_eq _ _ _ isFresh held => held.insert heap_eq isFresh

/-- **The kinds of the heap survive the allocation of a closure**: the new closure has the count 1
and fewer than `2 ^ 16` fixed arguments. -/
theorem ReleasedObjects.keepsClosureAllocation (code : Name → Value) :
    KeepsClosureAllocation code ReleasedObjects :=
  ReleasedObjects.keepsAllocation.mono fun _ _ _ _ isFresh => by
    obtain ⟨_, _, _, rfl, fits, _⟩ := isFresh
    exact .inr (.inr ⟨1, rfl, .inr (.inl ⟨rfl, _, _, _, rfl, fits⟩)⟩)

/-- The kinds of the heap have the laws of the route, at every code map. -/
theorem ReleasedObjects.routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) : RouteKeeps projectionIds code ReleasedObjects where
  toDropsKeeps := ReleasedObjects.dropsKeeps projectionIds
  closure := ReleasedObjects.keepsClosureAllocation code
  jump := KeepsJump.up ReleasedObjects.keepsJump
  erase := fun _ _ held => held.eraseObject _

/-! ## The headers of the strings and scalar arrays -/

/-- A closure payload is neither a string nor a scalar array. -/
theorem _root_.CertiLean.Runtime.Payload.ScalarOf.not_closure {function : Name} {arity : Nat}
    {fixedArgs : List CertiLean.Runtime.Value} {kind : CertiLean.Runtime.SpecialTag} :
    ¬ (CertiLean.Runtime.Payload.closure function arity fixedArgs).ScalarOf kind := by
  rintro (⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, _, _, payload⟩) <;> cases payload

section PayloadHeaders

variable {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
  {counted : Bool}

/-- The headers of the objects that `select` picks survive the allocation of an object that, if
picked, has the header of its kind at its block. -/
theorem PayloadHeaders.keepsAllocation :
    KeepsAllocation
      (fun _ object memory block => ∀ kind, select object.payload kind →
        (counted = true → object.header.references ≠ .uncounted) → SpecialHeader kind memory block)
      (PayloadHeaders select counted) :=
  KeepsJumpUp.keepsAllocation (KeepsJump.up PayloadHeaders.keepsJump)
    fun _ _ _ _ _ heap_eq isFresh headers _ _ kind lookup selected isCounted below => by
      rw [heap_eq] at lookup
      rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
      · exact isFresh kind selected isCounted
      · exact headers _ _ kind old selected isCounted below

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
  KeepsJumpUp.keepsAllocation (keepsJumpUp code)
    fun _ _ _ _ _ heap_eq isFresh closures _ _ _ _ _ lookup payload => by
      rw [heap_eq] at lookup
      rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
      · exact isFresh _ _ _ payload
      · exact closures _ _ _ _ _ old payload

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
  tagRead :=
    DecRefRuntimeLayer.tagRead_of_headerLoad (objectFields := header.other) (blockBytes := 0)
      related.headerWordRead small

namespace OtherHeaders

/-- The header tags of the objects other than constructors survive the allocation of an object
whose block, if it is no constructor, holds its tag. -/
theorem keepsAllocation :
    KeepsAllocation
      (fun _ object memory block =>
        (¬ ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) →
          memory.validBlock block → HeaderTagRelation memory block object.header.tag)
      fun allocation state memory => OtherHeaders allocation.embedding state.heap memory :=
  KeepsJumpUp.keepsAllocation (KeepsJump.up keepsJump)
    fun _ _ _ _ _ heap_eq isFresh others _ _ lookup kind valid => by
      rw [heap_eq] at lookup
      rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
      · exact isFresh kind valid
      · exact others _ _ old kind valid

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
