/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract.Counted

/-!
# Dropped locals that are ready for the runtime header's decrement

The premise `CountedDropReady` of the counted contract route at `drops = true`
(`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops`) from the readiness of the runtime
header's decrement:

* `CountedDropReady.of_readyAt`: a local that is `DecrementReadyAt` at every state of the
  invariant and the tie (the object of a final count that it reads is a constructor whose fields
  stay alive, a single-threaded object of count 1 whose worklist is `ReleaseReady`, or a big
  number whose block has its header) is `CountedDropReady` under the laws `KeepsDecrement` and
  `KeepsRelease` of the tie, when the decrement of the local leads from a state of the invariant to
  a state of `after` (the fact of the code after the `dec`; the invariant itself by default).
* `CountedDropReady.of_decrementReady`: its corollary at a local that is `DecrementReady` on the
  invariant (`DecrementReady.readyAt`). `DecrementReady.of_ownedLocalsReady` gives
  `DecrementReady` at every owned local of `OwnedLocalsReady`.

Both hold for every program, state and object.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- **A local that is `DecrementReadyAt` on the invariant is `CountedDropReady`**: when at every
state of `invariant` and `good` the object of a final count that `objectId` reads is a constructor
whose fields stay alive (`KeptFields`), a single-threaded object of count 1 whose worklist is
`ReleaseReadyExcept` at no held-out cell, or a big number whose block, when it is below the world's
next address, has its header (`DecrementReadyAt objectId allocation source memory`), the final
decrement frees that constructor (`Freeable` at `heapCount` fields), the release cascade of that
object (`ReleaseReadyExcept.nil_iff`) or that big number (`Freeable` at no field: the source
relation puts every heap address below the world's next address, `heapAddressBelow`), and every
decrement of the value of `objectId` from a state of `invariant` leads to a state of `after`. It
holds for every program, state and object. -/
theorem CountedDropReady.of_readyAt {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant after : Option (CertiLean.Runtime.State → Prop)} {objectId : FVarId}
    {scalars : Bool}
    (keepsDecrement : KeepsDecrement good) (keepsRelease : KeepsRelease good)
    (ready : ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, InvariantHolds invariant source → good allocation source memory →
          DecrementReadyAt objectId allocation source memory (scalars := scalars))
    (decKeeps : ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, InvariantHolds invariant source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            InvariantHolds after later) :
    CountedDropReady projectionIds good invariant objectId (after := after) (scalars := scalars) :=
  ⟨keepsDecrement, keepsRelease,
    fun relation holds goodHolds read lookup final =>
      (ready holds goodHolds read lookup final).elim
        (fun ⟨objectFields, usizeFields, scalarBytes, payload, keptFields⟩ =>
          .inl ⟨_, .inl ⟨objectFields, usizeFields, scalarBytes, payload, keptFields,
            Nat.le_refl _⟩⟩)
        fun rest => rest.elim
          (fun ⟨single, released, _⟩ =>
            .inr ⟨single, CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mp released⟩)
          fun ⟨big, header⟩ => .inl ⟨0, .inr ⟨big, header (relation.heapAddressBelow lookup)⟩⟩,
    fun holds goodHolds => ready holds goodHolds, decKeeps, nofun⟩

/-- **A local that is `DecrementReady` on the invariant is `CountedDropReady`**: the corollary of
`CountedDropReady.of_readyAt` at a local whose object of a final count is, at every state of
`invariant`, a constructor whose fields stay alive or a single-threaded object of count 1 whose
worklist is `ReleaseReadyExcept` at no held-out cell (`DecrementReady objectId source`, for example
at an owned local of `OwnedLocalsReady` by `DecrementReady.of_ownedLocalsReady`), through
`DecrementReady.readyAt`, at the same `after`. It holds for every program, state and object. -/
theorem CountedDropReady.of_decrementReady {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant after : Option (CertiLean.Runtime.State → Prop)} {objectId : FVarId}
    {scalars : Bool}
    (keepsDecrement : KeepsDecrement good) (keepsRelease : KeepsRelease good)
    (ready : ∀ {source : CertiLean.Runtime.State}, InvariantHolds invariant source →
        DecrementReady objectId source (scalars := scalars))
    (decKeeps : ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, InvariantHolds invariant source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            InvariantHolds after later) :
    CountedDropReady projectionIds good invariant objectId (after := after) (scalars := scalars) :=
  .of_readyAt keepsDecrement keepsRelease (fun holds _ => (@ready _ holds).readyAt _ _) decKeeps

/-- Consume the head of the owned locals at a counted site. Both a checked
tagged drop and a heap release preserve ownership of the tail. The scalar
flag follows the source invariant through both decrement implementations. -/
theorem CountedDropReady.of_ownedHead {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {id : FVarId} {owned borrowed : List FVarId} {scalars : Bool}
    (keepsDecrement : KeepsDecrement good) (keepsRelease : KeepsRelease good) :
    CountedDropReady projectionIds good
      (some fun s => CertiLean.Runtime.OwnedLocalsReady (id :: owned) borrowed s false false scalars)
      id (after := some fun s => CertiLean.Runtime.OwnedLocalsReady owned [] s false false scalars)
      (scalars := scalars) := by
  refine .of_decrementReady keepsDecrement keepsRelease
    (fun ready => DecrementReady.of_ownedLocalsReady (owned := id :: owned) (borrowed := borrowed)
      ready (.head _)) ?_
  intro source later value check ready read step
  change CertiLean.Runtime.OwnedLocalsReady (id :: owned) borrowed source false false scalars at ready
  cases step with
  | taggedChecked payload => exact ready.release read (.tail (.tagged payload [] _) (.refl [] _))
  | genericHeap _ release => exact ready.release read release

end CertiLean.CompCert.V318.Concrete.Runtime
