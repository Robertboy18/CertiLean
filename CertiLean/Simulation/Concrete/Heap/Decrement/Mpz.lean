/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ReleaseMpz
public import CertiLean.Simulation.Concrete.Heap.Decrement.Call
public import CertiLean.Simulation.Contract.Drops

/-!
# The counted `lean_dec` of a dropped big number

The counted step of the external decrement `lean_dec(x)` or `lean_dec_ref(x)`
(`LocatedEntryRelation.countedDecCallAtRecursiveWith`) asks that every entry be
`DecrementReadyAt x` at its world and target memory. This module gives that premise at the facts
of the checked drops of big numbers:

* `DecrementReadyAt.of_dropsReady`: in a state whose heap a headed ghost ties (`MpzGhost.Ties`,
  the second half of `MpzTied`), a local `x` each of whose heap objects is a big number or a
  constructor whose object fields are all tagged scalars is `DecrementReadyAt x`. For a big number
  the tie gives the header of a big number of its block (`MpzGhost.Ties.mpzHeader`), so the final
  count takes the cold release that frees the block with `lean_del_core`; a constructor of tagged
  fields frees no field (`KeptFields.of_tagged`).
* `DecrementReadyAt.of_ties`: its case where every heap object of `x` is a big number.
* `DecrementReadyAt.of_dropsBig`: its case at `State.DropsBig drops`, for every local of `drops`
  (a heap object of a dropped local is a big number, `State.BigAt`).
* `MpzGhost.Ties.mpzHeaders`: such a tie gives the headers of all big numbers of the heap
  (`MpzHeaders`), the premise under which the deletion loop of `lean_dec_ref_cold` frees big
  numbers (`GeneratedFunctionStateRelation.exists_cascadeOfRuns`).

All hold for every ghost, world, state, target memory, list of locals and closure flag.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- **A local of big numbers and constructors of tagged fields is ready for the counted
`lean_dec`.** In a state whose heap the headed ghost `ghost.headed` ties at `allocation` and
`memory`, a local `objectId` each of whose heap objects is a big number or a constructor whose
object fields are all tagged scalars is `DecrementReadyAt objectId`: the block of a big number has
the header of a big number below the frontier of `allocation`, and a constructor of tagged fields
keeps its fields (`KeptFields.of_tagged`). -/
theorem DecrementReadyAt.of_dropsReady {ghost : MpzGhost} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {objectId : FVarId}
    {closures : Bool} {cells : List CertiLean.Runtime.Address}
    (ties : ghost.headed.Ties allocation source.heap memory)
    (ready :
      ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
        source.read objectId = some (.heap address) → source.heap address = some object →
          (∃ value, object.payload = .mpz value) ∨
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
                ∀ value ∈ objectFields, ∃ payload, value = .tagged payload) :
    DecrementReadyAt objectId allocation source memory closures cells :=
  fun read lookup _ =>
    match ready read lookup with
    | .inl ⟨value, payload⟩ =>
        .inr (.inr ⟨⟨value, payload⟩, fun below => ties.mpzHeader below lookup payload⟩)
    | .inr ⟨objectFields, usizeFields, scalarBytes, payload, tagged⟩ =>
        .inl ⟨objectFields, usizeFields, scalarBytes, payload,
          CertiLean.Runtime.KeptFields.of_tagged tagged⟩

/-- **A local of big numbers is ready for the counted `lean_dec`**: the case of
`DecrementReadyAt.of_dropsReady` where every heap object of `objectId` is a big number. -/
theorem DecrementReadyAt.of_ties {ghost : MpzGhost} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {objectId : FVarId}
    {closures : Bool} {cells : List CertiLean.Runtime.Address}
    (ties : ghost.headed.Ties allocation source.heap memory)
    (bigCells :
      ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
        source.read objectId = some (.heap address) → source.heap address = some object →
          ∃ value, object.payload = .mpz value) :
    DecrementReadyAt objectId allocation source memory closures cells :=
  DecrementReadyAt.of_dropsReady ties fun read lookup => .inl (bigCells read lookup)

/-- **Every dropped local of big numbers is ready for the counted `lean_dec`.** In a state with
`State.DropsBig drops` whose heap the headed ghost `ghost.headed` ties at `allocation` and
`memory`, every local `objectId` of `drops` is `DecrementReadyAt objectId`
(`DecrementReadyAt.of_ties`). -/
theorem DecrementReadyAt.of_dropsBig {ghost : MpzGhost} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {drops : List FVarId}
    {objectId : FVarId} {closures : Bool} {cells : List CertiLean.Runtime.Address}
    (ties : ghost.headed.Ties allocation source.heap memory) (big : source.DropsBig drops)
    (member : objectId ∈ drops) :
    DecrementReadyAt objectId allocation source memory closures cells :=
  DecrementReadyAt.of_ties ties fun read lookup => (big member read).2 lookup

/-- A headed ghost that ties the heap of `source` gives the headers of all its big numbers
(`MpzHeaders`, by `MpzGhost.Ties.mpzHeader`). -/
theorem MpzGhost.Ties.mpzHeaders {ghost : MpzGhost} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (ties : ghost.headed.Ties allocation source.heap memory) :
    MpzHeaders allocation source memory :=
  fun _ _ _ lookup payload below => ties.mpzHeader below lookup payload

end CertiLean.CompCert.V318.Concrete.Runtime
