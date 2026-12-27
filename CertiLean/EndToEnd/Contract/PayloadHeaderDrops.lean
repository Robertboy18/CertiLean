/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Drops
public import CertiLean.EndToEnd.Closing.ArrayGroundValues
public import CertiLean.Simulation.Concrete.Heap.PayloadHeaderKeeps

/-!
# The headers of the special kinds on the counted route with checked drops

`PayloadHeaders select counted` (`Data/ReleaseCascade.lean`) is the premise of the release of a
big number, a string, a scalar array, a file or a lock by `lean_del_core`: the header of its kind
at the block of every heap object that `select` picks (only those not persistent when
`counted = true`), for a file and a lock with the word of a plain class at byte 8. With the headers
of the strings, scalar arrays, files and locks (`Payload.ScalarOf`) at `counted = true` in the tie of
a body, the last reference of a non-persistent `dec` releases such an object (`DecrementReadyAt` at
`scalars = true`).

* `PayloadHeaders.dropsKeeps`: the headers have the laws of the drops (`DropsKeeps`) when `select`
  picks no constructor, which holds for `Payload.ScalarOf` (`Payload.ScalarOf.not_constructor`);
  so they join every tie of the counted route with checked drops (`DropsKeeps.and`).
* `GroundValueInitialWorld.payloadHeaders`: at `counted = true` the headers hold at every initial
  world of ground statics, for every `select`: every object of that world is an uncounted static
  (a ground string or the object of a constructor static).

Both hold for every selection, program, world and memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The headers of the objects that `select` picks have the laws of the drops when `select` picks
no constructor (`constructors`): `PayloadHeaders.keeps`, `.keepsIncrementZero`,
`.keepsReplaceStore`, `.keepsDecrement`, `.keepsRelease` and `.keepsPreserveTarget`. -/
theorem PayloadHeaders.dropsKeeps
    {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
    {counted : Bool} (projectionIds : ProjectionHeaderClight.Identifiers)
    (constructors : ∀ objectFields usizeFields scalarBytes kind,
      ¬ select (.constructor objectFields usizeFields scalarBytes) kind) :
    DropsKeeps projectionIds (PayloadHeaders select counted) :=
  ⟨PayloadHeaders.keeps projectionIds constructors, PayloadHeaders.keepsIncrementZero,
    PayloadHeaders.keepsReplaceStore constructors, PayloadHeaders.keepsDecrement,
    PayloadHeaders.keepsRelease, PayloadHeaders.keepsPreserveTarget⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- At `counted = true` the headers of the objects that `select` picks hold at every initial world
of ground statics, for every `select`: every object below its frontier is a ground string or the
object of a constructor static (`GroundValueAt`), and both are uncounted. -/
theorem GroundValueInitialWorld.payloadHeaders {program : CheckedProgram}
    {declarations : List (Lean.Compiler.LCNF.Decl .impure)}
    {pointers : List (Lean.Name × Clight.Ident)} {strings : List (Lean.Name × String)}
    {memory : Memory.State} {address : Lean.Name → SourceAddress} {allocation : BlockAllocation}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    (select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop) :
    PayloadHeaders select true allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory := by
  intro source object _ lookup _ isCounted below
  obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
  rw [GroundStatics.initialSourceOf_heap below] at lookup
  rcases world.2.2.2.2.2.1 entry member with
    ⟨_, _, _, heap, _⟩ | ⟨_, _, _, _, _, _, heap⟩ <;>
  · rw [heap] at lookup
    obtain rfl := Option.some.inj lookup
    exact (isCounted rfl rfl).elim

end CertiLean.EndToEnd
