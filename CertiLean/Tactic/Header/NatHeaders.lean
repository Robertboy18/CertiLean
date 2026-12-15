/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Header.NatExternal
import CertiLean.Simulation.Concrete.Heap.HeaderKeeps
import CertiLean.Simulation.Concrete.Heap.HeaderAlloc

/-!
# The header tags of the heap objects other than constructors through the `Nat` runtime calls

* `CallInvariant.others`: beside every invariant of the calls of the table of the exported `Nat`
  runtime functions (`CallInvariant`), at every ghost whose reading of a block as a big number
  gives the header of a big number at that block (the headed ghosts,
  `MpzGhost.headed_mpzHeader`), the header tags of the heap objects other than constructors
  (`OtherHeaders`) are again an invariant of these calls: the steps that keep every existing
  block keep them (`OtherHeaders.keepsPreserveTarget`), and the fresh big number of a call has
  the big number tag in the header that the ghost reads (`OtherHeaders.allocate`,
  `HeaderTagRelation.ofMpzHeader`). So `natCallsRefineAtWith` gives the refinement of these calls
  under the invariant with `OtherHeaders`, the premise of the run of the `lean_obj_tag` callee on
  a discriminant of any kind (`ObjectTagCalleeRuns.of_others`).

It holds for every program, runtime, ghost, entry world and invariant.
-/

namespace CertiLean.Tactic.Header.NatExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **`OtherHeaders` beside every invariant of the calls of the table.** At a ghost whose reading
of a block as a big number gives the header of a big number there (`header`), `good` and
`OtherHeaders` together are an invariant of the calls of the table whenever `good` is one. -/
theorem CallInvariant.others {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : CallInvariant projectionIds ghost entry good)
    (header :
      ∀ ⦃memory : Memory.State⦄ ⦃block : Block⦄ ⦃value : Int⦄,
        ghost.mpzOf memory block = some value → MpzHeader memory block) :
    CallInvariant projectionIds ghost entry fun allocation state memory =>
      good allocation state memory ∧ OtherHeaders allocation.embedding state.heap memory where
  tie _ _ _ both := invariant.tie both.1
  keeps _ _ _ _ _ _ relation both extension preserved :=
    ⟨invariant.keeps relation both.1 extension preserved,
      OtherHeaders.keepsPreserveTarget relation extension preserved both.2⟩
  grows _ _ _ _ _ _ _ relation both extension laterNext preserved reading count writable :=
    ⟨invariant.grows relation both.1 extension laterNext preserved reading count writable,
      both.2.allocate relation extension preserved fun valid =>
        HeaderTagRelation.ofMpzHeader (header reading) valid⟩

end CertiLean.Tactic.Header.NatExternal
