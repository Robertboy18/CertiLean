/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.CheckedTable.Startup
public import CertiLean.Tactic.Certify.Built.CodeMap

/-!
# Reading a checked file at its installed code pointers

A static closure keeps the code pointer written by the initializer.
Use that same map when constructing each caller graph.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {input : Closing.Input} {file : CheckedTable.File input}
  {more : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}

/-- Restrict the initialized heap to the reader's requirements,
keeping every closure code pointer and both byte-storage facts. -/
theorem afterCodes {after : ReaderAtCodes} (le : RouteConfig.Extends more file.need)
    (use : ∀ ⦃codes value reserved world state memory⦄, file.TypedCells value →
      HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program)
        reserved world state memory →
      (file.need.byteWrites = true → ByteStorage world state memory) →
      file.warm value reserved world memory →
      after codes value reserved world state memory) : ∀ codes,
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids codes file.module.cells) (after codes) := by
  intro codes value reserved world state memory warm start
  obtain ⟨typed, valid, entry, tie⟩ := start
  refine use typed ?_ (fun on =>
    ⟨tie.tied.byteSpace (le.byteWrites on), tie.tied.byteOwner (le.byteWrites on)⟩) warm
  exact TieHeld.heapHeld (projectionIds := ids) (entry := entry)
    ⟨tie.relation, tie.counts, tie.tied.restrictTo le.toExtends nofun⟩ valid

end CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File
