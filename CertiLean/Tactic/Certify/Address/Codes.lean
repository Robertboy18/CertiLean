/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Graphs
public import CertiLean.Tactic.Certify.CheckedTable.Codes

/-!
# Address reads after initializing closures

An initialized closure keeps its installed code pointer when the caller
adds arguments to the graph. The placement can still be chosen after
the caller's graph is built.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {input : Closing.Input} {file : CheckedTable.File input}
  {member : Closing.Input} {ordinary : List Contract.Entry}

/-- Graph construction and calls at the actual code map left by the stores. -/
def afterCodes (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : ReaderAtCodes :=
  fun codes value reserved w s m => Constructed file member ordinary value codes reserved w s m

/-- Restrict the final heap invariant to the reader's requirements,
keeping every closure code pointer and both byte-storage facts. -/
theorem Verified.afterCodes {stores : Bool} (v : Verified file member ordinary stores)
    (more : RouteConfig) (ids : ProjectionHeaderClight.Identifiers)
    (le : RouteConfig.Extends more file.need) : ∀ codes,
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids codes file.module.cells)
      (Address.afterCodes file member ordinary codes) := by
  refine CheckedTable.File.afterCodes (file := file) le ?_
  intro codes value reserved world state memory typed held bytes warm
  exact v.construct typed held bytes warm

end CertiLean.CompCert.V318.Concrete.Runtime.Address
