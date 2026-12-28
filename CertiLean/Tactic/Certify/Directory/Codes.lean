/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Directory.Startup
public import CertiLean.Tactic.Certify.CheckedTable.Codes

/-!
# Directory readers with initialized closures

Install the runtime's empty array once and place each caller graph
at the same code map that the initialization sequence used.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {input : Closing.Input} {file : CheckedTable.File input}
  {member : Closing.Input} {ordinary : List Contract.Entry}

/-- The graph construction retains the empty-array root and its slot
after a closure-bearing initialization. -/
def afterCodes (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : ReaderAtCodes :=
  fun codes value reserved a s m =>
    Constructed file member ordinary file.need.toRouteNeeds (RouteStrings input.program)
      value codes reserved a s m

/-- The initialization run supplies the entire warm heap, including
the code pointers used by every later callback. -/
theorem Verified.afterCodes (v : Verified file member ordinary)
    (more : RouteConfig) (ids : ProjectionHeaderClight.Identifiers)
    (le : RouteConfig.Extends more file.need) : ∀ codes,
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids codes file.module.cells)
      (DirectoryRead.afterCodes file member ordinary codes) := by
  refine CheckedTable.File.afterCodes (file := file) le ?_
  intro codes value reserved world state memory typed held bytes warm
  exact v.construct typed held bytes warm (fun h => h)

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
