/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Startup
public import CertiLean.Tactic.Certify.Directory.Graphs

/-!
# Directory readers on the heap left by module initialization

The initialized file supplies the representation of every stored value.
The directory reader installs its own persistent root after initialization
and before the caller places any arguments.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.DirectoryRead

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {root : SourceAddress} {slot : Block} {value : Name → SourceValue}
  {codes : Name → Value} {ordinary : List Contract.Entry}
  {reserved : Block → Prop} {a : BlockAllocation} {s : CertiLean.Runtime.State}
  {m : Memory.State}

/-- The caller chooses the code map. The empty array and the extension
of each caller graph are built at that map. -/
def afterGraphs (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : AfterCells :=
  fun value reserved a s m => ∀ codes,
    Constructed file member ordinary file.need.toRouteNeeds (RouteStrings input.program)
      value codes reserved a s m

/-- The initialized tables supply every warm premise of the graph proof.
Callbacks, when used, remain bound to their actual code map and runtime. -/
theorem Verified.afterTied (v : Verified file member ordinary)
    (more : RouteConfig) (ids : ProjectionHeaderClight.Identifiers)
    (le : RouteConfig.Extends more file.need) :
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids noCode file.module.cells)
      (afterGraphs file member ordinary) := by
  refine CheckedTable.File.afterTied (file := file) le ?_
  intro value reserved a s m typed held bytes warm codes
  exact v.construct typed (held codes) bytes warm (fun h => h)

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
