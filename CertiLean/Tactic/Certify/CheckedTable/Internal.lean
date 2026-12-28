/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# A file with internal calls only

The ordinary functions need no table entries when the map is just the
recorded module. Use the same kernel test for disjointness as other files.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {runtime : Runtime.Interface} {ghost : MpzGhost}

/-- No modeled primitive can hit an internal function. Statements of the
ordinary table calls remain external, as checked on the declared names. -/
theorem Layout.internal (layout : file.Layout T value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (outside : Closing.Input.declaresTable (input :: file.members) = false)
    {baseRuntime : MpzGhost → Runtime.Interface} :
    RouteFunctions file.need true input.program baseRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions where
  outside _ _ listed := by
    rw [internal]
    exact Closing.moduleFunctions_eq_none fun m mem same =>
      Closing.Input.notMem_tableNames_of_declaresTable outside (List.mem_cons_of_mem _ mem)
        (same ▸ listed)
  refines := by
    intro codes entry heap name arguments state finalState result typed fn found
    have gone := Closing.moduleFunctions_eq_none_of_mem_primNames (members := file.members)
      (fun m mem => layout.ordinary _ (List.mem_map_of_mem mem))
      (Source.Model.Prim.mem_primNames typed.2)
    rw [internal, gone] at found
    contradiction

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
