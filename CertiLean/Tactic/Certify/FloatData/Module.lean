/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module


public import CertiLean.Tactic.Certify.FloatData.Bindings
public import CertiLean.Tactic.Certify.CheckedTable.Graphs
public import CertiLean.Tactic.Certify.CheckedTable.Check

/-!
# Counted caller graphs with a floating-point array projection

The file reads no stored cells. A caller can supply an arbitrary graph,
including shared arrays and unboxed floating-point values. Construct the
actual entry memory and cover every execution of the recorded member.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatData

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EndToEnd

/-- The projection is disjoint from all of the regular table names. -/
theorem disjoint (op : Unit) : table.name op ∉ CertiLean.Runtime.Primitives.tableNames :=
  (outside op).2

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {gives : Source.Model.ForeignAnswers}
  {base : MpzGhost → Runtime.Interface} {inline : input.inlineClosure = true}
  {member : Closing.Input}

/-- The additional entry is the owned projection. -/
def entries : List Contract.Entry := [entry]

/-- The original body, called with the projection and ordinary table operations. -/
noncomputable def source (file : CheckedTable.File input) (gives : Source.Model.ForeignAnswers) :=
  file.source table (fun _ => .tagged 0) (Source.Model.primsAt file.smallTags).applyClosure gives

/-- Construct the heap from the caller graph and execute the actual checked
body with its helper functions and selected header contracts. -/
theorem graphs
    (layout : ∀ value, file.TypedCells value → file.Layout table value)
    (bodies : ∀ value {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies table bindings value
        (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (layers : ∀ ghost, RouteLayers input.program (base ghost) ghost true)
    (contracts : ∀ ghost, ContractLayer.IncludesOf entries (base ghost) ghost)
    (tables : ExternsUnit gives file.need base input file.members file.excluded)
    (map : RouteFunctions file.need true input.program base
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (found : member ∈ file.members)
    (lookup : file.functions member.declaration.name = some member.function)
    (on : file.need.floats = true) (drops : file.need.drops = true)
    (closed : file.need.closures = false)
    (linked : functionAt input.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_data") = some entry.fundef)
    (statics : file.module.statics = []) (cells : file.module.cells = [])
    (codes : Name → Value) :
    GraphRuns codes input.program (fun e h => base (MpzGhost.withMalloc e h).headed)
      ((source file gives).closeCallsAt file.globals file.declarations)
      member.function member.declaration member.code := by
  let missing : Name → SourceValue := fun _ => .tagged 0
  have typed : file.TypedCells missing := by
    intro entry listed
    rw [cells] at listed
    cases listed
  have placed := layout missing typed
  refine CheckedTable.File.graphRuns (file := file) (T := table)
    (apply := (Source.Model.primsAt file.smallTags).applyClosure)
    (base := base) (gives := gives) (value := missing) ?_ statics cells
  refine CheckedTable.File.warmRuns (definitions := input.program.input.definitions)
    placed (fun {target ghost} => bodies missing) ?_ layers tables map ?_ ?_ found lookup
  · exact keepsInPlace ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _)
  · intro root heap callee
    refine rules (MpzGhost.withMalloc_framed root heap) on drops input.contains.nodup linked
      (contracts _) ?_
    intro args s t v called
    change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored missing)).call
      (table.name ()) args s t v at called
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (placed.fresh ())] at called
    exact Source.Model.Prim.not_of_not_mem (outside ()).1 called
  · intro _ _ enabled
    rw [closed] at enabled
    cases enabled

end CertiLean.CompCert.V318.Concrete.Runtime.FloatData
