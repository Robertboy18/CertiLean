/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Run
public import CertiLean.Tactic.Certify.Built.Writes

/-!
# Caller graphs for files with additional tables

The warm claim at every entry serves both reached-memory claims and the
construction of a memory for each caller graph. The latter also realizes
the encodings and byte storage of arrays, strings and other heap objects.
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

variable {input : Closing.Input} {file : File input} {member : Closing.Input}
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {base : MpzGhost → Runtime.Interface} {codes : Name → Value}
  {inline : input.inlineClosure = true}

/-- Check a member using the table at each counted entry. The resulting
claim is the standard warm claim used by the graph and builder proofs. -/
theorem warmRuns
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (layout : file.Layout T value)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies T bindings value apply inline layers)
    (safe : (file.source T value apply gives).KeepsInPlace)
    (layers : ∀ ghost, RouteLayers input.program (base ghost) ghost true)
    (tables : ExternsUnit gives file.need base input file.members file.excluded)
    (map : RouteFunctions file.need true input.program base
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (rules : ∀ entry heap,
      ∀ callee : JoinedCallee input.program (base (MpzGhost.withMalloc entry heap).headed),
      Refines bindings T input.program (base (MpzGhost.withMalloc entry heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        ((file.base value apply).withPartialApply file.globals) gives callee
        (file.tie codes entry heap) definitions)
    (apps : ∀ entry heap, file.Applications value (base (MpzGhost.withMalloc entry heap).headed)
      apply codes entry heap)
    (found : member ∈ file.members)
    (lookup : file.functions member.declaration.name = some member.function) :
    RouteWarmModuleCallRefinesAt codes file.globals file.need base
      (file.source T value apply gives) (file.warm value) input.program
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
      member.function member.declaration member.code := by
  intro entry heap
  have checked := bodies (layers (MpzGhost.withMalloc entry heap).headed)
  exact run layout checked safe tables map (rules entry heap) (apps entry heap)
    (List.mem_map_of_mem (f := Closing.Input.declaration) found) (checked.code found) lookup

/-- A member with no reads of stored terms runs on every caller graph, with
the initial memory and all heap representations constructed by the proof. -/
theorem graphRuns
    (runs : RouteWarmModuleCallRefinesAt codes file.globals file.need base
      (file.source T value apply gives) (file.warm value) input.program
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
      member.function member.declaration member.code)
    (statics : file.module.statics = []) (cells : file.module.cells = []) :
    GraphRuns codes input.program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      ((file.source T value apply gives).closeCallsAt file.globals file.declarations)
      member.function member.declaration member.code := by
  refine runs.graphRuns ?_ input.emptyInitialWorld
  intro a m
  unfold warm
  rw [statics, cells]
  exact Closing.emptyTables _ _ _ a m

/-- A member whose stored terms are statics uses the checked initialization
plan. The source read values come from the plan's own static objects. -/
theorem staticGraphs
    {plan : StaticPlan} {names : List (Name × String)}
    (table : file.module.statics =
      names.map fun e => (e.1, LP64ClightContext.sourceIdentifier e.2))
    (cells : file.module.cells = [])
    (values : value = plan.value input.programCertificate.surfaceUnit.items names)
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck file.members file.module.statics = true)
    (runs : RouteWarmModuleCallRefinesAt codes file.globals file.need base
      (file.source T value apply gives) (file.warm value) input.program
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
      member.function member.declaration member.code) :
    StaticGraphRuns codes input plan names
      (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      ((file.source T value apply gives).closeCallsAt file.globals file.declarations)
      member.function member.declaration member.code := by
  unfold warm at runs
  rw [cells] at runs
  exact RouteWarmModuleCallRefinesAt.staticGraphs table values sound coded reads objects runs

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
