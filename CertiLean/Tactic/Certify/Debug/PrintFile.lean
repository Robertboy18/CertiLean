/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.PrintRefines
public import CertiLean.Tactic.Certify.Debug.File
public import CertiLean.Tactic.Certify.CheckedTable.InProgram

/-!
# A counted reader with stderr and a continuation

The writer can use the actual caller's entry allocation to resolve its
stream slots. Every other call and every closure uses the ordinary rules
in the containing program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Print

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {base output : MpzGhost → Runtime.Interface} {codes : Name → Value}
  {writer : Writer} {gives : Source.Model.ForeignAnswers} {calls : SourceCalls}
  {inline : input.inlineClosure = true}

/-- No ordinary primitive or stored term can supply a debug trace call. -/
theorem separateAt {value : Name → SourceValue} {apply : CheckedTable.Application}
    (layout : file.Layout (table writer apply) value) (args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call ``dbgTrace args s t v := by
  intro called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    ((table writer apply).name ()) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh ())] at called
  exact Source.Model.Prim.not_of_not_mem outside.1 called

/-- The empty-table case of trace separation. -/
theorem separate {apply : CheckedTable.Application}
    (layout : file.Layout (table writer apply) emptyValue) (args s t v) :
    ¬ ((file.base emptyValue apply).withPartialApply file.globals).call ``dbgTrace args s t v :=
  separateAt layout args s t v

/-- Check all bodies with the actual values stored in the reader's tables. -/
theorem warmAt {value : Name → SourceValue}
    (layout : file.Layout (table writer (MatchedApplyClosure calls)) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (closures : file.need.closures = true)
    (drops : file.need.drops = true)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (table writer (MatchedApplyClosure calls)) bindings value
        (MatchedApplyClosure calls) inline layers)
    (ready : ExternsUnit gives file.need (model input.program gives base output)
      input file.members file.excluded)
    (linked : declaration ∈ input.program.input.definitions)
    (callbacks : Callbacks file base codes calls)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (keeps : Keeps writer) (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    (writes : Writes writer input.program (output (MpzGhost.withMalloc entry heap).headed)
      (WithCounts 0 (file.tie codes entry heap)))
    (found : member ∈ file.members) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need (model input.program gives base output)
        (file.source (table writer (MatchedApplyClosure calls)) value
          (MatchedApplyClosure calls) gives) (file.warm value)
        input.program ids file.declarations member.function member.declaration member.code
        (RouteStrings input.program) entry heap args s bound result final := by
  let act := fun ghost => action input.program (output ghost)
  have checked := bodies (Host.layers act input.program gives base
    (MpzGhost.withMalloc entry heap).headed)
  have safe := (((Source.Model.routePrims_keepsInPlace (.tables gives) file.smallTags).withWarmCells
    (file.stored value)).withApplyClosure callbacks.keeps)
  exact CheckedTable.File.run layout checked (keepsInPlace safe keeps)
    ready (layout.internal internal ready.outside)
    (fun _ => refines keeps writes (RouteTie.releasesObjects
      (MpzGhost.withMalloc_framed entry heap) drops) (thunk callbacks entry heap)
      (fun _ _ _ held => held.closureHeap (by rw [closures]; exact Bool.or_true _))
      callbacks.objects (separateAt layout) input.contains.nodup linked)
    (directAt callbacks pointers entry heap (Host.applications act))
    (List.mem_map_of_mem (f := Closing.Input.declaration) found)
    (checked.code found) (layout.lookup internal found)

/-- Check all bodies at the entry allocation of the linked writer. -/
theorem warm
    (layout : file.Layout (table writer (MatchedApplyClosure calls)) emptyValue)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (closures : file.need.closures = true)
    (drops : file.need.drops = true)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (table writer (MatchedApplyClosure calls)) bindings emptyValue
        (MatchedApplyClosure calls) inline layers)
    (ready : ExternsUnit gives file.need (model input.program gives base output)
      input file.members file.excluded)
    (linked : declaration ∈ input.program.input.definitions)
    (callbacks : Callbacks file base codes calls)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (keeps : Keeps writer) (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    (writes : Writes writer input.program (output (MpzGhost.withMalloc entry heap).headed)
      (WithCounts 0 (file.tie codes entry heap)))
    (found : member ∈ file.members) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need (model input.program gives base output)
        (file.source (table writer (MatchedApplyClosure calls)) emptyValue
          (MatchedApplyClosure calls) gives) (file.warm emptyValue)
        input.program ids file.declarations member.function member.declaration member.code
        (RouteStrings input.program) entry heap args s bound result final :=
  warmAt layout internal closures drops bodies ready linked callbacks pointers keeps entry heap
    writes found

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
