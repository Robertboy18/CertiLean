/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Bindings
public import CertiLean.Tactic.Certify.Debug.Runtime
public import CertiLean.Tactic.Certify.CheckedTable.Graphs
public import CertiLean.Tactic.Certify.CheckedTable.CallbackSteps

/-!
# Applying a checked continuation in the eventful runtime

The caller supplies proofs of the closure code at the same program, world
and callback runtime for all branches. The debug extern receives the thunk
directly and has no access to the enclosing function's stack frame. Its
application proof therefore uses the counted tie alone. Direct applications
add the particular root frame and preserve it as usual.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {used : Op → Bool}
  {base : MpzGhost → Runtime.Interface} {gives : Source.Model.ForeignAnswers}
  {codes : Name → Value} {calls : SourceCalls} {inline : input.inlineClosure = true}

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

/-- The callback obligation is the ordinary counted one for functions in
the program. Requiring it without a warm-memory premise lets an external
invoke the callback directly. -/
abbrev Callbacks (file : CheckedTable.File input) (base : MpzGhost → Runtime.Interface)
    (codes : Name → Value) (calls : SourceCalls) :=
  RouteForeignClosures file.need base input.program ids codes [] calls

/-- No standard primitive or warm read can supply one of the new calls. -/
theorem separate {apply : CheckedTable.Application}
    (layout : file.Layout (table apply) value) (op : Op) (args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call op.name args s t v := by
  intro called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    ((table apply).name op) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh op)] at called
  exact Source.Model.Prim.not_of_not_mem (outside op).1 called

/-- Each actual callback has its code and its stopped run in this program,
with the enclosing invocation's original counted tie. -/
private theorem callees (callbacks : Callbacks file base codes calls)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    CalleesRunWith input.program (base (MpzGhost.withMalloc entry heap).headed) ids codes
      calls [file.tie codes entry heap] :=
  fun _ _ _ _ _ called => callbacks.runs entry heap 0 _ _ _ _ _ ⟨List.not_mem_nil, called⟩

/-- The thunk runs at the external boundary, under its caller's full
invariant and counts. -/
theorem thunk (callbacks : Callbacks file base codes calls)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend input.program (base (MpzGhost.withMalloc entry heap).headed))
      ids codes (MatchedApplyClosure calls) 0 [file.tie codes entry heap] := by
  have step := RouteTie.step (need := file.need) (code := codes)
    (strings := RouteStrings input.program) (entry := entry) (projectionIds := ids)
    (MpzGhost.withMalloc_framed entry heap).headed
  exact CheckedTable.externalApplications step callbacks.keeps (callees callbacks entry heap)

/-- An ordinary direct application in the same body uses precisely the
same callback code, with an additional warm-frame obligation. -/
theorem directAt (callbacks : Callbacks file base codes calls)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) {target : Runtime.Interface}
    (lift : ∀ {extra}, CountedApplicationsRefineWith
      (ClosureApplicationRuntimeLayer.extend input.program
        (base (MpzGhost.withMalloc entry heap).headed))
      ids codes (MatchedApplyClosure calls) 0 extra →
      CountedApplicationsRefineWith target ids codes (MatchedApplyClosure calls) 0 extra) :
    file.Applications value target
      (MatchedApplyClosure calls) codes entry heap := by
  have step := RouteTie.step (need := file.need) (code := codes)
    (strings := RouteStrings input.program) (entry := entry) (projectionIds := ids)
    (MpzGhost.withMalloc_framed entry heap).headed
  exact CheckedTable.File.ApplicationsAt.ofCallees step
    (fun enabled _ _ _ held => held.closureHeap (by rw [enabled]; exact Bool.or_true _))
    callbacks.keeps (fun _ _ _ _ _ => callbacks.objects) (callees callbacks entry heap) pointers lift

/-- Direct applications in the ordinary debug runtime. -/
theorem direct (callbacks : Callbacks file base codes calls)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    file.Applications value (model input.program gives base (MpzGhost.withMalloc entry heap).headed)
      (MatchedApplyClosure calls) codes entry heap :=
  directAt callbacks pointers entry heap applications

/-- Execute an actual member at every warm caller, including both branches
of a conditional with the same incoming closure. -/
theorem warmAt {runtime : MpzGhost → Runtime.Interface}
    (layout : file.Layout (table (MatchedApplyClosure calls)) value)
    (closures : file.need.closures = true)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (table (MatchedApplyClosure calls)) (bindings used) value
        (MatchedApplyClosure calls) inline layers)
    (layers : ∀ ghost, RouteLayers input.program (runtime ghost) ghost true)
    (ready : ExternsUnit gives file.need runtime input file.members file.excluded)
    (map : RouteFunctions file.need true input.program runtime ids file.declarations file.functions)
    (linked : Linked input.program used)
    (requests : ∀ ghost, Includes (runtime ghost)
      (ClosureApplicationRuntimeLayer.extend input.program (base ghost)))
    (callbacks : Callbacks file base codes calls)
    (direct : ∀ entry heap, file.Applications value
      (runtime (MpzGhost.withMalloc entry heap).headed) (MatchedApplyClosure calls) codes entry heap)
    (found : member ∈ file.members)
    (lookup : file.functions member.declaration.name = some member.function) :
    RouteWarmModuleCallRefinesAt codes file.globals file.need runtime
      (file.source (table (MatchedApplyClosure calls)) value (MatchedApplyClosure calls) gives)
      (file.warm value) input.program ids file.declarations
      member.function member.declaration member.code := by
  have safe := (((Source.Model.routePrims_keepsInPlace (.tables gives) file.smallTags).withWarmCells
    (file.stored value)).withApplyClosure callbacks.keeps)
  exact CheckedTable.File.warmRuns layout bodies (keepsInPlace safe)
    layers ready map
    (fun entry heap _ => refines (requests _) (thunk callbacks entry heap)
      (fun _ _ _ held => held.closureHeap (by rw [closures]; exact Bool.or_true _))
      callbacks.objects (separate layout) input.contains.nodup linked)
    direct found lookup

/-- A module without selected header functions uses its own function map. -/
theorem warm
    (layout : file.Layout (table (MatchedApplyClosure calls)) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (closures : file.need.closures = true)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (table (MatchedApplyClosure calls)) (bindings used) value
        (MatchedApplyClosure calls) inline layers)
    (ready : ExternsUnit gives file.need (model input.program gives base) input file.members file.excluded)
    (linked : Linked input.program used)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : Callbacks file base codes calls) (found : member ∈ file.members) :
    RouteWarmModuleCallRefinesAt codes file.globals file.need (model input.program gives base)
      (file.source (table (MatchedApplyClosure calls)) value (MatchedApplyClosure calls) gives)
      (file.warm value) input.program ids file.declarations
      member.function member.declaration member.code :=
  warmAt layout closures bodies (layers input.program gives base) ready
    (layout.internal internal ready.outside) linked (includes input.program gives base)
    callbacks (direct callbacks pointers) found (layout.lookup internal found)

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
