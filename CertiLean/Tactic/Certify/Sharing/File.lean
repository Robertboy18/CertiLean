/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Runtime
public import CertiLean.Tactic.Certify.Sharing.Bindings
public import CertiLean.Tactic.Certify.Debug.File
public import CertiLean.Tactic.Certify.CheckedTable.AtGraph
public import CertiLean.Tactic.Certify.CheckedTable.Check
public import CertiLean.Tactic.Certify.CheckedTable.Arithmetic

/-!
# Counting an actual wrapper and its user-supplied methods

Methods of a StateFactory are closures in the checked program. The same
callback premise covers the enclosing monad's pure call. The program must
supply runs for every callback permitted by the source, under the full tie.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer)

open Lean.Compiler.LCNF
local notation "projection" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {ordinary : List Contract.Entry} {value : Name → SourceValue}
  {codes : Name → Value} {calls : SourceCalls} {gives : Source.Model.ForeignAnswers}
  {base : MpzGhost → Runtime.Interface}

/-- Checked bodies, exact linkage, and the whole ordinary target map. -/
structure Verified (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop where
  inline : input.inlineClosure = true
  layout : ∀ action value, file.TypedCells value → file.Layout (tableFor action) value
  bodies : ∀ action apply value {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.Bodies (tableFor action) bindings value apply inline layers
  linked : functionAt input.program.input.definitions
    (LP64ClightContext.sourceIdentifier "lean_state_sharecommon") = some prototype
  drops : file.need.drops = true
  closures : file.need.closures = true
  tags : file.need.tags = true
  scalars : file.need.scalars = true
  arrays : file.need.arrays = true
  bytes : file.need.bytes = true
  space : file.need.byteWrites = true
  maps : ∀ gives (rt : MpzGhost → Runtime.Interface),
    RouteRuntime input.program rt (.tables gives) ordinary →
    ExternsUnit gives file.need rt input file.members file.excluded ∧
      HeaderFunctions true input.program rt projection file.declarations file.functions
  found : member ∈ file.members
  lookup : file.functions member.declaration.name = some member.function

/-- Neither an ordinary primitive nor a stored term supplies the sharing call. -/
theorem separate {apply : CheckedTable.Application} {action}
    (layout : file.Layout (tableFor action) value) (args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call
      ``ShareCommon.State.shareCommon args s t v := by
  intro called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    ((tableFor action).name ()) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh ())] at called
  exact Source.Model.Prim.not_of_not_mem outside.1 called

/-- Run a checked member with both the hidden factory calls and any
ordinary applications using the same real closure functions. -/
theorem Verified.warm (v : Verified file member ordinary)
    (ok : RouteRuntime input.program base (.tables gives) ordinary)
    (typed : file.TypedCells value)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : RouteForeignClosures file.need base input.program projection codes [] calls) :
    RouteWarmModuleCallRefinesAt codes file.globals file.need (model input.program base)
      (file.source (table (MatchedApplyClosure calls)) value (MatchedApplyClosure calls) gives)
      (file.warm value) input.program projection file.declarations
      member.function member.declaration member.code := by
  have layout := v.layout (SourceOp (MatchedApplyClosure calls)) value typed
  have safe := (((Source.Model.routePrims_keepsInPlace (.tables gives) file.smallTags).withWarmCells
    (file.stored value)).withApplyClosure callbacks.keeps)
  obtain ⟨tables, headers⟩ := v.maps gives _ (runtime ok)
  have map : RouteFunctions file.need true input.program (model input.program base)
      projection file.declarations file.functions := by
    refine ⟨headers.outside, ?_⟩
    intro codes entry heap
    have framed := MpzGhost.withMalloc_framed entry heap
    exact headers.refines (RouteTie.tableKeeps framed)
      (RouteTie.step (projectionIds := projection) framed.headed).decrement
  refine CheckedTable.File.warmRuns (definitions := input.program.input.definitions)
    layout (v.bodies _ _ value) (keepsInPlace safe)
    (runtime ok).layers tables map ?_
    (fun entry heap => Debug.directAt (file := file) callbacks pointers entry heap
      (fun run => applications run)) v.found v.lookup
  intro entry heap callee
  have framed := MpzGhost.withMalloc_framed entry heap
  refine rules (includes _ _ _) (simulates (ForeignCalls.laws framed)
    (RouteTie.releasesObjects framed v.drops)
    (Debug.thunk (file := file) callbacks entry heap)
    (fun _ _ _ held => held.others v.tags) (fun _ _ _ held => held.scalarHeap v.scalars)
    (fun _ _ _ held => (held.reads v.arrays).1)
    (fun _ _ _ held => held.byteArrays v.bytes)
    (fun _ _ _ held => held.byteSpace v.space) ?_)
    (fun _ _ _ _ step => (Step.keeps safe step).1.1)
    input.contains.nodup v.linked (separate layout)
  exact fun _ _ _ held => held.closureHeap (by rw [v.closures]; exact Bool.or_true _)

/-- A wrapper may read the map or set implementation from an initialized
global. Every entry heap must represent the very same stored values as
the source. This also covers once cells without assuming they terminate. -/
def ReachedRuns (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) ordinary →
    ∀ value, file.TypedCells value →
    ∀ (codes : Name → Value) (calls : SourceCalls),
    CodePointers input.program (input.resolved.context input.runtime) codes →
    RouteForeignClosures file.need base input.program projection codes [] calls →
    ∀ reserved allocation state memory,
      HeapHeld .all codes True reserved allocation state memory →
      ByteStorage allocation state memory →
      file.warm value reserved allocation memory →
      CheckedTable.File.AtGraph member input.program
        (model input.program base (MpzGhost.withMalloc allocation state.heap).headed)
        ((file.source (table (MatchedApplyClosure calls)) value
          (MatchedApplyClosure calls) gives).closeCallsAt file.globals file.declarations)
        reserved allocation state memory

/-- Specialize the checked file to the supplied heap, keeping its code
addresses, stored objects and writable byte storage fixed at entry. -/
theorem Verified.reached (v : Verified file member ordinary) :
    ReachedRuns file member ordinary := by
  intro gives base ok value typed codes calls pointers callbacks reserved a s m held bytes placed
  let apply := MatchedApplyClosure calls
  refine CheckedTable.File.atGraph (file := file) (member := member) (T := table apply)
    (apply := apply) (gives := gives) (base := model input.program base)
    held (fun _ => bytes) placed ?_
  intro args entry result final
  exact v.warm ok typed pointers callbacks a s.heap args s entry result final

/-- Graph inputs may have arbitrary aliases. A callback obligation covers
the factory and the outer applications at all reached states. -/
def Runs (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) ordinary →
    ∀ (other : Name → Value) (calls : SourceCalls),
    let codes := codePointerMap input.program (input.resolved.context input.runtime) other
    RouteForeignClosures file.need base input.program projection codes [] calls →
      GraphRuns codes input.program
        (fun entry heap => model input.program base (MpzGhost.withMalloc entry heap).headed)
        ((file.source (table (MatchedApplyClosure calls)) (fun _ => .tagged 0)
          (MatchedApplyClosure calls) gives).closeCallsAt file.globals file.declarations)
        member.function member.declaration member.code

/-- No stored terms are required. The proof constructs the target
memory for each graph before running the emitted function. -/
theorem Verified.runs (v : Verified file member ordinary)
    (statics : file.module.statics = []) (cells : file.module.cells = []) :
    Runs file member ordinary := by
  intro gives base ok other calls codes callbacks
  exact CheckedTable.File.graphRuns
    (v.warm ok (by unfold CheckedTable.File.TypedCells; rw [cells]; exact nofun) (codePointers_codePointerMap _ _ other) callbacks)
    statics cells

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
