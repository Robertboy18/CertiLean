/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.File
public import CertiLean.Tactic.Certify.Counted.Index
public import CertiLean.Tactic.Certify.Sharing.Invariant
public import CertiLean.Tactic.Certify.CheckedTable.CallbackSteps

/-!
# Executing every returning visit kind

The Lean wrapper supplies the same four factory methods and outer
applications as in the ordinary route. For a miss on a string or a
non-byte scalar array, the methods must preserve the occupied bytes
needed by later visits. No additional target memory is supplied.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

local notation "projection" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {ordinary : List Contract.Entry} {value : Name → SourceValue}
  {codes : Name → Value} {calls : SourceCalls} {gives : Source.Model.ForeignAnswers}
  {base : MpzGhost → Runtime.Interface}

/-- The full route asks only for the callback code it invokes, at the
exact invariant carried by the sharing implementation. -/
structure Methods (file : CheckedTable.File input) (base : MpzGhost → Runtime.Interface)
    (codes : Name → Value) (calls : SourceCalls) : Prop where
  keeps : CertiLean.Runtime.KeepInPlace calls
  objects : ∀ ⦃name args s t v⦄, calls name args s t v → v.IsObject
  runs : ∀ entry heap,
    CalleesRunWith input.program (base (MpzGhost.withMalloc entry heap).headed) projection
      codes calls [Exact file.need codes (MpzGhost.withMalloc entry heap).headed entry]

/-- A checked absence of all ordinary table symbols rules out their
dispatch in the member and every contained unit. -/
private theorem absent {program : CheckedProgram} {target : Runtime.Interface}
    {ghost : MpzGhost} {need : RouteConfig}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (unused : TableFunctions program [])
    (kind : Source.Model.CallFamily) :
    RouteTable.CallsAt kind need program target ghost gives good := by
  intro unit active ids P primitives ctx caller R closed
  refine TableCallsRefineAt.of_undefined ?_
  intro op id fd named listed
  obtain ⟨table, present⟩ : ∃ table : TableName, kind.symbol op ∈ table.symbols := by
    cases kind with
    | fixed k => exact ⟨.fixed k, List.mem_map_of_mem (k.mem_all op)⟩
    | foreign c => exact ⟨.foreign, List.mem_map_of_mem c.2⟩
  exact not_mem_of_definesAny (unused.absent table rfl) present named
    (active.contains.mem listed (.table (kind.symbol_mem_tableSymbols op) named))

/-- Apply the stronger callback invariant at every C call site and
through each intermediate heap update. -/
theorem Verified.extendedWarm (v : Verified file member ordinary)
    (unused : TableFunctions input.program [])
    (readOnly : file.need.writes = false)
    (ok : RouteRuntime input.program base (.tables gives) ordinary)
    (typed : file.TypedCells value)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (methods : Methods file base codes calls)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    file.WarmRun value (model input.program base (MpzGhost.withMalloc entry heap).headed)
      (file.source (tableFor (ExtendedOp (MatchedApplyClosure calls))) value
        (MatchedApplyClosure calls) gives)
      (Exact file.need codes (MpzGhost.withMalloc entry heap).headed entry)
      member.function member.declaration member.code := by
  have layout := v.layout (ExtendedOp (MatchedApplyClosure calls)) value typed
  have safe := (((Source.Model.routePrims_keepsInPlace (.tables gives) file.smallTags).withWarmCells
    (file.stored value)).withApplyClosure methods.keeps)
  obtain ⟨tables, map⟩ := v.maps gives _ (runtime ok)
  have framed := MpzGhost.withMalloc_framed entry heap
  have layers := (runtime ok).layers (MpzGhost.withMalloc entry heap).headed
  have step := Exact.step (need := file.need) (code := codes) (initial := entry)
    (ids := projection) framed.headed
  have support : file.Supports codes entry heap
      (model input.program base (MpzGhost.withMalloc entry heap).headed)
      gives (Exact file.need codes (MpzGhost.withMalloc entry heap).headed entry) :=
    ⟨step, fun h => h.tied, map.outside rfl,
      map.refines (Exact.arithmetic framed) step.decrement,
      Exact.arithmetic framed, Exact.arrays framed readOnly, absent unused⟩
  have bodies := v.bodies (ExtendedOp (MatchedApplyClosure calls))
    (MatchedApplyClosure calls) value layers
  refine CheckedTable.File.runWith (layers := layers) layout layout.extra layout.fresh
    (keepsFor safe (fun _ _ _ _ _ op => op.keeps safe)) tables support
    (bodies.callees (definitions := input.program.input.definitions) layout ?_)
    (CheckedTable.File.ApplicationsAt.ofCallees step
      (fun enabled _ _ _ held => held.1.closureHeap (by rw [enabled]; exact Bool.or_true _))
      methods.keeps methods.objects (methods.runs entry heap) pointers
      (fun run => applications run))
    (List.mem_map_of_mem (f := Closing.Input.declaration) v.found) ?_ v.lookup
  · intro callee
    refine rulesFor (fun _ _ _ _ => extended_object) (includes _ _ _)
      (exact_simulates framed.headed v.arrays v.scalars v.closures (simulates (Exact.laws framed)
        (Exact.releases framed v.drops)
        (CheckedTable.externalApplications step methods.keeps (methods.runs entry heap))
        (fun _ _ _ held => held.1.others v.tags)
        (fun _ _ _ held => held.1.scalarHeap v.scalars)
        (fun _ _ _ held => (held.1.reads v.arrays).1)
        (fun _ _ _ held => held.1.byteArrays v.bytes)
        (fun _ _ _ held => held.1.byteSpace v.space)
        (fun _ _ _ held => held.1.closureHeap (by rw [v.closures]; exact Bool.or_true _))))
      ?_ input.contains.nodup v.linked (separate layout)
    exact fun _ _ _ _ run => (Invoke.keeps (fun _ _ _ _ _ op => op.keeps safe) run).1.1
  · obtain ⟨callee, same, _⟩ := bodies member v.found
    unfold Closing.Input.code
    rw [← same, callee.value]

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
