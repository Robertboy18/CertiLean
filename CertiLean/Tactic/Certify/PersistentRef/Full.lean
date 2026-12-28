/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Coverage
public import CertiLean.Tactic.Certify.CheckedTable.Check
public import CertiLean.Tactic.Certify.CheckedTable.Arithmetic
public import CertiLean.Tactic.Certify.CheckedTable.Applications

/-! # Full counted files with scheduled reference access

Retain the ordinary source tables, answer relation, code map and all
calls of the recorded file. The only new source steps are scheduled
operations on persistent references. No access assumes a successful
earlier read or makes a choice of scheduler.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef.Scheduled

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef
open CertiLean.Source.Model (ForeignAnswers)
open CheckedTable

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {apply : Application}
  {gives : ForeignAnswers} {codes : Name → Value} {asked : List Contract.Entry}
  {rt : MpzGhost → Runtime.Interface} {initial : BlockAllocation}
  {heap : CertiLean.Runtime.Heap}

/-- The member and layout are the ones actually used in the graph.
All body witnesses work at every application relation and scheduler. -/
structure Valid (file : CheckedTable.File input) (asked : List Contract.Entry) : Prop where
  inline : input.inlineClosure = true
  noTag : file.tag = none
  survives : file.need.survives = true
  noBytes : file.need.byteWrites = false
  absent : definesAny (AtBlocks.Preserved.unusedSymbols AtBlocks.Preserved.omitted) input.program = false
  layout : ∀ value, file.TypedCells value → file.Layout disjoint value
  bodies : ∀ gives value apply {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.SelectedBodies (family gives) (familyBindings input.program) value apply inline layers keep
  defined : TablesDefined file.need input.program file.excluded
  maps : ∀ gives (rt : MpzGhost → Runtime.Interface),
    RouteRuntime input.program rt (.tables gives) asked →
      ExternsUnit gives file.need rt input file.members file.excluded ∧
      HeaderFunctions true input.program rt
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
  found : input ∈ file.members
  lookup : file.functions input.declaration.name = some input.function

/-- The complete source with the supplied callback relation. Calls into
the original tables remain available without any change of parameters. -/
noncomputable def source (file : CheckedTable.File input) (gives : ForeignAnswers)
    (value : Name → SourceValue) (apply : Application) :=
  file.source (scheduled gives) value apply gives

/-- Adding either form of access preserves the guarded fields of the
source heap, including through all the scheduler's changes. -/
theorem keepsSource {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace) :
    (p.withTable (scheduled gives)).KeepsInPlace := by
  have extra {name vs s t v} (h : (scheduled gives).Call name vs s t v) :
      s.KeepsCounted t ∧ s.KeepsConstructors t := by
    obtain ⟨_, _, step⟩ := h
    exact (frame step).1.2
  exact ⟨{ safe.counted with
      call := fun h => h.elim safe.counted.call (fun a => (extra a).1) },
    { safe.constructors with
      call := fun h => h.elim safe.constructors.call (fun a => (extra a).2) }⟩

/-- Run the verified file from any caller heap preserving the registered
slots. The ABI, counters and emitted target code are those of the input. -/
theorem Valid.runMember (valid : Valid file asked)
    {decl : Decl .impure} {fn : Clight.Function} {code : Code .impure}
    (member : decl ∈ file.declarations)
    (isCode : decl.value = .code code)
    (lookup : file.functions decl.name = some fn)
    (typed : file.TypedCells value)
    (ready : RouteRuntime input.program rt (.tables gives) asked)
    (contracts : ContractLayer.IncludesOf (entries gives)
      (rt (MpzGhost.withMalloc initial heap).headed) (MpzGhost.withMalloc initial heap).headed)
    (safe : (source file gives value apply).KeepsInPlace)
    (apps : file.ApplicationsAt value (rt (MpzGhost.withMalloc initial heap).headed)
      apply codes (Along (file.tie codes initial heap))) :
    file.WarmRun value (rt (MpzGhost.withMalloc initial heap).headed)
      (source file gives value apply) (Along (file.tie codes initial heap))
        fn decl code := by
  obtain ⟨tables, map⟩ := valid.maps gives rt ready
  have layout := valid.layout value typed
  have layers := ready.layers (MpzGhost.withMalloc initial heap).headed
  have body := valid.bodies gives value apply layers
  have framed := MpzGhost.withMalloc_framed initial heap
  have rules := provides (initial := initial) (codes := codes) (apply := apply) framed
    layout valid.survives valid.defined (ready.tables rfl _) contracts
  have support : file.Supports codes initial heap (rt (MpzGhost.withMalloc initial heap).headed)
      gives (Along (file.tie codes initial heap)) := by
    refine ⟨preserved.step framed.headed, fun h => h.1, map.outside rfl, ?_,
      preserved.tableKeeps framed, preserved.arrays framed,
      preserved.tables framed valid.survives (fun _ x => x) valid.absent⟩
    exact map.refines (preserved.tableKeeps framed)
      (preserved.step (ids := Program.GeneratedMainInlineHeader.identifiers.projection)
        framed.headed).decrement
  have same : source file gives value apply = file.source (family gives) value apply gives :=
    (family_source layout).symm
  rw [same] at safe ⊢
  exact File.runWith (layers := layers) layout
    (selection.extra layout support.outside) (selection.fresh layout) safe tables support
    (body.ready selection layout valid.noTag support.outside rules) apps member isCode lookup

/-- Every checked member really has the body used by the file theorem. -/
theorem Valid.code (valid : Valid file asked)
    (ready : RouteRuntime input.program rt (.tables gives) asked)
    (value : Name → SourceValue) (ghost : MpzGhost) :
    input.declaration.value = .code input.code := by
  obtain ⟨callee, same, _⟩ := valid.bodies gives value (Source.Model.primsAt file.smallTags).applyClosure
    (ready.layers ghost) input valid.found
  unfold Closing.Input.code
  rw [← same, callee.value]

end CertiLean.Tactic.Certify.PersistentRef.Scheduled
