/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Ready
public import CertiLean.Tactic.Certify.CheckedTable.Arithmetic
public import CertiLean.Tactic.Certify.CheckedTable.Check

/-!
# From the checked reader file to its actual C member

Carry the representation of the mutable slots through every arithmetic
helper. There are no closure applications. All additional source operations
are checked explicitly at their own let declarations.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

open CheckedTable

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {asked : List Contract.Entry}

/-- Program facts checked once for all entry worlds and all initialized cells. -/
structure Verified (file : CheckedTable.File input) (member : Closing.Input)
    (asked : List Contract.Entry) : Prop where
  inline : input.inlineClosure = true
  noTag : file.tag = none
  survives : file.need.survives = true
  noApps : file.need.closures = false
  layout : ∀ value, file.TypedCells value → file.Layout disjoint value
  bodies : ∀ value {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.SelectedBodies table (bindings input.program) value
      (Source.Model.primsAt file.smallTags).applyClosure inline layers keep
  defined : TablesDefined file.need input.program file.excluded
  maps : ∀ gives (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) asked →
      HeaderFunctions true input.program base
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
  found : member ∈ file.members
  lookup : file.functions member.declaration.name = some member.function

/-- A registered value is read from precisely the caller's table of initialized globals. -/
theorem stored {name : Name} {args s t v}
    (layout : file.Layout disjoint value)
    (found : file.stored value name = some (value name))
    (called : (source file value).call name args s t v) :
    t = s ∧ v = value name := by
  rcases called with ordinary | ⟨op, eq, _⟩
  · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
      (primitives := Source.Model.primsAt file.smallTags) found ordinary
  · cases eq
    cases found.symm.trans (layout.unstored _ (listed op))

/-- Use the reader's actual body and closed calls. The same source and target
slots survive the helper calls before the exchange. -/
theorem Verified.runs (v : Verified file member asked)
    (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface)
    (rt : RouteRuntime input.program base (.tables gives) asked)
    (codes : Name → Value) (value : Name → SourceValue) (typed : file.TypedCells value) :
    Runs file value codes (accessBase base) member.function member.declaration member.code := by
  intro entry heap args s bound result final params boundArgs execution
  have map := v.maps gives _ (runtime rt)
  have layout := v.layout value typed
  have framed := MpzGhost.withMalloc_framed entry heap
  have layers := (runtime rt).layers (MpzGhost.withMalloc entry heap).headed
  have checked := v.bodies value layers
  have body : member.declaration.value = .code member.code := by
    obtain ⟨callee, same, _⟩ := checked member v.found
    unfold Closing.Input.code
    rw [← same, callee.value]
  have safe : (source file value).KeepsInPlace := keepsInPlace
    ((Source.Model.routePrims_keepsInPlace .none file.smallTags).withWarmCells _)
  have undeclared := layout.undeclared_of_targets (by
    intro m member
    obtain ⟨_, _, _, mapped, _⟩ := checked m member
    exact ⟨_, mapped⟩)
  have keeps : KeepsRouteStep file.need.scalars
      Program.GeneratedMainInlineHeader.identifiers.projection codes
      (Along (file.tie codes entry heap)) := Along.keeps (RouteTie.step framed.headed)
  have members := ready (base := entry) (codes := codes) (gives := gives) layout v.noTag v.survives
    checked (map.outside rfl) framed v.defined ((CheckedTable.added rt entries).contracts _)
  refine BodyFrame.moduleCallRunWithTables false Source.Model.prims.call
    (fun _ _ _ _ _ step => Source.Model.Prim.mem_primNames step)
    (fun n d => directEntry n d = true) (@directEntry_wide)
    (gives := gives) (certified := input.programCertificate) (checked := file.checked)
    (primitives := source file value) (globals := file.globals)
    (calls := (source file value).call) keeps
    (fun on _ _ _ held => held.1.releasedTie on) (fun _ _ _ _ held => held.1.mpzHeaders)
    (fun on _ _ _ held => held.1.others on) (fun on _ _ _ held => held.1.scalarHeap on) rfl
    (fun _ found _ other same => Source.eq_of_mem_of_name_eq layout.names found other same)
    value (Closing.tablesWarm_transport _ _ _ _ _) (Closing.tablesWarm_mono _ _ _ _ _)
    layout.typed (fun _ _ _ warm => warm.2) (joins := joinsOf)
    members (fun on => nomatch v.noApps.symm.trans on)
    (joinEntries.ready layout.entries layout.recorded)
    layout.inPlace layout.ordinary undeclared
    (fun _ _ _ _ _ => id) (safe.withPartialApply _)
    (fun _ _ _ _ _ _ found called =>
      layout.mapped_prim_of_extra (choice.extra layout (map.outside rfl))
        (Source.Model.primsAt file.smallTags).applyClosure _ _ found _ _ _ _ called)
    (fun _ _ _ _ _ _ _ => id)
    (map.refines (Along.tableKeeps (RouteTie.tableKeeps framed)) keeps.decrement)
    (fun _ closed _ _ _ => TablesRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
    (fun _ found _ _ _ _ called => stored layout (Closing.tablesStored_of_static found) called)
    (fun _ found _ _ _ _ called => stored layout (Closing.tablesStored_of_cell found) called)
    (List.mem_map_of_mem (f := Closing.Input.declaration) v.found) body v.lookup
    args s bound result final params boundArgs execution

end CertiLean.Tactic.Certify.PersistentRef
