/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Run
public import CertiLean.Tactic.Certify.CheckedTable.Runtime
public import CertiLean.Tactic.Certify.CheckedTable.SelectedRun
public import CertiLean.Contract.Counted.Cover

/-!
# Isolating the returning, noninterleaved reference calls

The standard table uses scheduled calls of a counted-reference step. Its entries
cannot be used to assume an action on a persistent cell. Supply the two existing
direct runtime contracts alongside the ordinary runtime. Neither the contracts
nor the original scheduler are changed.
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

open Contract.RefCell

/-- The original contracts, without a scheduler predicated on a counted receiver. -/
def entries := [entry .get, entry .swap]

/-- Add just these two direct calls to the caller's runtime. -/
noncomputable def accessBase (base : MpzGhost → Runtime.Interface) :=
  CheckedTable.withEntries base entries

/-- Every operation provided by the original runtime remains available. -/
theorem runtime {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {externs : Source.Model.Externs} {asked : List Contract.Entry}
    (rt : RouteRuntime program base externs asked) :
    RouteRuntime program (accessBase base) externs asked where
  layers := (CheckedTable.added rt entries).layers
  arrays := (CheckedTable.added rt entries).arrays
  tables := (CheckedTable.added rt entries).tables
  contracts := fun ghost => (rt.contracts ghost).lift _
  silent := rt.silent

variable {a : SourceAddress} {action : Action} {s t : CertiLean.Runtime.State}
  {old : SourceValue}

/-- Swapping the contents of an uncounted reference changes neither its
constructor status nor the count at the receiver. A get may retain a child. -/
theorem keeps (step : Step a action s t old) :
    s.KeepsCounted t ∧ s.KeepsConstructors t := by
  cases step with
  | get _ inc =>
    have h := CertiLean.Runtime.State.TableStep.increment inc
    exact ⟨h.keepsCounted, h.keepsConstructors⟩
  | swap cell _ share =>
    have h := CertiLean.Runtime.ShareRun.tableStep share
    have found := (cell.mark share).found
    exact ⟨h.keepsCounted.trans (.replaceObject found id),
      CertiLean.Runtime.State.keepsConstructors_law.trans h.keepsConstructors
        (.replaceObject found fun ⟨_, _, _, payload⟩ => nomatch cell.payload.symm.trans payload)⟩

/-- Add persistent operations without bypassing the counted and constructor guards. -/
theorem keepsInPlace {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace) :
    (p.withTable table).KeepsInPlace := by
  have extra {name args s t v} (call : table.Call name args s t v) :
      s.KeepsCounted t ∧ s.KeepsConstructors t := by
    obtain ⟨_, _, _, _, _, _, _, _, _, step⟩ := call
    exact keeps step
  exact ⟨{ safe.counted with
      call := fun call => call.elim safe.counted.call (fun h => (extra h).1) },
    { safe.constructors with
      call := fun call => call.elim safe.constructors.call (fun h => (extra h).2) }⟩

/-- All source locals survive the operation. -/
theorem reads (step : Step a action s t old) (x : FVarId) : t.read x = s.read x := by
  cases step with
  | get _ inc => exact CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ inc x
  | swap _ _ share => exact share.keeps.2.1 x

/-- The original ABI erasure gives exactly the visible object arguments. -/
theorem visible {σ α world : SourceValue} :
    presentBy action.op.dropped (action.full a σ α world) = action.args a := by
  cases action <;> rfl

/-- An entry has a real action at its original symbol, with the original types. -/
theorem action_mem (op : Op) : entry op.base ∈ entries := by
  cases op
  · exact .head _
  · exact .tail _ (.head _)

/-- Each successful action refines the original external entry, including every
target choice admitted by that entry at the represented state. -/
theorem entryRefines {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {need : RouteConfig} {code : Name → Value} {strings : Prop} {base : BlockAllocation}
    {op : Op} {args : List SourceValue}
    (framed : ghost.Framed) (survives : need.survives = true)
    (step : table.Step op args s t old) :
    EntryRefines (WithCounts 0 (Along (RouteTie need code strings ghost.headed base))) ids
      (entry op.base) ghost.headed (presentBy (table.dropped op) args) s t old := by
  obtain ⟨a, act, σ, α, world, eq, rfl, run⟩ := step
  change EntryRefines _ _ _ _ (presentBy op.base.dropped _) _ _ _
  rw [eq, visible]
  intro _ _ _ _ relation tied valid related
  exact ⟨_, rfl, route framed survives run relation tied valid related⟩

end CertiLean.Tactic.Certify.PersistentRef
