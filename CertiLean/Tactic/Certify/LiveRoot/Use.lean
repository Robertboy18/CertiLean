/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Begin

/-!
# Placing the caller's root after a checked startup

Install the root after the ordered stores and before the warm reader.
Both the caller graph and the graph of arguments may use the objects
created during startup. They use the same allocation and code map.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Concrete realization of the caller graph and the imported pointer
after the ordered initializer calls. -/
def InstalledAt (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (key : Name × String) (slot : Block) (after : AfterCells)
    (value : Name → SourceValue) (keep : Block → Prop) (first : BlockAllocation)
    (filled : Memory.State) (s : CertiLean.Runtime.State) (root : SourceAddress) : Prop :=
  ∃ w before installed, first.Extends w ∧ w.digits = first.digits ∧
    Memory.State.PreservesReservedBlocks keep filled before ∧
    before.store .int64 slot 0 (.pointer (w.embedding root) Offset.zero) = some installed ∧
    installed.load .int64 slot 0 = some (.pointer (w.embedding root) Offset.zero) ∧
    HeapHeld need codes (RouteStrings program) keep w s installed ∧
    after (imported value key root) keep w s installed

/-- The reader accepts every persistent root of the incoming graph and
a fresh persistent reference to any value of that graph. -/
def use (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (key : Name × String) (slot : Block) (after : AfterCells) : AfterCells :=
  fun value keep w state filled => ∀ s, Graph codes state s →
    let ready := InstalledAt need codes program key slot after value keep w filled
    (∀ root, s.Persistent (.heap root) → ready s root) ∧
    (∀ v, GraphValue s v →
      let obj := Source.Model.CellKind.ref.object v
      ready ((s.allocate obj).1.replaceObject s.next (obj.withReferences .uncounted)) s.next)

/-- Carry the checked invariant through the caller graph and installation
on the final heap of the ordered calls. -/
theorem runWarmWith {program : CheckedProgram} {key : Name × String} {slot : Block}
    {members own : List Closing.Input}
    {pointers available : List (Name × Clight.Ident)}
    {cells filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {keep : Block → Prop}
    {w : BlockAllocation} {state : CertiLean.Runtime.State} {memory linked : Memory.State}
    {need : RouteNeeds} {codes : Name → Value} {after : AfterCells}
    (place : Placement need) (safe : place.check state = true)
    (reader : (place.atCodes need codes program own pointers cells).Implies after)
    (symbol : (Global.ofProgram program.input).findSymbol (entry key).2 = some slot)
    (inside : keep slot) (writable : linked.validAccess .int64 slot 0 .writable = true)
    (table : coversWarm key pointers available cells = true)
    (objects : Closing.Input.tableObjectsCheck own [entry key] = true)
    (included : own ⊆ members) (seen : cells ⊆ filled)
    (earlier : Closing.TablesWarm members program.input available filled value keep w memory)
    (typed : ∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1)
    (held : HeapHeld need codes (RouteStrings program) keep w state memory) :
    use need codes program key slot after value keep w state (supply memory linked slot) := by
  have prepared := frame (later := supply memory linked slot) held rfl
    (fun b _ away => supply_away _ _ (fun same => away (same.symm ▸ inside)))
  have access := ((supply_here memory linked slot).validAccess _ _ _).symm.trans writable
  have installRoot : ∀ s, Graph codes state s → ∀ root, s.Persistent (.heap root) →
      InstalledAt need codes program key slot after value keep w (supply memory linked slot) s root := by
    intro s graph root live
    obtain ⟨later, before, ext, same, frame, ready, extra⟩ := place.realize safe prepared graph
    have can := ((frame.agrees slot inside).validAccess _ _ _).symm.trans access
    obtain ⟨installed, store, load, now⟩ := install ready inside can live
    have placed := warm symbol inside table objects included seen earlier ext
      (fun b h ne => (supply_away memory linked ne).trans (frame.agrees b h)) now live store load
    exact ⟨later, before, installed, ext, same, frame, store, load, now,
      reader ⟨⟨importedTyped table typed, now, placed⟩, place.store extra ready inside store⟩⟩
  intro s graph
  refine ⟨installRoot s graph, fun _ child => ?_⟩
  obtain ⟨more, live⟩ := graph.uncountedRef child
  exact installRoot _ more _ live

/-- Start at the final heap of the ordered calls. Their pointer words
and flags survive both the caller's heap construction and the new store. -/
theorem runWarm {program : CheckedProgram} {key : Name × String} {slot : Block}
    {members own : List Closing.Input}
    {pointers available : List (Name × Clight.Ident)}
    {cells filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {keep : Block → Prop}
    {w : BlockAllocation} {state : CertiLean.Runtime.State} {memory linked : Memory.State}
    {need : RouteNeeds} {codes : Name → Value} {after : AfterCells}
    (reader : (AfterCells.atCodes need codes program own pointers cells).Implies after)
    (symbol : (Global.ofProgram program.input).findSymbol (entry key).2 = some slot)
    (inside : keep slot) (writable : linked.validAccess .int64 slot 0 .writable = true)
    (table : coversWarm key pointers available cells = true)
    (objects : Closing.Input.tableObjectsCheck own [entry key] = true)
    (included : own ⊆ members) (seen : cells ⊆ filled)
    (earlier : Closing.TablesWarm members program.input available filled value keep w memory)
    (typed : ∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1)
    (held : HeapHeld need codes (RouteStrings program) keep w state memory) :
    use need codes program key slot after value keep w state (supply memory linked slot) :=
  runWarmWith .basic rfl (Placement.basicReader reader) symbol inside writable table objects
    included seen earlier typed held

end CertiLean.EndToEnd.LiveRoot
