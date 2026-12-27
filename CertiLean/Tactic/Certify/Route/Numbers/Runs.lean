/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Numbers.First

/-! # Closing a reader over a sequence of numeric and ordinary initializers

A checked replay supplies a source execution from the static plan. The
Clight theorem holds for every such execution. It starts at the actual
initialized global bytes and recovers every value the reader needs.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- An existentially witnessed source run, and agreement of every such
run with the generated initializers and the reader from the resulting heap. -/
def Runs (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  StartupWith Run InitializerOrder.Called base program ids items plan names members units order inits
    ownMembers ownPointers own after ∧
  ∃ (value : Name → SourceValue) (final : CertiLean.Runtime.State),
    (∀ p ∈ (plan.statics items names).pointers,
      value p.1 = .heap ((plan.statics items names).address p.1)) ∧
    Run value units plan.state final

/-- Discharge the initialization premise by checking a replay from the
plan and proving the calls and stores in the same dependency order. The
conversions of tagged numbers use the contracts of the registry (`layer`),
and those of big numbers and a first decimal constant the contracts `used`
(`meets`). -/
theorem checked {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (free : plan.closureFree = true)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (checked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      let g := MpzGhost.withMalloc entry heap
      Prepared (WithCounts 0 (RouteTie need noCode (RouteStrings input.program) g.headed entry))
        input.program (base g.headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own)
    (data : ∀ ghost, DataRuntimeIncludes (base ghost) input.program projectionIds)
    (layer : ∀ ghost, ContractLayer.Includes (base ghost) ghost)
    (fuel : Nat)
    (replay : check plan input.programCertificate.surfaceUnit.items names fuel units = true)
    (meets : ∀ ghost, ContractLayer.IncludesOf (used order) (base ghost) ghost) :
    Runs base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own after := by
  refine ⟨runs.startupWith (calls := InitializerOrder.Called)
    sound free reads table objectsChecked sequence checked
    disjoint defined distinctNames apart all (fun _ _ _ _ called => called) ?_ within,
    check_sound replay⟩
  intro w reserved m value final init globals source
  letI := MpzGhost.mallocHeaded_route w plan.state.heap
  exact (ready w plan.state.heap).launch (MpzGhost.withMalloc_framed _ _) all
    (data _) (layer _) (meets _) init globals source

end CertiLean.EndToEnd.NumberInit
