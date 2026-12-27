/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.OneResult
public import CertiLean.Tactic.Certify.Route.Decimal

/-! # Decimal initialization in the runtime with one chosen outcome per contract -/

@[expose] public section

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The chosen runtime serves decimal initialization for every program. -/
theorem chosenBase_decimal (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.IncludesOf [Contract.cstrToNatEntry] (chosenBase program ghost) ghost := by
  have runtime := RouteRuntime.chosen program (externs := .none) rfl
    (asked := Closing.initializerContracts) Closing.initializerContracts_subset
  exact runtime.part (by
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_cons_self) ghost

/-- Uniform concrete projection with no external hypothesis about the decimal contract. -/
theorem AfterCells.FromTie.chosenDecimalStarts {after : AfterCells} {need : RouteConfig}
    {input : Closing.Input}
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
      DecimalReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        ((chosenBase input.program) (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    DecimalStarts (chosenBase input.program) input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own after :=
  runs.decimalStarts sound free reads table objectsChecked sequence checked disjoint defined
    distinctNames apart all ready within (chosenBase_decimal input.program)

end CertiLean.EndToEnd
