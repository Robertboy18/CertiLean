/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellState
public import CertiLean.EndToEnd.Closing.Route.RunConstants
public import CertiLean.EndToEnd.Closing.Static.Filled

/-! # Replay at the concrete source state of a checked static plan -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Check a sequence starting with exactly the objects and addresses from the plan. -/
noncomputable def CellReplay.fromPlan (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit) : Bool :=
  (run fuel (names.map Prod.fst) (plan.value items names) (Cached.ofState plan.replayState) units).isSome

/-- When a simpler ground certificate is available, switch to a plan only after
checking both the plan's extra obligations and the execution it enables. -/
noncomputable def CellReplay.acceptPlan (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit) : Bool :=
  plan.closureFree && plan.check items && plan.readsCheck items names &&
    plan.apartCheck items names (units.map CellUnit.cell) && fromPlan plan items names fuel units

/-- The values of all static pointers agree with the checked plan. -/
def StaticPlan.Ran (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (units : List CellUnit) : Prop :=
  ∃ (value : Name → SourceValue) (final : CertiLean.Runtime.State),
    (∀ p ∈ (plan.statics items names).pointers,
      value p.1 = .heap ((plan.statics items names).address p.1)) ∧
    InitializersRun value units plan.state final

/-- Reading a static pointer before and after replay gives the same address. -/
theorem CellReplay.fromPlan_sound {plan : StaticPlan} {items : List Surface.ExternalItem}
    {names : List (Name × String)} {fuel : Nat} {units : List CellUnit}
    (checked : CellReplay.fromPlan plan items names fuel units = true) :
    plan.Ran items names units := by
  rw [CellReplay.fromPlan, StaticPlan.replayState_eq] at checked
  obtain ⟨⟨value, final⟩, ran⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨kept, runs⟩ := CellReplay.run_sound ran
  refine ⟨value, _, ?_, runs⟩
  intro p mem
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
  exact kept entry.1 (List.mem_map_of_mem inside)

/-- The source state of a plan is independent of its block allocation. The source
witness therefore applies to the very world supplied by the Clight claim. -/
def EvaluatedStaticRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (projectionIds : ProjectionHeaderClight.Identifiers)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  StaticFilledRuns base program items projectionIds plan names members units inits ownMembers
    ownPointers own after ∧
    plan.Ran items names units

/-- Replay from the installed statics supplies the source run. -/
theorem StaticFilledRuns.replay {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {items : List Surface.ExternalItem} {projectionIds : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)} {members : List Closing.Input}
    {units : List CellUnit} {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}
    (claim : StaticFilledRuns base program items projectionIds plan names members units inits
      ownMembers ownPointers own after)
    (fuel : Nat) (checked : CellReplay.fromPlan plan items names fuel units = true) :
    EvaluatedStaticRuns base program items projectionIds plan names members units inits
      ownMembers ownPointers own after :=
  ⟨claim, CellReplay.fromPlan_sound checked⟩

/-- A single source run covers the ordered concatenation of both initializer tables.
`CellReplay.split` yields the two runs needed by `ConstantRunsAt`. -/
def EvaluatedStaticConstantRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (constants cells : List CellUnit) (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  StaticConstantRuns base program projectionIds items plan names members constants cells inits ownMembers
    ownPointers own after ∧
    plan.Ran items names (constants ++ cells)

/-- Replay direct assignments before the once cells, sharing the static plan. -/
theorem StaticConstantRuns.replay {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {items : List Surface.ExternalItem} {projectionIds : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)} {members : List Closing.Input}
    {constants cells : List CellUnit} {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}
    (claim : StaticConstantRuns base program projectionIds items plan names members constants cells inits
      ownMembers ownPointers own after)
    (fuel : Nat) (checked : CellReplay.fromPlan plan items names fuel (constants ++ cells) = true) :
    EvaluatedStaticConstantRuns base program projectionIds items plan names members constants cells inits
      ownMembers ownPointers own after :=
  ⟨claim, CellReplay.fromPlan_sound checked⟩

end CertiLean.EndToEnd
