/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Built.Cells
public import CertiLean.Tactic.Certify.Route.Numbers.Runs

/-! # Caller graphs over a checked numeric initialization -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {need : RouteNeeds} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {base : MpzGhost → Runtime.Interface} {names : List (Name × String)}
  {members ownMembers : List Closing.Input}
  {ownPointers inits : List (Name × Clight.Ident)} {units : List CellUnit}
  {items : List Surface.ExternalItem} {plan : StaticPlan}

/-- Run the same checked numeric initializers and extend their actual
heap by an arbitrary caller graph. Its numbers need not fit in a tag. -/
theorem NumberInit.onGraph {order : InitializerOrder} {after : AfterCells}
    (starts : ∀ post : AfterCells, post.FromTie need program projectionIds cells →
      NumberInit.Runs base program projectionIds items plan names members units order
        inits ownMembers ownPointers cells post)
    (step : (AfterCells.builtMemory need program ownMembers ownPointers cells).Implies after) :
    NumberInit.Runs base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells after := by
  have held := starts _ AfterCells.held_fromTie
  exact ⟨StartupWith.mapFinal step (StartupWith.builtMemory held.1), held.2⟩

end CertiLean.EndToEnd
