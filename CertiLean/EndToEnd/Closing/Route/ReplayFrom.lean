/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Route.RunCells

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Ground statics keep their addresses when source replay computes the
remaining cell values uniformly over starting states and pointer tables. -/
theorem FilledCellRuns.replayFrom {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {declarations : List (Decl .impure)}
    {strings : List (Name × String)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}
    (claim : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers own after)
    (fuel : Nat) (checked : ∀ (value : Name → SourceValue) (state : CertiLean.Runtime.State),
      (CellReplay.run fuel (pointers.map Prod.fst) value state units).isSome = true) :
    EvaluatedCellRuns base program projectionIds declarations strings members pointers units inits
      ownMembers ownPointers own after := by
  obtain ⟨within, memory, address, allocation, objects, initialized, world, runs⟩ := claim
  refine ⟨within, memory, address, allocation, objects, initialized, world, ?_, runs⟩
  obtain ⟨⟨value, final⟩, ran⟩ := Option.isSome_iff_exists.mp
    (checked (fun name => .heap (address name))
      (GroundStatics.initialSourceOf allocation.sourceNext objects))
  obtain ⟨kept, source⟩ := CellReplay.run_sound ran
  exact ⟨value, final, fun _ mem => kept _ (List.mem_map_of_mem mem), source⟩

end CertiLean.EndToEnd
