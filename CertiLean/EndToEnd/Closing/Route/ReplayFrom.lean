/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.RunCells

/-!
# Replaying filled cells

A replay of ground static initializers supplies the cell runs required by a reader.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {declarations : List (Decl .impure)}
    {strings : List (Name × String)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}

/-- Every occupied address in the initial world occurs in the static
pointer table. Replaying once for each possible heap frontier therefore
covers the actual one even if several pointers alias the same object.
Object contents and the table of results remain arbitrary. -/
theorem FilledCellRuns.replayGround
    (claim : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers own after)
    (fuel : Nat) (checked : ∀ (value : Name → SourceValue)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      (List.range (pointers.length + 1)).all (fun next =>
        (CellReplay.run fuel (pointers.map Prod.fst) value
          (GroundStatics.initialSourceOf next objects) units).isSome) = true) :
    EvaluatedCellRuns base program projectionIds declarations strings members pointers units inits
      ownMembers ownPointers own after := by
  obtain ⟨within, claim⟩ := claim
  refine ⟨within, fun digits => ?_⟩
  obtain ⟨memory, address, allocation, objects, same, initialized, world, runs⟩ := claim digits
  refine ⟨memory, address, allocation, objects, same, initialized, world, ?_, runs⟩
  have covered : List.range allocation.sourceNext ⊆
      pointers.map (fun entry => address entry.1) := by
    intro a mem
    obtain ⟨entry, inside, atA⟩ := world.2.2.2.2.2.2 a (List.mem_range.mp mem)
    exact List.mem_map.mpr ⟨entry, inside, atA⟩
  have bound := List.nodup_range.length_le_of_subset covered
  rw [List.length_range, List.length_map] at bound
  obtain ⟨⟨value, final⟩, ran⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp (checked (fun name => .heap (address name)) objects)
      allocation.sourceNext (List.mem_range.mpr (Nat.lt_succ_of_le bound)))
  obtain ⟨kept, source⟩ := CellReplay.run_sound ran
  exact ⟨value, final, fun _ mem => kept _ (List.mem_map_of_mem mem), source⟩

/-- Ground statics keep their addresses when source replay computes the
remaining cell values uniformly over starting states and pointer tables. -/
theorem FilledCellRuns.replayFrom
    (claim : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers own after)
    (fuel : Nat) (checked : ∀ (value : Name → SourceValue) (state : CertiLean.Runtime.State),
      (CellReplay.run fuel (pointers.map Prod.fst) value state units).isSome = true) :
    EvaluatedCellRuns base program projectionIds declarations strings members pointers units inits
      ownMembers ownPointers own after := by
  apply claim.replayGround fuel
  exact fun value _ => List.all_eq_true.mpr fun _ _ => checked value _

end CertiLean.EndToEnd
