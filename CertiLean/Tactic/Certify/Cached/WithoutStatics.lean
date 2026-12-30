/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Cached.Claim

/-! # Reading cells initialized without static pointers

A file can initialize some globals directly and others through once cells.
When it installs no ground pointers, the source heap of its certified
initializer run starts empty. Use the same ordered replay and decoder as
for a nonempty plan, retaining the intermediate heap at the boundary.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- A plan with no installed objects. All allocations come from the units. -/
def Replay.withoutStatics (units : List CellUnit) (fuel : Nat) : Replay :=
  ⟨{ positions := [], table := [] }, [], [], units, fuel⟩

variable {input : Closing.Input} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
  {strings : List (Name × String)} {members : List Closing.Input}
  {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
  {ownPointers : List (Name × Clight.Ident)} {after : AfterCells}

/-- A run containing just once initializers supplies the replay bounds
for every certified publication of the selected cell. -/
theorem Linked.withoutStatics (units : List CellUnit) (fuel : Nat) (r : input.ObjectColdRead)
    (executed : EvaluatedCellRuns base program ids decls strings members [] units
      inits ownMembers ownPointers [(r.name, r.declaration.type, r.slot, r.cell)] after) :
    Linked (Replay.withoutStatics units fuel) r := by
  refine ⟨executed.1.2.2 List.mem_cons_self, ?_⟩
  intro value final _ runs
  obtain ⟨_, _, _, _, _, _, world, _, init⟩ := executed.2 .witness
  rw [world.sourceNext_eq_zero] at init
  obtain ⟨_, _, _, _, ready, _⟩ := init value final nofun runs
  exact (ready noCode).1.sourceWellFormed.heapBelowNext

/-- Direct assignments followed by once cells preserve the bound from the empty heap. -/
theorem Replay.Bounded.assigned (constants cells : List CellUnit) (fuel : Nat)
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (executed : EvaluatedConstantRuns base program ids decls strings members [] constants cells
      inits ownMembers ownPointers own after) :
    (Replay.withoutStatics (constants ++ cells) fuel).Bounded := by
  intro value final _ runs
  obtain ⟨mid, first, second⟩ := CellReplay.split (constants := constants) (cells := cells) runs
  obtain ⟨_, _, _, _, _, _, world, _, init⟩ := executed.2 .witness
  rw [world.sourceNext_eq_zero] at init
  obtain ⟨_, _, _, _, _, _, ready, _⟩ := init value mid final nofun first second
  exact (ready noCode).1.sourceWellFormed.heapBelowNext

/-- Direct assignments may supply values to later once initializers.
Both executions use the same checked table of source values. -/
theorem Linked.assigned (constants cells : List CellUnit) (fuel : Nat) (r : input.ObjectColdRead)
    (executed : EvaluatedConstantRuns base program ids decls strings members [] constants cells
      inits ownMembers ownPointers [(r.name, r.declaration.type, r.slot, r.cell)] after) :
    Linked (Replay.withoutStatics (constants ++ cells) fuel) r := by
  constructor
  · change _ ∈ (constants ++ cells).map CellUnit.cell
    rw [List.map_append]
    exact List.mem_append_right _ (executed.1.2.2 List.mem_cons_self)
  exact Replay.Bounded.assigned constants cells fuel executed

end CertiLean.EndToEnd.Cached
