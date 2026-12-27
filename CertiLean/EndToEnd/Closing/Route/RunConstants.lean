/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.FilledConstants
public import CertiLean.EndToEnd.Closing.Route.RunCells

/-! # Replay of direct assignments followed by once cells -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Split one checked run at the boundary between the two kinds of initializer.
The same final value table interprets reads on both sides. -/
theorem CellReplay.split {value : Name → SourceValue} {constants cells : List CellUnit}
    {start final : CertiLean.Runtime.State}
    (h : InitializersRun value (constants ++ cells) start final) :
    ∃ middle, InitializersRun value constants start middle ∧
      InitializersRun value cells middle final := by
  induction constants generalizing start with
  | nil => exact ⟨start, .nil, h⟩
  | cons u earlier ih =>
    cases h with
    | cons source mark rest =>
      obtain ⟨middle, head, tail⟩ := ih rest
      exact ⟨middle, .cons source mark head, tail⟩

/-- The direct assignments and once cells have source runs in the very world
from which the reader's Clight initialization theorem starts, at every table of digits. -/
def EvaluatedConstantRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (strings : List (Name × String)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (constants cells : List CellUnit)
    (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  (ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ constants.map CellUnit.pointer ∧
    own ⊆ cells.map (·.cell)) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (address : Name → SourceAddress)
      (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      allocation.digits = digits ∧
      Global.initialMemory program.input = some memory ∧
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      let start := GroundStatics.initialSourceOf allocation.sourceNext objects
      (∃ (value : Name → SourceValue) (middle final : CertiLean.Runtime.State),
        (∀ static ∈ pointers, value static.1 = .heap (address static.1)) ∧
        InitializersRun value constants start middle ∧ InitializersRun value cells middle final) ∧
      ConstantRunsAt base program projectionIds members pointers constants cells inits address
        allocation start memory after

/-- Replay the two phases together so that a once initializer can use the result
of a direct assignment, including through a local helper. -/
theorem FilledConstantRuns.replay {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {declarations : List (Decl .impure)}
    {strings : List (Name × String)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {constants cells : List CellUnit}
    {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}
    (claim : FilledConstantRuns base program projectionIds declarations strings members pointers
      constants cells inits ownMembers ownPointers own after)
    (empty : pointers = []) (fuel : Nat)
    (checked : CellReplay.check fuel (constants ++ cells) = true) :
    EvaluatedConstantRuns base program projectionIds declarations strings members pointers
      constants cells inits ownMembers ownPointers own after := by
  subst pointers
  obtain ⟨within, claim⟩ := claim
  refine ⟨within, fun digits => ?_⟩
  obtain ⟨memory, address, allocation, objects, same, initialized, world, runs⟩ := claim digits
  obtain ⟨value, final, all⟩ := world.replay checked
  obtain ⟨middle, direct, once⟩ := CellReplay.split all
  exact ⟨memory, address, allocation, objects, same, initialized, world,
    ⟨value, middle, final, nofun, direct, once⟩, runs⟩

end CertiLean.EndToEnd
