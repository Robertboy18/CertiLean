/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.OrderedRuns

/-!
# A checked postcondition on the heap built by the initializers

A reader may need a fact about the precise state reached by initialization.
Check that fact in the same source replay that proves the cells were filled.
This allows the reader to use the fact without asking it of the caller.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- A reader that can use the result of a test on the final source heap. -/
def AfterCells.whenChecked (test : CertiLean.Runtime.State → Bool) (after : AfterCells) : AfterCells :=
  fun value reserved world state memory => test state = true →
    after value reserved world state memory

/-- Replay once and check the resulting heap. Failure to execute the
initializers is a failed check even for an always-true test. -/
noncomputable def CellReplay.checkFinal (test : CertiLean.Runtime.State → Bool)
    (plan : StaticPlan) (items : List Surface.ExternalItem) (names : List (Name × String))
    (fuel : Nat) (units : List CellUnit) : Bool :=
  match run fuel (names.map Prod.fst) (plan.value items names)
      (Cached.ofState plan.replayState) units with
  | none => false
  | some (_, final) => test final.view

/-- There is a successful replay from the actual static plan. All replays
meeting its postcondition establish the reader at every digit table.
The two conclusions share the source predicate and the initialization order. -/
def CheckedStartup (test : CertiLean.Runtime.State → Bool)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  let runs : StartupSource := fun v us start stop =>
    InitializersRun v us start stop ∧ test stop = true
  StartupWith runs InitializerOrder.Called base program ids items plan names members
    units order inits ownMembers ownPointers own after ∧
  ∃ value final,
    (∀ p ∈ (plan.statics items names).pointers,
      value p.1 = .heap ((plan.statics items names).address p.1)) ∧
    runs value units plan.state final

/-- The executed check supplies both the actual run and the heap property.
Use the ordinary simulation of the calls and stores for any such run. -/
theorem CheckedStartup.replay {test : CertiLean.Runtime.State → Bool}
    {base program ids items plan names members units order inits ownMembers ownPointers own after}
    (proof : OrderedRuns base program ids items plan names members units order inits
      ownMembers ownPointers own (AfterCells.whenChecked test after))
    (fuel : Nat) (ok : CellReplay.checkFinal test plan items names fuel units = true) :
    CheckedStartup test base program ids items plan names members units order inits
      ownMembers ownPointers own after := by
  obtain ⟨same, subset, start⟩ := proof
  refine ⟨⟨same, subset, fun digits => ?_⟩, ?_⟩
  · obtain ⟨memory, first, eq, init, use⟩ := start digits
    refine ⟨memory, first, eq, init, ?_⟩
    intro _ value final placed h
    obtain ⟨world, last, kept, called, ready, warm, next⟩ := use value final placed h.1
    exact ⟨world, last, kept, called, ready, warm, next h.2⟩
  · rw [CellReplay.checkFinal, StaticPlan.replayState_eq] at ok
    split at ok
    · contradiction
    next value final run =>
      obtain ⟨kept, executed⟩ := CellReplay.run_sound run
      refine ⟨value, _, ?_, executed, ok⟩
      intro p mem
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
      exact kept entry.1 (List.mem_map_of_mem inside)

/-- Obtain a source execution, the Clight calls at the requested digit
table and the resulting reader. Neither a heap bound nor a termination
hypothesis is required from the caller. -/
theorem CheckedStartup.reader {test base program ids items plan names members units
    order inits ownMembers ownPointers own after}
    (proof : CheckedStartup test base program ids items plan names members units order
      inits ownMembers ownPointers own after) (digits : DigitTable) :
    let statics := plan.statics items names
    let reserved := constantReserved program.input statics.pointers statics.address
      order.assignments order.cells
    ∃ value final memory, ∃ first world : BlockAllocation, ∃ last,
      InitializersRun value units plan.state final ∧ test final = true ∧
      first.digits = digits ∧ world.digits = digits ∧
      plan.Start program.input items noCode reserved first plan.state memory ∧
      InitializerOrder.Called program (base (MpzGhost.withMalloc first plan.state.heap).headed)
        inits value order memory last ∧
      after value reserved world final last := by
  obtain ⟨⟨_, _, start⟩, value, final, placed, ran⟩ := proof
  obtain ⟨memory, first, initEq, init, steps⟩ := start digits
  obtain ⟨world, last, eq, called, _, _, ready⟩ := steps value final placed ran
  exact ⟨value, final, memory, first, world, last, ran.1, ran.2, initEq, eq, init, called, ready⟩

end CertiLean.EndToEnd
