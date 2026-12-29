/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLeanTest.Certify.Everywhere

/-!
# Calls in an arbitrary runtime

The two files, caller heap and four nested closure applications are the ones in
`Everywhere`. The program and caller can be chosen before the runtime. The C code
returns the boxed empty list, or reaches a call without a required silent outcome.
The completed runtime is used to build a world, never to execute this conclusion.
-/

namespace CertiLeanTest.Certify.Everywhere

open Lean
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws (Clight1FunctionEntry)

/-- A real source execution in the closed world, with the two arguments that are
closures represented by pointers to the objects at addresses 3 and 2. -/
theorem compose_any_runtime (gives : Source.Model.ForeignAnswers) (depth : Nat) :
    ∃ program : CheckedProgram,
      (program.input.Contains ownFile ∧ program.input.Contains otherFile) ∧
        ∃ (initial memory : Memory.State) (allocation : BlockAllocation),
          Global.initialMemory program.input = some initial ∧
            AllocationStateRelation headerIds (fun _ => False) allocation start memory ∧
              ∀ rt : Runtime.Interface,
                let nested := closureRuntime program rt (depth + 5)
                let args : List Concrete.Value := [.pointer (allocation.embedding 3) Offset.zero,
                  .pointer (allocation.embedding 2) Offset.zero, .long (taggedWord 0)]
                let first : ClightSemantics.State (clightModel program nested) :=
                  .calling (.internal composeIn.function) args .stop memory
                (∃ final, ClightSemantics.SilentSteps (clightModel program nested)
                  (Clight1FunctionEntry program nested) first
                  (.returning (.long (taggedWord 0)) .stop final)) ∨
                ReachesStop program rt
                  (rt.Unmet (askedOutcomes program (.tables gives) [] (ghost (.entry initial.nextBlock))))
                  (depth + 5) first := by
  obtain ⟨program, ⟨own, other⟩, starts, codes, ownCodes, otherCodes⟩ := exists_program
  obtain ⟨initial, begun⟩ := id starts
  obtain ⟨allocation, memory, ready, related⟩ := place_start own other ownCodes otherCodes initial
  refine ⟨program, ⟨own, other⟩, initial, memory, allocation, begun, ready.1, fun rt => ?_⟩
  let w := worldFor own other starts gives (RouteRuntime.completed program rt (.tables gives) [])
  have tables : ∀ {f : RouteFunction}, Member f → ∀ {reserved allocation memory},
      f.Tables program reserved allocation memory := by
    intro _ member _ _ _
    cases member <;> exact ⟨fun _ _ => nofun, nofun⟩
  let outside : Nat → SourceCalls := fun _ _ _ _ _ _ => False
  obtain ⟨_, typed, _, _, bound, run, rfl⟩ := compose_run own other starts gives outside depth
  have claim := compose.certified.runs_over_worlds own.upToLocals starts rt
    (fun on => absurd on (no_tables .compose)) (fun _ h => h) extends_own w
    (world_closed own other starts gives) (world_closed own other starts gives .compose)
    (world_named own other starts gives ownCodes otherCodes) ownCodes
    (warm := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => tables .compose) (fun _ _ _ _ _ member => tables member)
    (foreign := outside) (fun _ _ _ _ _ _ => False.elim) (depth + 4)
    (entry := .entry initial.nextBlock) (entryHeap := Heap.empty)
    (start_closures own other starts gives) typed bound run
  rcases claim (fun _ => False) allocation memory _ ready.1 ready.2 (fun _ => False.elim)
      trivial related (.cons (object_cast trivial)
        (.cons (object_cast trivial) (.cons (object_cast trivial) .nil))) with
    ⟨result, final, steps, _, _, _, _, _, value, _⟩ | problem
  · obtain rfl : result = .long (taggedWord 0) := by
      cases value.representation
      rfl
    exact .inl ⟨final, steps⟩
  · exact .inr problem

/-- The member `last` applies no foreign closure. Its source body returns the empty
list, and its generated claim in a containing program needs no callback proof. -/
theorem last_any_runtime {program : CheckedProgram} (own : program.input.Contains ownFile)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {codes : Name → Concrete.Value} (pointers : CodePointers program lastIn.context codes)
    (rt : Runtime.Interface) (entry : BlockAllocation) :
    ∃ bodyState, RouteCallRuns codes need rt .none [] 1 (fun _ _ _ => True) program headerIds
      lastIn.function lastIn.declaration (RouteStrings program) entry Heap.empty [.tagged 0]
      start (.tagged 0) bodyState := by
  let calls : Nat → SourceCalls := fun _ _ _ _ _ _ => False
  obtain ⟨_, typed, _, _, bound, run, rfl⟩ := last_returns (state := start)
    (applied := gradedCalls lastIn.primitives lastIn.globals lastIn.P lastIn.built calls 0)
  refine ⟨_, compose.certified.callee.CertiLeanTest.Certify.Everywhere.last.runs_in
    own.upToLocals starts rt (fun on => absurd on (no_tables .last)) (fun _ h => h)
    extends_own rfl pointers (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨fun _ _ => nofun, nofun⟩) calls 0
    (fun n _ => RouteForeignClosuresAt.none n) typed bound run⟩

/-- Once every requested set has a silent outcome, that call cannot be the failure. -/
theorem completed_not_unmet (rt : Runtime.Interface) (asked : Interface.Outcomes → Prop)
    (external : Clight.ExternalFunction) (args : List Concrete.Value) (memory : Memory.State) :
    ¬ (rt.completed asked).Unmet asked external args memory := by
  rintro ⟨_, required, ⟨_, _, outcome⟩, missing⟩
  exact missing (rt.completed_has required outcome)

/-- This runtime always returns zero, even on an odd scalar word. -/
private def alwaysZero : Runtime.Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall _ _ memory _ value later := value = .int 0 ∧ later = memory

/-- The call returns, but lacks the silent outcome required for a tagged scalar. -/
theorem wrong_scalar (program : CheckedProgram) (entry : BlockAllocation)
    (memory : Memory.State) :
    alwaysZero.externalCall AdaptedHeader.isScalar [.long 1] memory () (.int 0) memory ∧
      alwaysZero.Unmet (askedOutcomes program .none [] (ghost entry))
        AdaptedHeader.isScalar [.long 1] memory := by
  have tagged : (GeneratedRuntime .empty program headerIds).externalCall
      AdaptedHeader.isScalar [.long 1] memory () (.int 1) memory :=
    (DataRuntimeIncludes.dataRuntime _ program headerIds).isScalar.call (.tagged (by decide))
  refine ⟨⟨rfl, rfl⟩, (unmet_askedOutcomes_iff alwaysZero).mpr (.inl ⟨_, _, tagged, ?_⟩)⟩
  intro wrong
  have : (1 : UInt32) = 0 := by injection wrong.1
  exact absurd this (by decide)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms compose_any_runtime last_any_runtime completed_not_unmet wrong_scalar

end CertiLeanTest.Certify.Everywhere
