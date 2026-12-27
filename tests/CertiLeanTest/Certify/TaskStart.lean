/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Axioms
import CertiLeanCertify.Claim

/-!
# The pure task wrappers

Check the actual registrations and graph claims, the priority boundary,
the order of the predecessor and the synchronization restriction in
both the theorem and its report.
-/

set_option certified.callerHeaps true

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Task.spawn

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Task.bind

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Task.map

namespace CertiLeanTest.Certify.TaskStart

open CertiLeanCertify
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Header.Inline.Task
open CertiLean.Runtime (State Value HeapObject)
open CertiLean.Source.Model (ForeignParam)

/-- The graph supplies the entire heap for a spawned closure. -/
example : GraphRefines Start.spawn.step Start.spawn.code Untied :=
  _root_.Task.spawn.certified.refines_graph

/-- Binding takes the task first. -/
example : GraphRefines (Start.link .bind).step (Start.link .bind).code Untied :=
  _root_.Task.bind.certified.refines_graph

/-- Mapping takes the function first. -/
example : GraphRefines (Start.link .map).step (Start.link .map).code Untied :=
  _root_.Task.map.certified.refines_graph

/-- The priority sent to the scheduler distinguishes regular and dedicated
workers and saturates at the reserved limit, including for heap naturals. -/
example : Priority.word _root_.Task.Priority.max = 8 ∧
    Priority.word _root_.Task.Priority.dedicated = 9 ∧
    Priority.word 4294967294 = 4294967294 ∧ Priority.word 4294967295 = 4294967294 ∧
    Priority.word (2 ^ 63 - 1) = 4294967294 ∧ Priority.word (2 ^ 128) = 4294967294 := by
  decide +kernel

/-- Synchronous continuations can be transferred when the predecessor
has no value yet, in the two argument orders. -/
example (s : State) (α β c task p : Value) (pending : ForeignParam.Waits s task) :
    (Start.link .bind).syncAllowed [α, β, task, c, p, Start.Work.flag true] s ∧
    (Start.link .map).syncAllowed [α, β, c, task, p, Start.Work.flag true] s :=
  ⟨.inr pending, .inr pending⟩

/-- A completed predecessor excludes both synchronous calls, even when
another object among the arguments is itself waiting. -/
example (s t : State) (α β c p value r : Value) (a : Nat) (o : HeapObject)
    (found : s.heap a = some o) (finished : o.payload = .task (.finished value)) :
    ¬ (Start.link .bind).step [α, β, .heap a, c, p, Start.Work.flag true] s t r ∧
    ¬ (Start.link .map).step [α, β, c, .heap a, p, Start.Work.flag true] s t r := by
  have done : ¬ ForeignParam.Waits s (.heap a) := by
    rintro ⟨_, _, _, same, present, _, payload, waiting⟩
    cases same
    obtain rfl := Option.some.inj (found.symm.trans present)
    rw [finished] at payload
    cases payload
    exact waiting value rfl
  constructor <;> rintro ⟨allowed, -⟩ <;> exact done (Or.resolve_left allowed nofun)

/-- An asynchronous continuation has no unfinished-predecessor condition. -/
example (s : State) (α β c t p : Value) :
    (Start.link .bind).syncAllowed [α, β, t, c, p, Start.Work.flag false] s ∧
    (Start.link .map).syncAllowed [α, β, c, t, p, Start.Work.flag false] s :=
  ⟨.inl rfl, .inl rfl⟩

-- The row checker rejects a different operation even for identical parameter types.
open Lean Meta in
run_meta do
  for (k, c) in [(Start.spawn, "lean_task_spawn"), (.link .bind, "lean_task_bind"),
      (.link .map, "lean_task_map")] do
    unless k.code.symbol == c && k.code.undefined.isEmpty &&
        k.code.externals == [c ++ "_core", "lean_is_scalar", "lean_dec"] do
      throwError "unexpected C calls from {c}"
  let cases := [(``_root_.Task.spawn, none), (``_root_.Task.bind, some "first"),
    (``_root_.Task.map, some "second")]
  for (name, position) in cases do
    let refines := name ++ `certified ++ `refines
    let claim ← getConstInfo refines
    let step := claim.type.getArg! 0
    for (other, _) in cases do
      unless (← isStepOf step other) == (name == other) do
        throwError "wrong operation for {name} at {other}"
    let some premises := claimPremises (← getEnv) refines | throwError "unclassified {name}"
    for text in ["CountsReady caller", "Task.Start.Shared caller", "TasksHeld caller"] do
      unless premises.any (·.startsWith text) do throwError "missing {text} for {name}"
    let domains ← rowDomains refines name
    for text in ["ForeignCall.Step", "task manager", "SynchronousRelease", "UINT_MAX",
        "ShareRun", "pending", "worker choice"] do
      unless domains.any (·.contains text) do throwError "missing {text} for {name}"
    unless domains.any (·.contains "ForeignParam.Waits") == position.isSome do
      throwError "wrong synchronization restriction for {name}"
    if let some index := position then
      unless domains.any (·.contains (index ++ " C argument")) do
        throwError "wrong predecessor position for {name}"

/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Start.refines Start.follows Start.registered_needs Priority.run Priority.word_value
  _root_.Task.spawn.certified.refines_graph _root_.Task.bind.certified.refines_graph
  _root_.Task.map.certified.refines_graph

end CertiLeanTest.Certify.TaskStart
