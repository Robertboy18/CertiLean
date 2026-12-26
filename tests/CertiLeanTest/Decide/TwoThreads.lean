/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Two goals of `certified_decide` at the same time

Lean elaborates the theorems of a file on several threads, so two calls of `certified_decide` can run
at the same time in one process. Each call keeps the kernel's check of its evaluation for itself
(`Tactic.Certify.reusingChecks`).

`together p and q` proves both propositions by `certified_decide`, each on a thread of its own, and
neither call starts before the other thread runs. The kernel checks each proof in the environment of
its thread. The message says whether the threads were two, and for each call whether it came back to
its own check of the evaluation (the trace of `Tactic.Certify.checkOnce`). The two theorems after it
are proved as in any other file.
-/

namespace CertiLean.Tactic.DecideTests.TwoThreads

open Lean Elab Command Term

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- The sum of a list. The decision rejects a closed goal about it, and the replay of the C code, which
comes back to the same evaluation, proves it. -/
@[noinline] def total (l : List Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => x + total xs

/-- Prove `p` and `q` by `certified_decide` at the same time (see the module docstring). -/
elab "together " p:term " and " q:term : command => liftTermElabM do
  let started ← IO.mkRef 0
  let prove (p : Term) : TermElabM (UInt64 × String) := do
    started.modify (· + 1)
    while (← started.get) < 2 do IO.sleep 1
    let type ← elabType p
    synthesizeSyntheticMVarsNoPostponing
    let proof ← withOptions (·.setBool `trace.CertiLean.kernel true) do
      let proof ← elabTermEnsuringType (← `(by certified_decide)) type
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    withOptions (Elab.async.set · false) <| addDecl <| .thmDecl {
      name := `proved, levelParams := [], type := ← instantiateMVars type, value := proof }
    let traces ← (← getTraceState).traces.toList.mapM (·.msg.toString)
    let kept := traces.any fun text => (text.splitOn "is the check made from").length > 1
    return (← IO.getTID, if kept then "its own check again" else "one check")
  let start (p : Term) : TermElabM (Task (Except IO.Error ((UInt64 × String) × Core.State))) := do
    let run : CoreM (UInt64 × String) := (prove p).run'.run'
    IO.asTask (prio := .dedicated) <| run.toIO (← readThe Core.Context) (← getThe Core.State)
  let (first, second) := (← start p, ← start q)
  let ((one, here), _) ← IO.ofExcept first.get
  let ((two, there), _) ← IO.ofExcept second.get
  logInfo m!"{if one == two then "one thread" else "two threads"}: {here}, {there}"

/-- info: two threads: its own check again, its own check again -/
#guard_msgs in
together total [1, 2] = 3 and total [4, 5] = 9

theorem total_one : total [6] = 6 := by certified_decide

theorem total_nil : total [] = 0 := by certified_decide

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms total_one total_nil

end CertiLean.Tactic.DecideTests.TwoThreads
