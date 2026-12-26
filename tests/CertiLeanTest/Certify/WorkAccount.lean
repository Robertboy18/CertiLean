/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Work

/-!
# The account of all work for one function

With `--timings`, certify says of each function where all of its time and heartbeats went (`Work`).
A moment belongs to one decision (`Ledger.decide`) or to one part outside the decisions
(`Ledger.enter`), so the sum is what was spent between the start and the end of the account.

The heartbeats here are given by hand, in millions, so that those of the test itself do not show.
-/

namespace CertiLeanTest.Certify.WorkAccount

open Lean CertiLeanCertify CertiLean.Tactic.Certify
open CertiLean.EndToEnd (allHeartbeats)

/-- Spends `n` million heartbeats. -/
def spend (n : Nat) : BaseIO Unit := IO.addHeartbeats (n * 1000000)

/-- A decision that spends `n` million heartbeats and certifies with the theorem `refines`. Its
steps account for one of them. -/
def certifies (n : Nat) (refines : Name) : IO (Verdict × Unit) := do
  spend n
  let step : StepCost :=
    { step := "refines", milliseconds := 0, heartbeats := 1000, kernel := {}, size := 0 }
  return (.certified {
    fragment := "counted", refines, returns? := none, axioms := #[], kernelHeartbeats := #[]
    costs := #[step] }, ())

/-- A decision that spends `n` million heartbeats and rejects. -/
def rejects (n : Nat) (passes : Array PassRejection := #[]) : IO (Verdict × Unit) := do
  spend n
  return (.rejected { phase := "S", reason := "no", passes }, ())

/-- What the account says: the decisions, the parts and the sum, in millions of heartbeats. -/
def shown (work : Work) : MessageData :=
  let decisions := work.decisions.toList.map fun decided =>
    let result := match decided.result with
      | .ok name => s!"{name}"
      | .error phase => s!"phase {phase}"
    s!"{decided.kind}: {decided.spent.heartbeats / 1000000}, {result}" ++
      (if decided.timedOut then ", a limit" else "") ++ (if decided.kept then ", kept" else "") ++
      (decided.dropped?.map (", dropped: " ++ ·)).getD ""
  let parts := work.parts.toList.map fun (part, spent) => s!"{part}: {spent.heartbeats / 1000000}"
  m!"{"\n".intercalate (decisions ++ parts)}\nall: {work.total.heartbeats / 1000000}"

-- Every moment is charged once: a part that comes back is one entry, the work after a decision
-- belongs to the part before it, and a decision that ends with an error counts too.
/--
info: first: 3, f.refines, kept
linked retry: 4, g.refines, dropped: one premise more
linked reader: 7, phase X (runtime exception)
callees: 1
choice: 9
comparison: 5
claims: 8
all: 37
-/
#guard_msgs in
run_meta
  let work ← Ledger.start "callees"
  spend 1
  work.enter "choice"
  spend 2
  discard <| work.decide "first" (certifies 3 `f.refines)
  work.keep
  spend 1
  discard <| work.decide "linked retry" (certifies 4 `g.refines)
  work.enter "comparison"
  spend 5
  work.drop "one premise more"
  work.enter "choice"
  spend 6
  try
    discard <| work.decide (α := Unit) "linked reader" do
      spend 7
      throw <| IO.userError "an error"
  catch _ => pure ()
  work.enter "claims"
  spend 8
  logInfo (shown (← work.finish))

-- A kept decision takes the place of the one before, unless the verdict still has claims of that
-- one. A limit that stopped the decision or one of its passes is marked.
/--
info: first: 1, phase S, a limit
last passes: 1, f.refines, kept
linked last passes: 1, g.refines, kept
choice: 0
all: 3
---
info: first: 1, f.refines
linked retry: 1, g.refines, kept
choice: 0
all: 2
-/
#guard_msgs in
run_meta
  let work ← Ledger.start "choice"
  let stopped := { pass := "counted", phase := "G", reason := "a limit", timedOut := true }
  discard <| work.decide "first" (rejects 1 #[stopped])
  discard <| work.decide "last passes" (certifies 1 `f.refines)
  work.keep
  discard <| work.decide "linked last passes" (certifies 1 `g.refines)
  work.keep (beside := true)
  logInfo (shown (← work.finish))
  let work ← Ledger.start "choice"
  discard <| work.decide "first" (certifies 1 `f.refines)
  work.keep
  discard <| work.decide "linked retry" (certifies 1 `g.refines)
  work.keep
  logInfo (shown (← work.finish))

-- The steps on an account of their own, which no limit of the decision counts, are in the account.
/-- info: (2, 8, 6) -/
#guard_msgs in
#eval show Elab.Term.TermElabM _ from do
  let (before, all) := (← Spent.now, ← allHeartbeats)
  spend 2
  discard <| withOwnAccount 10000000 (spend 6 : Elab.Term.TermElabM Unit)
  let (spent, counted) := ((← Spent.now) - before, (← allHeartbeats) - all)
  return (counted / 1000000, spent.heartbeats / 1000000, spent.ownAccount / 1000000)

-- The JSON of the report: the sum, then each decision with its steps, then the parts.
/--
info: {"parts": [{"part": "claims", "milliseconds": 3, "heartbeats": 2}],
 "ownAccountHeartbeats": 1,
 "milliseconds": 10,
 "heartbeats": 8,
 "decisions":
 [{"theorem": "f.refines",
   "steps":
   {"milliseconds": 4,
    "kernelMilliseconds": 2,
    "kernelHeartbeats": 3,
    "heartbeats": 5},
   "ownAccountHeartbeats": 1,
   "milliseconds": 7,
   "kept": false,
   "heartbeats": 6,
   "dropped": "one premise more",
   "decision": "linked retry"}]}
-/
#guard_msgs (whitespace := lax) in
#eval
  let steps : StepCost := {
    step := "total", milliseconds := 4, heartbeats := 5, size := 1
    kernel := { milliseconds := 2, heartbeats := 3 } }
  let decided : Decided := {
    kind := "linked retry", spent := ⟨7, 6000, 1000⟩, result := .ok `f.refines, steps
    dropped? := some "one premise more" }
  let work : Work := {
    mark := {}, part := "claims", decisions := #[decided], parts := #[("claims", ⟨3, 2000, 0⟩)] }
  work.json

end CertiLeanTest.Certify.WorkAccount
