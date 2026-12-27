/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.OwnAccount

public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.OwnAccount
public import CertiLeanCertify.Context

/-!
# The work of certify for one function

The costs of a certificate (`StepCost`) are those of its own steps. certify also runs decisions
whose certificate it then drops, compares certificates, and reads the claims for the report. `Work`
accounts for all of the time and all of the heartbeats of one function. Each moment belongs to one
decision (`Ledger.decide`) or to one part of the rest (`Ledger.enter`), so nothing is counted twice
and the sum of all (`Work.total`) is the time of the function that certify prints under
`--timings`. The JSON report has it in the field `work` (`Work.json`).

This is for measurements. No decision reads it, and nothing here is proved. `Ledger.decide` also puts each
rejection among the dropped steps of the function (`noteDropped`), since a later decision can certify it.
-/

public meta section

open Lean

namespace CertiLeanCertify

open CertiLean.EndToEnd (allHeartbeats)
open CertiLean.Tactic.Certify

/-- An amount of work of the current thread. -/
structure Spent where
  milliseconds : Nat := 0
  /-- All heartbeats, not in thousands: those of `allHeartbeats`, with the kernel's checks, and
  those of the steps on an account of their own. -/
  heartbeats : Nat := 0
  /-- The part of `heartbeats` for steps on an account of their own (`ownAccountHeartbeats`), such as
  the claim from filled cells. No limit and no cost of a decision counts it. -/
  ownAccount : Nat := 0
  deriving Repr, DecidableEq

/-- The clock: the work since the start of the process, for differences. -/
def Spent.now : BaseIO Spent := do
  let now ← Mark.now
  let ownAccount ← ownAccountHeartbeats.get
  return { now with heartbeats := now.heartbeats + ownAccount, ownAccount }

/-- Two amounts combined field by field. -/
def Spent.zip (f : Nat → Nat → Nat) (a b : Spent) : Spent :=
  { milliseconds := f a.milliseconds b.milliseconds
    heartbeats := f a.heartbeats b.heartbeats
    ownAccount := f a.ownAccount b.ownAccount }

instance : Add Spent := ⟨.zip (· + ·)⟩
instance : Sub Spent := ⟨.zip (· - ·)⟩

/-- The JSON fields of an amount of work; heartbeats in thousands. -/
def Spent.fields (spent : Spent) : List (String × Json) :=
  [("milliseconds", toJson spent.milliseconds),
    ("heartbeats", toJson (spent.heartbeats / 1000))] ++
    if spent.ownAccount == 0 then []
    else [("ownAccountHeartbeats", toJson (spent.ownAccount / 1000))]

/-- One decision that certify ran for a function. -/
structure Decided where
  /-- Which decision it was, such as `first` or `linked retry`. -/
  kind : String
  spent : Spent
  /-- The principal theorem of its certificate, or the phase of its rejection. -/
  result : Except String Name
  /-- Whether a limit of heartbeats stopped it (`Rejection.timedOut`). -/
  timedOut : Bool := false
  /-- The steps of its certificate, or those before its rejection. The rest of `spent` went to
  steps on an account of their own and to routes that did not certify the function. -/
  steps : StepCost
  /-- Whether the verdict of the function has claims of this decision. -/
  kept : Bool := false
  /-- Why its certificate was not kept, when certify compared it with another one. -/
  dropped? : Option String := none

/-- The work for one function so far. -/
structure Work where
  /-- The clock when the last entry ended. -/
  mark : Spent
  /-- The part that the work since `mark` belongs to. -/
  part : String
  /-- The decisions, in the order in which they ran. -/
  decisions : Array Decided := #[]
  /-- The parts of the work outside the decisions, in the order of their first entry. -/
  parts : Array (String × Spent) := #[]

/-- `work` with `spent` more in `part`. -/
def Work.charge (work : Work) (part : String) (spent : Spent) : Work :=
  match work.parts.findIdx? (·.1 == part) with
  | some index =>
      { work with parts := work.parts.modify index fun (name, old) => (name, old + spent) }
  | none => { work with parts := work.parts.push (part, spent) }

/-- All of the work: the decisions and the parts. -/
def Work.total (work : Work) : Spent :=
  work.parts.foldl (init := work.decisions.foldl (init := {}) (· + ·.spent)) (· + ·.2)

/-- The work for the function that certify decides now. -/
abbrev Ledger := IO.Ref Work

namespace Ledger

/-- An empty ledger from now on, whose first part is `part`. -/
def start (part : String) : BaseIO Ledger := do IO.mkRef { mark := ← Spent.now, part }

/-- What was spent since the last entry, which ends here. -/
private def take (ledger : Ledger) : BaseIO Spent := do
  let now ← Spent.now
  let spent := now - (← ledger.get).mark
  ledger.modify ({ · with mark := now })
  return spent

/-- What follows belongs to `part`, until the next call. -/
def enter (ledger : Ledger) (part : String) : BaseIO Unit := do
  let spent ← ledger.take
  ledger.modify fun work => { work.charge work.part spent with part }

/-- Run the decision `run` and enter it as `kind`, not kept, also when it ends with an error. What
follows belongs to the part of before. -/
def decide {α : Type} (ledger : Ledger) (kind : String) (run : IO (Verdict × α)) :
    IO (Verdict × α) := do
  ledger.enter (← ledger.get).part
  let push (result : Except String Name) (timedOut : Bool) (costs : Array StepCost) : IO Unit := do
    let spent ← ledger.take
    let decided := { kind, spent, result, timedOut, steps := StepCost.total costs }
    ledger.modify fun work => { work with decisions := work.decisions.push decided }
  try
    let decided ← run
    match decided.1 with
    | .certified certified => push (.ok certified.refines) false certified.costs
    | .rejected why =>
        push (.error why.phase) (why.timedOut || why.passes.any (·.timedOut)) why.costs
        noteDropped (.mkSimple s!"decision: {kind}") why.summary
        for pass in why.passes do
          noteDropped (.mkSimple s!"decision: {kind}, pass {pass.pass}") pass.summary
    return decided
  catch error =>
    push (.error "X (runtime exception)") (isTimeout error) #[]
    noteDropped (.mkSimple s!"decision: {kind}") (toString error)
    throw error

/-- The verdict has the certificate of the last decision, and with `beside` still claims of those
kept before. -/
def keep (ledger : Ledger) (beside : Bool := false) : BaseIO Unit :=
  ledger.modify fun work =>
    let before := if beside then work.decisions else work.decisions.map ({ · with kept := false })
    { work with decisions := before.modify (before.size - 1) ({ · with kept := true }) }

/-- The certificate of the last decision is not kept, because of `why`. -/
def drop (ledger : Ledger) (why : String) : BaseIO Unit := do
  noteDropped (.mkSimple "certificate of the last decision") why
  ledger.modify fun work => { work with
    decisions := work.decisions.modify (work.decisions.size - 1) ({ · with dropped? := some why }) }

/-- The work until now, with the last part ended. -/
def finish (ledger : Ledger) : BaseIO Work := do
  ledger.enter (← ledger.get).part
  ledger.get

end Ledger

/-- The JSON of the work for a function: the sum, the decisions, and the parts outside them. The
object `steps` of a decision has the sum of its steps. -/
def Work.json (work : Work) : Json :=
  let decision (decided : Decided) : Json := Json.mkObj <|
    [("decision", toJson decided.kind), ("kept", toJson decided.kept)] ++
      (match decided.result with
        | .ok claim => [("theorem", toJson claim.toString)]
        | .error phase => [("phase", toJson phase)]) ++
      (if decided.timedOut then [("timedOut", toJson true)] else []) ++
      (decided.dropped?.map fun why => ("dropped", toJson why)).toList ++ decided.spent.fields ++
      [("steps", Json.mkObj [("milliseconds", decided.steps.milliseconds),
        ("heartbeats", decided.steps.heartbeats),
        ("kernelMilliseconds", decided.steps.kernel.milliseconds),
        ("kernelHeartbeats", decided.steps.kernel.heartbeats)])]
  Json.mkObj <| work.total.fields ++ [("decisions", Json.arr (work.decisions.map decision)),
    ("parts", Json.arr (work.parts.map fun (part, spent) =>
      Json.mkObj (("part", toJson part) :: spent.fields)))]

end CertiLeanCertify
