/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim
import CertiLeanCertify.Work
import CertiLeanCertify.Report

/-!
# The errors that a decision goes on without

Certify tries many routes and claims for a function and goes on when one fails. Mostly the error is an answer
about the function. A fault of certify looks the same from outside: the certificate lacks a claim or has a
weaker one. So every such error is in the JSON report (`noteDropped`, `Entry.dropped`), where
scripts/dropped.py finds a new one. These tests are about the list of the errors and what the report has of it.
-/

namespace CertiLeanTest.Certify.DroppedSteps

open Lean CertiLean.Tactic.Certify CertiLeanCertify

/-- The result of `action` and the steps that it goes on without, as certify collects them for a function. -/
def collected {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m] (action : m α) :
    m (α × Array (Name × String)) := do
  collectDropped
  let result ← action
  return (result, ← takeDropped)

/-- An error with the text `text`. -/
def failure (text : String) : Exception := .error .missing text

-- Every error of a step is in the list, on one line and once.
/--
info: [(f.certified.typed, no such form), (f.certified.typed, another error), (f.certified.«counted route», no calls)]
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  let ((), steps) ← collected do
    claimFails `f.certified.typed (failure "no such\n  form")
    stepFails `f.certified.typed (failure "no such form")
    stepFails `f.certified.typed (failure "another error")
    noteDropped (.str `f.certified "counted route") "no calls"
  logInfo m!"{steps.toList}"

-- The text of a long error is cut, and that of a mismatch keeps the start of both types.
/--
info: 601, long long l…, (kernel) application type mismatch f x…, argument has type A A A…, but function has type B → C
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  let long (word : String) (n : Nat) := String.join (List.replicate n (word ++ " "))
  let cut := shortReason (long "long" 200)
  let mismatch := shortReason s!"(kernel) application type mismatch\n  f {long "x" 400}\nargument has type\n  \
    {long "A" 400}\nbut function has type\n  B → C"
  let [term, types] := mismatch.splitOn "… argument" | throwError mismatch
  let [argument, function] := types.splitOn "… but" | throwError mismatch
  logInfo m!"{cut.length}, {cut.take 11}…, {term.take 38}…, argument{argument.take 15}…, but{function}"

/-- `Nat.beq number 1 = true`. -/
def isOne (number : Expr) : MetaM Expr :=
  Meta.mkEq (mkApp2 (mkConst ``Nat.beq) number (mkNatLit 1)) (mkConst ``Bool.true)

/-- The proof of `True` from `Eq.refl true` in the place of a proof of `statement`. -/
def fromCheck (statement : Expr) : MetaM Expr :=
  return .app (.lam `h statement (mkConst ``trivial) .default) (← Meta.mkEqRefl (mkConst ``Bool.true))

/-- The reasons of the theorems `type : proof` that the kernel refuses. -/
def refused (theorems : List (Expr × Expr)) : MetaM (List String) := do
  let ((), steps) ← collected do
    for (type, proof) in theorems do
      try discard <| addTheorem `f.certified.typed type proof ""
      catch error => claimFails `f.certified.typed error
  return (steps.map (·.2)).toList

-- The text of a kernel error has its terms in outline, so the form of the wanted type shows, however large the
-- terms are. The printer itself fails at a term with as many levels as the second number. The outline has fewer
-- levels where the text would be too long, as for the number of 701 digits.
/--
info: (kernel) declaration type mismatch, 'f.certified.typed' has type True but it is expected to have type ⋯.succ.succ.beq 1 = true
(kernel) declaration type mismatch, 'f.certified.typed' has type True but it is expected to have type ⋯.beq ⋯ = true
-/
#guard_msgs in
run_cmd Elab.Command.liftTermElabM do
  let deep (levels : Nat) := (List.range levels).foldl (init := mkNatLit 0) fun e _ => mkNatSucc e
  let reasons ← refused (← [deep 300, deep 3000, mkNatSucc (mkRawNatLit (10 ^ 700))].mapM fun number =>
    return (← isOne number, mkConst ``trivial))
  logInfo m!"{"\n".intercalate reasons}"

/-- A check that the kernel cannot evaluate. -/
opaque hidden (n : Nat) : Bool

-- The kernel evaluates a check to `false`: that is an answer about the function, and the report says so. It is one at the
-- premise of a function, at the whole theorem and for all values of a variable too.
/--
info: the kernel evaluates a check to `false`: Nat.beq 2 1 = true
the kernel evaluates a check to `false`: Nat.beq 3 1 = true
the kernel evaluates a check to `false`: ∀ (n : Nat), n.blt 0 = true
-/
#guard_msgs in
run_cmd Elab.Command.liftTermElabM do
  let reflexive ← Meta.mkEqRefl (mkConst ``Bool.true)
  let nat := mkConst ``Nat
  let below := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``Nat.blt) (.bvar 0) (mkNatLit 0))
    (mkConst ``Bool.true)
  logInfo m!"{"\n".intercalate (← refused [(mkConst ``True, ← fromCheck (← isOne (mkNatLit 2))),
    (← isOne (mkNatLit 3), reflexive), (.forallE `n nat below .default, .lam `n nat reflexive .default)])}"

-- The mismatch of types is the same for a check that the kernel cannot evaluate, for a proof with missing or wrong parameters and
-- for the proof of a check in the place of another one. None of these is an answer, so the error of the kernel stays.
/--
info: (kernel) application type mismatch (fun h => trivial) (Eq.refl true) argument has type true = true but function has type CertiLeanTest.Certify.DroppedSteps.hidden 0 = true → True
(kernel) declaration type mismatch, 'f.certified.typed' has type true = true but it is expected to have type CertiLeanTest.Certify.DroppedSteps.hidden 0 = true
(kernel) declaration type mismatch, 'f.certified.typed' has type true = true but it is expected to have type ∀ (n : Nat), Nat.beq 2 1 = true
(kernel) declaration type mismatch, 'f.certified.typed' has type ∀ (n : Bool), true = true but it is expected to have type ∀ (n : Nat), Nat.beq 5 1 = true
(kernel) application type mismatch (fun h => trivial) (Eq.refl true) argument has type true = true but function has type 1 = 2 → True
-/
#guard_msgs in
run_cmd Elab.Command.liftTermElabM do
  let reflexive ← Meta.mkEqRefl (mkConst ``Bool.true)
  let unknown ← Meta.mkEq (mkApp (mkConst ``hidden) (mkNatLit 0)) (mkConst ``Bool.true)
  logInfo m!"{"\n".intercalate (← refused [(mkConst ``True, ← fromCheck unknown), (unknown, reflexive),
    (.forallE `n (mkConst ``Nat) (← isOne (mkNatLit 2)) .default, reflexive),
    (.forallE `n (mkConst ``Nat) (← isOne (mkNatLit 5)) .default, .lam `n (mkConst ``Bool) reflexive .default),
    (mkConst ``True, ← fromCheck (← Meta.mkEq (mkNatLit 1) (mkNatLit 2)))])}"

-- A rejection has the same reason, after the step of its phase.
/-- info: I (instantiation): the counted route: the kernel evaluates a check to `false`: Nat.beq 2 1 = true -/
#guard_msgs in
run_cmd Elab.Command.liftTermElabM do
  let work : Elab.TermElabM Unit := do
    discard <| addTheorem `f.certified.typed (← isOne (mkNatLit 2)) (← Meta.mkEqRefl (mkConst ``Bool.true)) ""
  let .error rejection ← (inStep "I (instantiation)" "the counted route" work).run | throwError "accepted"
  logInfo m!"{rejection.summary}"

-- Without an open list, as in the command `certilean`, nothing is kept.
/-- info: [] -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  stepFails `f.certified.typed (failure "no such form")
  logInfo m!"{(← takeDropped).toList}"

-- An error of the kernel says nothing about the two terms: the caller chooses the answer.
/-- info: [true, false, false, true], [(f.certified.typed, (kernel) unknown constant 'missing')] -/
#guard_msgs in
run_cmd Elab.Command.liftTermElabM do
  let step := `f.certified.typed
  let one := mkNatLit 1
  let other := mkConst `missing
  let (answers, steps) ← collected do
    return [← kernelEqual step one one, ← kernelEqual step one (mkNatLit 2), ← kernelEqual step one other,
      ← kernelEqual step one other (otherwise := true)]
  logInfo m!"{answers}, {steps.toList}"

/-- The rejection of a decision by its routes and by one of the last passes. -/
def rejection : Rejection where
  phase := "S (selection)"
  reason := "no route"
  passes := #[{ pass := "the counted route", phase := "S (selection)", reason := "no member" }]

/-- A certificate with the claim `refines`. -/
def certificate (refines : Name) : Certified :=
  { fragment := "", refines, returns? := none, axioms := #[], kernelHeartbeats := #[] }

/-- What the JSON of a function with the certificate namespace `Nat` has about `steps`. -/
def reported (verdict : Verdict) (steps : List (Name × String)) : CoreM Unit := do
  let dropped := DroppedStep.ofList `Nat verdict (some (← getEnv)) steps.toArray
  logInfo (Json.mkObj (droppedFields dropped)).compress

-- The report of a certified function has each step, and says which theorem the certificate has all the same.
/--
info: {"dropped":[{"added":true,"reason":"no such form","step":"add"},{"reason":"no calls","step":"counted route"}]}
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <|
  reported (.certified (certificate `Nat.add)) [(`Nat.add, "no such form"), (.str `Nat "counted route", "no calls")]

-- That of a rejected function has what the rejection and its passes do not say.
/-- info: {"dropped":[{"reason":"S (selection): another reason","step":"routes before the last passes"}]} -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| reported (.rejected rejection) [
  (.str `Nat "decision: local", rejection.summary), (.str `Nat "the counted route", "S (selection): no member"),
  (.str `Nat "routes before the last passes", "S (selection): another reason")]

/-- info: {} -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| reported (.certified (certificate `Nat.add)) []

-- The rejection of one decision stays in the list when the next one certifies the function.
/--
info: [(«decision: local», S (selection): no route), («decision: local, pass the counted route», S (selection): no member)]
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  let ((), steps) ← collected (m := IO) do
    let work ← Ledger.start "callees"
    discard <| work.decide "local" (pure (.rejected rejection, ()))
    discard <| work.decide "linked" (pure (.certified (certificate `f.certified.refines), ()))
  logInfo m!"{steps.toList}"

/-- Decides `f` as certify does for a report: the certificate, and the steps that the decision goes on
without. -/
def decided (f : Name) : Elab.Term.TermElabM (Certified × Array (Name × String)) :=
  collected <| withOptions (certified.callerHeaps.set · true) do
    let decision : DecisionM Certified := do
      let (_, recording, _) ← prepareDeclaration f
      certifyRecorded f recording (← constructorCounts f) (← optionParameter f) (retry := retryConditional f)
    let .ok certified ← decision.run | throwError "{f} is not certified"
    return certified

/-- Matches on one constructor and has a default arm. -/
def isIdent : Syntax → Bool
  | .ident .. => true
  | _ => false

-- The claim with the tag of the argument needs a switch that has an arm for each tag (`EntrySwitch.test`).
/-- info: refines_selected: the kernel evaluates a check to `false`: EntrySwitch.test -/
#guard_msgs in
run_cmd Elab.Command.liftTermElabM do
  let (_, steps) ← decided ``isIdent
  for (step, reason) in steps do
    let parts := reason.splitOn "CertiLean.EndToEnd."
    logInfo m!"{step.replacePrefix (``isIdent ++ `certified) .anonymous}: \
      {parts.head!}{(parts.getD 1 "").takeWhile (· != ' ')}"

-- The claim on the paths of a loop needs switches with an arm for each tag, too. The kernel evaluates this check
-- before the proof is built, so the report has the reason: `List.compareLex` has a default arm on its second list.
/--
info: [a switch of the loop on a forwarded object has a default arm or a tag of 256 or more, so there is no claim on its
paths]
-/
#guard_msgs in
run_cmd do
  let before ← get
  let ((), steps) ← collected (Elab.Command.elabCommand (← `(certilean List.compareLex)))
  set before
  logInfo m!"{(steps.filter (·.1 == ``List.compareLex ++ `certified.refines_counted_paths)).toList.map (·.2)}"

end CertiLeanTest.Certify.DroppedSteps
