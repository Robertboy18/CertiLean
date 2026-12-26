/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Report

/-!
# Filled once cells beside reads of scalar fields

The claim of the counted route from filled once cells (`EndToEnd.CountedFilledCellRuns`,
`EndToEnd.CountedEvaluatedCellRuns`) is at `scalars = true` when the function or an initializer reads a
scalar field. The function then refines from every memory reached from the filled one where each
constructor object is placed together with all its scalar fields (`EndToEnd.CountedRunsAfter`). No
premise on the memory or on the arguments is left.

* `raised` reads a `Bool` field and a cell; certify evaluates the initializer;
* `replaceFirst` reads no scalar field, but the initializer of its cell does, from an object with
  scalar fields that a second cell holds. The replay projects the discriminant and selects the
  matching arm;
* `extended` writes an array and reads a cell. It reads no scalar field, and its claim is at
  `scalars = false`.

The initializer of `paired` writes both words of a 16-byte scalar area. This covers the
uninitialized words of the fresh allocation before the function reads a scalar field.
-/

namespace CertiLeanTest.Certify.FilledScalars

open Lean CertiLean.Tactic.Certify
open CertiLean.EndToEnd

/-- An object field and 5 scalar bytes. -/
structure Mark where
  names : List Nat
  level : UInt32
  strong : Bool

/-- Puts an integer before `xs` for a strong mark. -/
def raised (s : Mark) (xs : List Int) : List Int :=
  if s.strong then 5 :: xs else xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean raised

example := fun base runtime => (raised.certified.refines_initial_cells base runtime :
  CountedEvaluatedCellRuns _ _ _ _ _ _ _ raised.certified.once_units _ _ _ _ _ _ _ _
    .none false true)

/-- A strong mark. -/
@[noinline] def strongMark (names : List Nat) : Mark := { names, level := 7, strong := true }

/-- The names of `s`, after a `1` for a strong mark. -/
@[noinline] def shown (s : Mark) : List Nat :=
  if s.strong then 1 :: s.names else s.names

/-- Puts closed names in the place of the first entry. -/
def replaceFirst (xs : List (List Nat)) : List (List Nat) :=
  match xs with
  | [] => []
  | _ :: rest => shown (strongMark []) :: rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean replaceFirst

example := fun base runtime => (replaceFirst.certified.refines_initial_cells base runtime :
  CountedEvaluatedCellRuns _ _ _ _ _ _ _ replaceFirst.certified.once_units _ _ _ _ _ _ _ _
    .none false true)

/-- A branch that projects the level and decrements the temporary natural number. -/
@[noinline] def higher (s : Mark) : List Nat :=
  if s.strong then (s.level.toNat + 1) :: s.names else []

/-- The initializer runs `higher` on an earlier published constructor. -/
def withLevel (xs : List (List Nat)) : List (List Nat) :=
  match xs with
  | [] => []
  | _ :: rest => higher (strongMark []) :: rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withLevel

example := fun base runtime => (withLevel.certified.refines_initial_cells base runtime :
  CountedEvaluatedCellRuns _ _ _ _ _ _ _ withLevel.certified.once_units _ _ _ _ _ _ _ _
    .none false true)

/-- Puts an integer at the end of `xs` for every entry of `ys`. -/
def extended (xs : Array Int) (ys : List Nat) : Array Int :=
  match ys with
  | [] => xs
  | _ :: rest => extended (xs.push 5) rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean extended

example := fun gives base runtime => (extended.certified.refines_initial_cells gives base runtime :
  CountedEvaluatedCellRuns _ _ _ _ _ _ _ (extended.certified.once_units gives) _ _ _ _ _ _ _ _
    (.tables gives))

/-! ## Reports -/

-- The report reads the claims from the filled cells. They have no premise, and the scope names the
-- memories where each constructor object has its scalar fields when the claim is at `scalars = true`.
run_meta
  let env ← getEnv
  for (f, complete) in [(``raised, true), (``replaceFirst, true), (``withLevel, true),
      (``extended, false)] do
    let claim := f ++ `certified ++ `refines_initial_cells
    let (premises, scope) := CertiLeanCertify.claimReport env claim
    unless premises == some #[] do throwError "{f}: premises {premises}"
    unless ((toString (repr scope)).splitOn "CompleteFrom").length == (if complete then 2 else 1) do
      throwError "{f}: scope {repr scope}"
    let run := CertiLeanCertify.initializersRun env claim
    unless run.isEmpty do throwError "{f}: initializers {run}"
    if f == ``replaceFirst || f == ``withLevel then
      let some info := env.find? claim | throwError "missing claim"
      unless (CertiLeanCertify.initializerCells? env (CertiLean.Tactic.Certify.Answers.opened info.type).getAppArgs).any (·.size == 2) do
        throwError "{f}: expected two evaluated cells"

-- The module of `extended` calls `Array.push`, a function of the tables. So its claim holds for every
-- relation of answers, and the table of its cells takes the relation. The report reads the cell in the
-- statement at one relation and below the quantifier, and the scope names the calls of the tables.
run_meta
  let env ← getEnv
  let claim := ``extended.certified.refines_initial_cells
  let some info := env.find? claim | throwError "missing claim"
  unless CertiLean.Tactic.Certify.Answers.quantified info.type do throwError "expected a relation of answers"
  for type in [CertiLean.Tactic.Certify.Answers.opened info.type, info.type.getForallBody] do
    let cells? := CertiLeanCertify.initializerCells? env type.getAppArgs
    unless cells?.any (·.size == 1) do throwError "expected one evaluated cell: {cells?}"
  let scope := (CertiLeanCertify.claimReport env claim).2
  unless scope == CertiLeanCertify.CountedRuntime.plainScope { externs := true, asked := ["the comparisons of numbers and Int.ofNat"] } ++ CertiLeanCertify.evaluatedCellsScope false ++
      CertiLeanCertify.everyAnswersScope do
    throwError "scope {repr scope}"

/-! ## Full-word initialization -/

/-- An object field and 16 scalar bytes. -/
structure Two where
  names : List Nat
  a : UInt64
  b : UInt64

/-- Builds a constructor with 16 scalar bytes. -/
@[noinline] def two (names : List Nat) : Two := { names, a := 1, b := 2 }

/-- Puts the closed `two []` before `xs` for a strong mark. -/
def paired (s : Mark) (xs : List Two) : List Two :=
  if s.strong then two [] :: xs else xs

/-- Why the counted route fills no cell of `f`, or that it does. -/
def fillText (f : Name) : Elab.Term.TermElabM Unit := do
  match ← (recordDeclaration f).run with
  | .error rejection => logInfo m!"{rejection.phase}: {rejection.reason}"
  | .ok recording =>
      match evaluate Config.lp64InlineClosure recording with
      | .error _ => logInfo m!"no evaluation of {f}"
      | .ok evaluation =>
          let filled : Except String Bool := do
            let members ← CountedRoute.candidate f recording evaluation
            let reads := CountedRoute.readsOf recording evaluation members
            return (← CountedRoute.fillable recording evaluation members reads).2
          match filled with
          | .ok scalars => logInfo m!"the cells of {f} can be filled, scalars := {scalars}"
          | .error reason => logInfo m!"{reason}"

/-- info: the cells of CertiLeanTest.Certify.FilledScalars.raised can be filled, scalars := true -/
#guard_msgs in
#eval fillText ``raised

/-- info: the cells of CertiLeanTest.Certify.FilledScalars.extended can be filled, scalars := false -/
#guard_msgs in
#eval fillText ``extended

/-- info: the cells of CertiLeanTest.Certify.FilledScalars.paired can be filled, scalars := true -/
#guard_msgs in
#eval fillText ``paired

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean paired

example := fun base runtime => (paired.certified.refines_initial_cells base runtime :
  CountedEvaluatedCellRuns _ _ _ _ _ _ _ paired.certified.once_units _ _ _ _ _ _ _ _
    .none false true)

end CertiLeanTest.Certify.FilledScalars
