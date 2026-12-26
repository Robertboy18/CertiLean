/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Report

/-!
# Claims from filled once cells

`EndToEnd.CountedFilledCellRuns` is the claim of the counted route on a function that reads once cells:
for all terminating source runs of the initializers, one after another from the initial memory of the
program, they fill the cells in C, and the function refines from every memory reached from there. It has
no premise on the memory or on the arguments. The runs of the initializers are its hypothesis, which the
report states in a field of its own. `EndToEnd.CountedEvaluatedCellRuns` is the same claim without that
hypothesis: certify evaluates the body of every initializer.

* `insert` reads a cell in both arms of a `cases` on an object, one of them with a reset. The initializer
  of the cell reads a second one and calls a function of the module. Only the counted route takes it.
  The evaluation takes a branch on a published list and reads its head;
* `ofVar` builds an object from two cells, one of them an object around the value of a third one.
  The once route certifies it for the callers whose cells are warm, and the claim is added beside that
  one (`Tactic.Certify.withFilledCells`). Its initializers call `Int.ofNat` and build an object, so the
  claim has no hypothesis on them.

They are examples of the claim; the theorem behind it
(`EndToEnd.RouteTablesModuleCallRefinesOver.filledCellRuns`) holds for every module and every list of
initializers that the route takes.
-/

namespace CertiLeanTest.Certify.FilledCells

open Lean CertiLean.Tactic.Certify
open CertiLean.EndToEnd

/-- Each element twice at the head of a list. -/
@[noinline] def again (x : List Bool) : List Bool :=
  match x with
  | [] => []
  | b :: rest => b :: b :: rest

/-- Puts a closed list after the first element of `x`. Its initializer reads the cell of a second one. -/
def insert (x : List (List Bool)) : List (List Bool) :=
  match x with
  | [] => [again (again [true, false])]
  | a :: rest => a :: again (again [true, false]) :: rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean insert

example := fun value typed =>
  (insert.certified.refines value typed : HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _)
example := fun base runtime => (insert.certified.refines_initial_cells base runtime :
  EvaluatedStaticRuns _ _ _ _ insert.certified.initializer_plan _ _ insert.certified.once_units
    _ _ _ _ (AfterCells.tables _ _ _ _ _ _ _ _ _ _ .none false false))

/-- The same refinement without the evaluation conjunct, to exercise the report of
the remaining hypothesis separately from the generated, unconditional claim. -/
theorem beforeReplay :
    type_of% (fun base runtime => (insert.certified.refines_initial_cells base runtime).1) :=
  fun base runtime => (insert.certified.refines_initial_cells base runtime).1

/-- Linear sums. -/
inductive Sum where
  | num (k : Int)
  | add (k : Int) (x : Nat) (p : Sum)

/-- The sum of the variable `x` alone. -/
def ofVar (x : Nat) : Sum := .add 1 x (.num 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofVar

-- The claim of the once route keeps its place, and the other one is beside it.
example := fun value typed =>
  (ofVar.certified.refines value typed : OnceCallRefines _ ⟨_, value⟩ _ _ _)
example := fun base runtime => (ofVar.certified.refines_initial_cells base runtime :
  CountedEvaluatedCellRuns _ _ _ _ _ _ _ ofVar.certified.once_units _ _ _ _ _ _ _ _)

/-! ## Names -/

/-- The constants below `f.certified`, without the auxiliary ones of the elaborator, whose names start
with an underscore. -/
def certificates (f : Name) : CoreM (Array Name) := do
  let ns := f ++ `certified
  return (← getEnv).constants.map₂.foldl (init := #[]) fun found name _ =>
    match name with
    | .str _ last => if ns.isPrefixOf name && !last.startsWith "_" then found.push name else found
    | _ => found

-- The certificates of the callees and of the initializers belong to the function that needs them.
run_meta
  let mut others := #[]
  for f in [``insert, ``ofVar] do
    others := others ++ (← certificates f).filter (certificateOwner? · != some f)
  unless others.isEmpty do throwError "no owner: {others}"

/-! ## Reports -/

-- The report reads the claim from the filled cells, since the principal claims of both functions have a
-- premise on the caller. Both claims now have source runs.
run_meta
  let env ← getEnv
  let initial (f : Name) := f ++ `certified ++ `refines_initial_cells
  for f in [``insert, ``ofVar] do
    let added ← certificates f
    let selected := CertiLeanCertify.claimTheorem env (f ++ `certified ++ `refines) (some added)
    let claim := CertiLeanCertify.reportedTheorem env selected added
    unless claim == initial f do throwError "{f}: the report reads {claim}"
    unless (CertiLeanCertify.claimReport env claim).1 == some #[] do throwError "{f}: premises"
    let run := CertiLeanCertify.initializersRun env claim
    unless run.isEmpty do throwError "{f}: initializers {run}"
  unless CertiLeanCertify.initializersRun env ``beforeReplay ==
      #[``insert ++ `_closed_2, ``insert ++ `_closed_3] do throwError "wrong initializer order"
  -- Without the claim among the added names, the report states the claim of the once route.
  let refines := ``ofVar.certified.refines
  unless CertiLeanCertify.reportedTheorem env refines #[] == refines &&
      (CertiLeanCertify.claimReport env refines).1 == some #["OnceStatics.Warm caller"] &&
      (CertiLeanCertify.initializersRun env refines).isEmpty &&
      !CertiLeanCertify.fromFilledCells env refines do
    throwError "the claim of the once route"

-- Beside another claim that the report states first, the claim from the filled cells is in `listedClaims`.
-- Its premises are empty there too, so its row and its lines name the initializers that run by its
-- hypothesis, and no other row does. A claim whose initializers certify evaluates has no such field and
-- no line.
/--
info:   refines claim: CertiLeanTest.Certify.FilledCells.ofVar.certified.refines
    refines premise: OnceStatics.Warm caller
  initialCells claim: CertiLeanTest.Certify.FilledCells.beforeReplay
    initialCells domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int from -2^31 to 2^31 - 1 (the claim covers no call with a big number)
    initialCells initializers run: the claim is for the terminating source runs of the initializers of CertiLeanTest.Certify.FilledCells.insert._closed_2, CertiLeanTest.Certify.FilledCells.insert._closed_3, which certify does not show to terminate
  evaluatedCells claim: CertiLeanTest.Certify.FilledCells.insert.certified.refines_initial_cells
    evaluatedCells domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int from -2^31 to 2^31 - 1 (the claim covers no call with a big number)
-/
#guard_msgs in
run_meta
  let env ← getEnv
  let claims := [("refines", ``ofVar.certified.refines),
    ("initialCells", ``beforeReplay),
    ("evaluatedCells", ``insert.certified.refines_initial_cells)]
  let entry : CertiLeanCertify.Entry := {
    name := ``ofVar, externs := #[], others := #[]
    verdict := .certified {
      fragment := "contract", refines := ``ofVar.certified.refines, returns? := none, axioms := #[]
      kernelHeartbeats := #[] }
    listed := ← CertiLeanCertify.listClaims ``ofVar .numbers claims }
  let rows ← ofExcept ((entry.json false).getObjValAs? (Array Json) "listedClaims")
  let runs := rows.map fun row =>
    ((row.getObjValAs? String "role").toOption, (row.getObjValAs? (Array String) "initializersRun").toOption)
  let cells := (CertiLeanCertify.initializersRun env ``beforeReplay).map toString
  unless cells.size == 2 && runs ==
      #[(some "refines", none), (some "initialCells", some cells), (some "evaluatedCells", none)] do
    throwError "the rows: {runs}"
  logInfo ("\n".intercalate entry.listedLines.toList)

end CertiLeanTest.Certify.FilledCells
