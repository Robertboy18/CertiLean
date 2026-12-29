/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.OneResult
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.World
import CertiLean.Tactic.Certify.Report.ClosureRuns
import CertiLeanCertify.Report

/-!
# Claims from the static objects of the initial memory

`EndToEnd.StaticRunsAt` is the claim of the counted route on a function that reads closed terms and
no once cell: the initial memory of the program holds the static objects of these terms, and the
function refines from there and from every memory built from it, with no premise on the memory or on
the arguments. certify adds it as `f.certified.refines_initial_statics` beside the claim
`f.certified.refines`, in each of the three forms of that claim.

* `kinds` reads one closed term whose object has a field of every kind of static object: a name, an
  array, a closure, a byte array and a constructor with scalar fields, and strings below them;
* `adders` builds closures and reads a static one;
* `applied` applies closures and reads a string. Its claim keeps the premise
  `RouteForeignClosuresAt` on the calls of these closures, at each nesting depth;
* `labelled` and `results` read a string and call `Array.push`, a function of the tables of standard externs.
  Their claims hold for every relation between the foreign calls and their answers;
* `insert` reads a once cell. It has the claim from filled cells and none of this form.

The report reads this claim in place of the one from reached memories, which has the premise that
the static objects are placed (`CertiLeanCertify.reportedTheorem`), for a function whose arguments
these memories can hold. For `applied` it goes on to the claim from the initialized graphs, which has
the same premise and no restriction on the arguments. The elements of the list that `kinds` takes have arrays and strings, so its
report keeps the claim at any memory (`CertiLeanCertify.reportedClaim`).

They are examples of the claim. The theorems behind it hold for every program and every plan of its
static objects: `EndToEnd.RouteWarmModuleCallRefinesAt.staticRuns` and
`EndToEnd.Closing.Input.staticWorld_routeTie`.
-/

namespace CertiLeanTest.Certify.StaticInitial

open Lean CertiLean.Tactic.Certify
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- An object with scalar fields. -/
structure Mark where
  label : String
  on : Bool
  size : UInt32

/-- An object with a field of every kind of static object. -/
structure Kinds where
  name : Name
  array : Array Nat
  step : Nat → Nat
  bytes : ByteArray
  mark : Mark

/-- The same closed object before each element. -/
def kinds : List Kinds → List Kinds
  | [] => []
  | x :: xs =>
      { name := `lean.meta, array := #[2, 3, 5], step := Nat.succ, bytes := ⟨#[1, 2, 3]⟩,
        mark := { label := "a", on := true, size := 7 } } :: x :: kinds xs

/-- One closure for each element, and a closed one before it. -/
def adders : List Nat → List (Nat → Nat)
  | [] => []
  | k :: ks => Nat.succ :: (fun x => x + k) :: adders ks

/-- Applies each closure to `x`, and gives the result a closed label. -/
def applied (x : Nat) : List (Nat → Nat) → List (Nat × String)
  | [] => []
  | f :: fs => (f x, "step") :: applied x fs

/-- The numbers of a list, each with a closed label. `Array.push` is a function of the tables of standard
externs, so the claims of this module hold for every relation between the foreign calls and their answers. -/
def labelled : List Nat → Array (Nat × String) → Array (Nat × String)
  | [], found => found
  | n :: ns, found => labelled ns (found.push (n, "step"))

/-- The same in a module that applies closures: the results at `x`, each with a closed label. -/
def results (x : Nat) : List (Nat → Nat) → Array (Nat × String) → Array (Nat × String)
  | [], found => found
  | f :: fs, found => results x fs (found.push (f x, "step"))

/-- Each element twice at the head of a list. -/
@[noinline] def again (x : List Bool) : List Bool :=
  match x with
  | [] => []
  | b :: rest => b :: b :: rest

/-- Puts a closed list after the first element of `x`. -/
def insert (x : List (List Bool)) : List (List Bool) :=
  match x with
  | [] => [again [true, false]]
  | a :: rest => a :: again [true, false] :: rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kinds

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean adders

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean applied

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms applied.certified.refines_graph

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean labelled

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean results

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms labelled.certified.refines_graph results.certified.refines_graph

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean insert

/-! ## The claims -/

/-- `kinds` runs from the initial memory and every memory built from it, at every code map with the
pointers of its program. -/
example (codes : Name → Concrete.Value)
    (named : CodePointers kinds.certified.input.program kinds.certified.input.directContext codes) :
    ∃ reserved runtime projectionIds model view,
      StaticRunsAt codes kinds.certified.static_plan kinds.certified.input.program
        kinds.certified.input.programCertificate.surfaceUnit.items reserved runtime projectionIds
        model view kinds.certified.function kinds.certified.declaration kinds.certified.code :=
  ⟨_, _, _, _, _, kinds.certified.refines_initial_statics _ (RouteRuntime.chosen _ rfl) codes named⟩

/-- The program has such a code map, so its initial memory is one of these memories. -/
example : ∃ codes reserved allocation memory,
    kinds.certified.static_plan.Built kinds.certified.input.program
      kinds.certified.input.programCertificate.surfaceUnit.items codes reserved allocation
      kinds.certified.static_plan.state memory :=
  have ⟨_, _, built⟩ := (kinds.certified.refines_initial_statics _ (RouteRuntime.chosen _ rfl) _
    (codePointers_codePointerMap _ _ fun _ => .undefined)).1
  ⟨_, _, _, _, built⟩

/-- The same for the module that builds closures. -/
example (codes : Name → Concrete.Value)
    (named : CodePointers adders.certified.input.program
      (adders.certified.input.resolved.context adders.certified.input.runtime) codes) :
    ∃ reserved runtime projectionIds model view,
      StaticRunsAt codes adders.certified.static_plan adders.certified.input.program
        adders.certified.input.programCertificate.surfaceUnit.items reserved runtime projectionIds
        model view adders.certified.function adders.certified.declaration adders.certified.code :=
  ⟨_, _, _, _, _, adders.certified.refines_initial_statics _ (RouteRuntime.chosen _ rfl) codes named⟩

/-- The module that applies closures runs so at every nesting depth, under the premise on the calls
of the closures of other functions. -/
example := fun codes named calls depth foreign =>
  (applied.certified.refines_initial_statics _ (RouteRuntime.chosen _ rfl) codes named calls depth foreign :
    StaticRunsAt codes applied.certified.static_plan _ _ _ _ _ _ _ _ _ _)

/-! ## The static objects -/

/-- The kind of a static object, with its numbers of object fields and of scalar words. -/
def kindOf : CertiLean.EmitC.ToClight.StaticShape → String × Nat × Nat
  | .string _ => ("string", 0, 0)
  | .constructor _ fields words => ("constructor", fields.length, words.length)
  | .array elements => ("array", elements.length, 0)
  | .closure _ _ fixed => ("closure", fixed.length, 0)
  | .byteArray bytes => ("bytes", 0, bytes.length)

/-- The kinds of the static objects of a plan. -/
def kindsOf (plan : StaticPlan) : List (String × Nat × Nat) :=
  plan.positions.filterMap fun position => (plan.shape? position).map kindOf

/-- The closed object of `kinds` and the statics below it: the closure, the name `lean.meta` with
the name `lean` and their strings, the array, the byte array, the label, and the constructors `Mark`
and `Kinds`. The scalar word of a name is its hash. -/
example : kindsOf kinds.certified.static_plan =
    [("closure", 0, 0), ("string", 0, 0), ("string", 0, 0), ("constructor", 2, 1),
      ("constructor", 2, 1), ("array", 3, 0), ("bytes", 0, 3), ("string", 0, 0),
      ("constructor", 1, 1), ("constructor", 5, 0)] := by decide +kernel

/-! ## Names -/

/-- The constants below `f.certified`, without the auxiliary ones of the elaborator. -/
def certificates (f : Name) : CoreM (Array Name) := do
  let ns := f ++ `certified
  return (← getEnv).constants.map₂.foldl (init := #[]) fun found name _ =>
    match name with
    | .str _ last => if ns.isPrefixOf name && !last.startsWith "_" then found.push name else found
    | _ => found

-- The claim is there exactly for the functions without a once cell. Every constant has its owner.
run_meta
  let mut others := #[]
  for (f, statics, cells) in [(``kinds, true, false), (``adders, true, false),
      (``applied, true, false), (``insert, false, true)] do
    let added ← certificates f
    others := others ++ added.filter (certificateOwner? · != some f)
    for (suffix, expected) in [(`refines_initial_statics, statics), (`static_plan, statics),
        (`refines_initial_cells, cells)] do
      unless added.contains (f ++ `certified ++ suffix) == expected do
        throwError "{f}: {suffix} is {if expected then "missing" else "there"}"
  unless others.isEmpty do throwError "no owner: {others}"

/-! ## Static objects beside calls of the tables -/

open CertiLeanCertify in
-- Each claim of these two modules holds for every relation of answers, those that certify adds after the
-- first one too. The claim from the initialized graphs has no premise but the one on the closures of the
-- caller, and the report states it.
run_meta
  let env ← getEnv
  for (f, calls) in [(``labelled, #[]), (``results, #[nestedClosuresPremise])] do
    let ns := f ++ `certified
    for suffix in [`refines, `refines_reached, `refines_built, `refines_initial_statics,
        `refines_graph] do
      let some info := env.find? (ns ++ suffix) | throwError "{f}: {suffix} is missing"
      unless Answers.quantified info.type do throwError "{f}: {suffix} is about one relation"
    unless (claimReport env (ns ++ `refines_graph)).1 == some calls do
      throwError "{f}: the graph claim has the premises {(claimReport env (ns ++ `refines_graph)).1}"
    let claim ← reportedClaim f (ns ++ `refines) (← certificates f)
    unless claim.reported == ns ++ `refines_graph && claim.premises? == some calls do
      throwError "{f}: the report reads {claim.reported} with the premises {claim.premises?}"

/-! ## Reports -/

open CertiLeanCertify in
-- The theorems that give a module that applies closures its claims at other memories have a premise
-- on the calls of the closures of other functions. The report names it for each of them, at one
-- relation for each nesting depth and at one relation for all depths, so no such claim is reported
-- as one without premises.
run_meta
  for (claim, premise) in [
      (``HeaderRouteClosuresModuleCallRefines.staticRuns, nestedClosuresPremise),
      (``HeaderRouteClosuresModuleCallRefines.reachedRuns, nestedClosuresPremise),
      (``HeaderRouteClosuresModuleCallRefines.reachedRuns_uniform, foreignClosuresPremise)] do
    let named := namedRunPremises (← getConstInfo claim).type
    unless named == #[premise] do throwError "{claim}: the report names the premises {named}"

open CertiLeanCertify in
-- `adders` and `applied` take constructor objects and closures, which the memories built from the
-- statics hold. The claim from the static objects takes the place of the one from reached memories,
-- which has the premise that these objects are placed. The premise of `applied` on the calls of closures
-- is in both, and in its claim from the initialized graphs, which holds for every number and every
-- closure of the caller, so the report states that one. `kinds` takes arrays and strings in the elements of its
-- list, which no such memory holds: its report states the claim at any memory, with the one from
-- the statics beside it.
run_meta
  let env ← getEnv
  let premises (claim : Name) := (claimReport env claim).1
  -- The graph supplies the static label and the argument layout. A call through
  -- a closure supplied by the caller still needs the certificate for its body.
  unless premises ``applied.certified.refines_graph == some #[nestedClosuresPremise] do
    throwError "expected exactly the incoming closure premise on the graph claim"
  for (f, calls, held, reads) in [(``kinds, #[], false, `refines),
      (``adders, #[], true, `refines_initial_statics),
      (``applied, #[nestedClosuresPremise], true, `refines_graph)] do
    let ns := f ++ `certified
    let statics := ns ++ `refines_initial_statics
    let added ← certificates f
    let reached := claimTheorem env (ns ++ `refines) (some added)
    unless (claimReportWithReached env reached).2.isSome &&
        premises reached == some (#["StaticValues.PlacedAt caller"] ++ calls) do
      throwError "{f}: {reached} has the premises {premises reached}"
    unless premises statics == some calls && reportedTheorem env reached added == statics do
      throwError "{f}: {statics} has the premises {premises statics}"
    let claim ← reportedClaim f (ns ++ `refines) added
    unless claim.principal == ns ++ `refines && claim.beside? == some reached &&
        claim.others.contains ("initialStatics", statics) &&
        claim.reported == ns ++ reads &&
        (claim.premises? == some calls) == held do
      throwError "{f}: the report reads {claim.reported} with the premises {claim.premises?}, \
        beside {claim.beside?} and {claim.others}"
    -- Only a claim that this certification added counts, and the claim from every memory stays.
    unless reportedTheorem env reached (added.filter (· != statics)) == reached &&
        reportedTheorem env (ns ++ `refines) added == ns ++ `refines do
      throwError "{f}: the report reads {statics}"
    -- Both claims assume the same runs of closures.
    let runs (claim : Name) := do closureRuns? (← getConstInfo claim).type
    unless (← runs statics) == (← runs reached) && (← runs statics).isSome == !calls.isEmpty do
      throwError "{f}: the runs of closures"
  -- `applied` takes a natural and a list of closures. The memories built from the statics exclude large
  -- numbers from the caller and arrays hidden in the closures' environments. The graphs exclude neither.
  let claim ← reportedClaim ``applied ``applied.certified.refines (← certificates ``applied)
  let statics := ``applied.certified.refines_initial_statics
  let restricted ← domainsAt ``applied (← takenBy ``applied) statics
  unless claim.domains.isEmpty && restricted == #[.reachedNumbers, .reachedValues] do
    throwError "applied: the domains {claim.domains.map (·.name)} and {restricted.map (·.name)}"
  -- The report lists the claim from the statics beside the one in front, and its row keeps both domains.
  let verdict : Certified := {
    fragment := "contract", refines := ``applied.certified.refines, returns? := none, axioms := #[]
    kernelHeartbeats := #[] }
  let entry : CertiLeanCertify.Entry := {
    name := ``applied, externs := #[], others := #[], verdict := .certified verdict
    listed := (← rowClaims ``applied verdict (← certificates ``applied) none).listed }
  let rows ← ofExcept ((entry.json false).getObjValAs? (Array Json) "listedClaims")
  let row? := rows.find? fun row => (row.getObjValAs? String "theorem").toOption == some statics.toString
  let domains? := row?.bind fun row => (row.getObjValAs? (Array String) "argumentDomains").toOption
  unless domains? == some (restricted.map (·.name)) do
    throwError "applied: the report lists {statics} with the domains {domains?}"
  -- A function with a once cell has no such claim.
  let claim ← reportedClaim ``insert ``insert.certified.refines (← certificates ``insert)
  unless claim.reported == ``insert.certified.refines_initial_cells do
    throwError "insert: the report reads {claim.reported}"

/--
info: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract, from the initial memory of the program, which holds the static objects that the closed terms of the module read, and from every memory reached from it by emitted closure placements and constructor objects, each with all its scalar and size_t fields set by the setters of lean.h right after its allocation, to any values (StaticPlan.Built); nothing is claimed from another memory
-/
#guard_msgs in
run_meta
  logInfo (CertiLeanCertify.claimReport (← getEnv) ``kinds.certified.refines_initial_statics).2

-- The line and the JSON of the report name the claim when the report reads it.
run_meta
  let statics := ``adders.certified.refines_initial_statics
  let entry : CertiLeanCertify.Entry := {
    name := ``adders, externs := #[], others := #[], staticClaim? := some statics
    verdict := .certified {
      fragment := "contract", refines := ``adders.certified.refines, returns? := none, axioms := #[]
      kernelHeartbeats := #[] } }
  let theorems ← ofExcept ((entry.json false).getObjValAs? (Array String) "theorems")
  unless theorems == #[``adders.certified.refines, statics].map toString &&
      (entry.line.splitOn s!", {statics} ").length == 2 do
    throwError "{theorems}\n{entry.line}"

-- A checked plan supplies placement for the same world. The ordinary claim
-- remains open to callbacks outside this world and keeps its premise.
run_cmd Elab.Command.liftTermElabM do
  let ns := ``applied ++ `localWorld
  discard <| RouteWorld.localClaims ``applied ns ``applied.certified.refines
  RouteWorld.callerClaim ns ``applied.certified.refines_graph true
  RouteWorld.callerClaim ns ``applied.certified.refines_built false
  RouteWorld.staticClaim ns ``applied.certified.refines_initial_statics
  let (role, reached) ← RouteWorld.sharedCaller ns (ns ++ `refines_world)
  let env ← getEnv
  let premises := fun n => (CertiLeanCertify.claimReport env n).1
  unless role == "closureWorldReached" && premises reached == some #["StaticValues.PlacedAt caller"] &&
      premises (ns ++ `program_runs) == some #["StaticValues.PlacedAt caller"] &&
      premises (ns ++ `graph_runs) == some #[] &&
      premises (ns ++ `static_runs) == some #[] &&
      premises ``applied.certified.refines_initial_statics == some #[CertiLeanCertify.nestedClosuresPremise] do
    throwError "unexpected static world premises"

#assert_axioms applied.localWorld.static_runs applied.localWorld.graph_runs applied.localWorld.held_runs

-- The same when the claims hold for every relation of answers.
run_cmd Elab.Command.liftTermElabM do
  let ns := ``results ++ `localWorld
  discard <| RouteWorld.localClaims ``results ns ``results.certified.refines
  RouteWorld.callerClaim ns ``results.certified.refines_graph true
  RouteWorld.callerClaim ns ``results.certified.refines_built false
  RouteWorld.staticClaim ns ``results.certified.refines_initial_statics
  let env ← getEnv
  for suffix in [`graph_runs, `static_runs] do
    unless (CertiLeanCertify.claimReport env (ns ++ suffix)).1 == some #[] do
      throwError "{suffix}: {(CertiLeanCertify.claimReport env (ns ++ suffix)).1}"

#assert_axioms results.localWorld.static_runs results.localWorld.graph_runs results.localWorld.held_runs

end CertiLeanTest.Certify.StaticInitial
