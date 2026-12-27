/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLeanCertify.Report

/-! Test the choice of a counted claim beside a conditional verdict. -/

namespace CertiLeanTest.Certify.Conditional

open Lean Elab Command CertiLean.Tactic CertiLean.Tactic.Certify CertiLeanCertify

/-- Check both proofs of `id`, a declaration of this module or of an imported one, and print which theorem supplies the
report's premises. -/
elab "check_conditional " id:ident keep:("keepApplied")? : command => do
  let names ← liftTermElabM do
    let f ← realizeGlobalConstNoOverload id
    let before ← getEnv
    let action : DecisionM Certified := do
      let recording ← if (before.getModuleIdxFor? f).isSome then
          pure (← addRecorded (← Imported.recordImported #[f]) (f ++ `certified.record)).2
        else pure (← prepareDeclaration f).2.1
      let stage ← if keep.isSome then do
          let seen : Verdict.Last.Seen ← IO.mkRef []
          Verdict.Last.see (some seen) .applied
          Verdict.Last.seeUnless (some seen) .counted fun _ => CountedRoute.untaken? f recording []
          pure (Verdict.Last.Stage.passes seen true)
        else pure .whole
      certifyRecorded f recording (← constructorCounts f) (← optionParameter f)
        (stage := stage) (retry := retryConditional f)
    let .ok verdict ← action.run | throwError "rejected {f}"
    let added := addedTheorems before (← getEnv)
    let claim ← reportedClaim f verdict.refines added
    let ns := f ++ `certified
    let some reached := (reachedNames (ns ++ `refines_counted)).find? added.contains
      | throwError "missing counted claim"
    let some premises := claim.premises? | throwError "unclassified"
    logInfo m!"{claim.reported.replacePrefix ns .anonymous}, {premises.size} premises"
    -- Keep auditing the representation theorem when the counted proof moves to the front.
    let typed := ns ++ `typed_reached_assumed
    let extra := if added.contains typed && claim.reported == reached then [typed] else []
    return ([verdict.refines, reached, claim.reported] ++ extra).eraseDups.toArray
  Axioms.assertAxioms names Axioms.defaultAllowed

def enabled : Std.Format.FlattenAllowability → Bool
  | .allow true => true
  | _ => false

/--
info: refines_counted_reached_complete, 0 premises
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional enabled

/-- The argument can hold a value of any type, and a constructor image holds only constructor objects and small numbers. So the
claim on images (`refines_counted_images`) has a domain, and it does not take the place of the first claim. -/
def result : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

/--
info: refines, 3 premises
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional result

/--
info: [imageValues], premises at an array: [every argument is built from constructor objects, boxed scalars and numbers that fit into a tagged word (ImageArguments)]
-/
#guard_msgs in
run_elab do
  let env ← getEnv
  let claim := ``result.certified.refines_counted_images
  let some form := (env.find? claim).bind (claimFormOf? env claim ·.type) | throwError "unclassified"
  let domains ← domainsAt ``result (← takenBy ``result) claim
  logInfo m!"{domains.map ArgumentDomain.name}, premises at an array: {(form.withTaken .arrays).premises}"

/-! With the claims at the heaps that a caller builds, `Prod.swap` has a claim on graphs of objects of every kind. It covers a
pair of arrays, and the claim on images does not. So the graph claim stays in front. -/

/--
info: refines_graph, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option certified.callerHeaps true in
check_conditional Prod.swap

/-- A list eliminator with an optional representation claim. -/
def first? : List α → Option α
  | [] => none
  | x :: _ => some x

/--
info: refines_counted_reached, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional first?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms first?.certified.refines_counted_source

/-- info: some ([]) [] -/
#guard_msgs in
run_elab do
  let env ← getEnv
  let name := ``first?.certified.refines_counted_source
  logInfo m!"{claimPremises env name} {claimAssumptions env [name]}"

/-- The original caller, program and runtime are unchanged. The new proof
needs no information from the representation hypothesis. -/
example : type_of% @first?.certified.typed_reached_assumed :=
  CertiLean.EndToEnd.CountedReachedRuns.mono first?.certified.refines_header
    (fun _ _ _ => trivial)

/-- info: some ([]) [] -/
#guard_msgs in
run_elab do
  let env ← getEnv
  let name := ``first?.certified.refines_header
  logInfo m!"{claimPremises env name} {claimAssumptions env [name]}"

/-- Whether a number is at most an optional bound: `Nat.decLe` in an arm of the match. -/
def withinBound : Option Nat → Nat → Bool
  | none, _ => true
  | some bound, n => n ≤ bound

/--
info: refines_counted_reached, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional withinBound

/-- The counted certificate gives the claim on the original runtime also when the module compares
numbers (`headerReplay`): the contracts of the comparisons are those of the original claim. -/
example : type_of% @withinBound.certified.typed_reached_assumed :=
  CertiLean.EndToEnd.CountedReachedRuns.mono withinBound.certified.refines_header
    (fun _ _ _ => trivial)

/-- The source default arm does not bound the tag of the argument. -/
def detectsIdent : Lean.Syntax → Bool
  | .ident .. => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean detectsIdent

open CertiLean.EndToEnd.EntrySwitch CertiLean.CompCert.V318.Concrete.Runtime in

/-- Every typed caller is still covered by the layout-independent proof. -/
example : type_of% @detectsIdent.certified.typed_assumed :=
  TypedModuleCallRefines.assumed
    (ShapedCallRefines.typed detectsIdent.certified.types detectsIdent.certified.types_covers
      (TagRuns.shaped detectsIdent.certified.refines_tag
        (shapes := detectsIdent.certified.shapes) rfl))

/-- A pair of numbers in `BaseIO`. The C file holds it as a static object, and the only parameter is void. -/
def constantPair : BaseIO (Nat × Nat) := pure (1, 2)

-- The claim from the initial memory passes the C function no argument at the void parameter.
/--
info: refines_counted_initial_statics, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional constantPair

/-- A match on a number that calls a function of the caller on an array in each arm. -/
def onArray (n : Nat) (xs : Array Nat) (zero : Array Nat → Nat) (succ : Nat → Array Nat → Nat) : Nat :=
  match n with
  | 0 => zero xs
  | n + 1 => succ n xs

-- The first claim has premises on the memory of the caller. It also assumes that the calls of these functions run,
-- which the report has only in `closuresRun`. The claim on every graph of the caller has this as its only premise,
-- and its memories can hold the array. So that claim is reported.
/--
info: refines_graph, 1 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option certified.callerHeaps true in
check_conditional onArray

/-! A function on a string has a claim without a premise only under the assumption on the objects of its arguments.
The claim of the counted route from every finite graph of objects has neither, so the report takes that one. The
claim with the assumption stays in the report, which says of each theorem what it assumes. -/

/-- The number of bytes of a string. -/
def bytes (text : String) : Nat := text.utf8ByteSize

/--
info: refines_graph, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option certified.callerHeaps true in
check_conditional bytes

/-! The older closure claims have two conditions on the arguments of a call inside their definitions. An argument on
which a `cases` branches is a boxed tag or a constructor object (`ObjectTagDiscriminant`). A function that an arm
releases has another reference (`SharedValues`), which no object at the reached memories has
(`EndToEnd.ClosureEntryReached.sharedValues_noObject`). The report states both as premises, so it also asks for the
claims of the counted route. These have neither condition, and one of them comes first. -/

/-- A function of the caller on the value of an option. The arm of `none` releases the function. -/
def onValue (x : @& Option Nat) (f : Nat → Option Nat) : Option Nat :=
  match x with
  | none => none
  | some a => f a

/-- The value of an option, or what a function of the caller returns. The arm of `some` releases the function. -/
def orCompute (x : Option Nat) (compute : Unit → Option Nat) : Option Nat :=
  match x with
  | some a => some a
  | none => compute ()

/-- Certify `f` as the program does and check that the older claim `f.certified.refines` states both conditions, that
the claim in front has neither, and that the report lists the older one. -/
elab "check_branch_conditions " id:ident : command => do
  let names ← liftTermElabM do
    let f ← realizeGlobalConstNoOverload id
    let before ← getEnv
    let action : DecisionM Certified := do
      certifyRecorded f (← prepareDeclaration f).2.1 (← constructorCounts f) (← optionParameter f)
        (retry := retryConditional f)
    let .ok verdict ← action.run | throwError "rejected {f}"
    let env ← getEnv
    let older := f ++ `certified.refines
    let conditions := [discriminantsPremise, sharedPremise]
    let some premises := claimPremises env older | throwError "certify does not classify {older}"
    unless conditions.all premises.contains do
      throwError "the premises {premises} of {older} lack one of the conditions on the arguments"
    let claim ← reportedClaim f verdict.refines (addedTheorems before env)
    let some front := claim.premises? | throwError "certify does not classify {claim.reported}"
    if conditions.any front.contains then
      throwError "{claim.reported} is in front with the premises {front}"
    unless claim.principal == older || claim.beside? == some older || claim.others.any (·.2 == older) do
      throwError "the report does not list {older}"
    return #[older, claim.reported]
  Axioms.assertAxioms names Axioms.defaultAllowed

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
check_branch_conditions onValue

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
check_branch_conditions orCompute

/-- The entry of the report for `f`, with the claims beside the one that gives the verdict if `listed`. -/
def entryOf (f : Name) (listed : Bool) : MetaM Entry := do
  let env ← getEnv
  let certified := f ++ `certified
  let generated := (certificateSuffixes.map (certified ++ ·)).toArray.filter env.contains
  let claim ← reportedClaim f (certified ++ `refines) generated
  let roles := listedRoles (("refines", claim.principal) :: claim.beside?.toList.map ("reached", ·) ++ claim.others)
    claim.reported
  return {
    name := f, externs := #[], others := #[], reported? := claim.reported
    verdict := .certified {
      fragment := "", refines := claim.principal, returns? := none, axioms := #[], kernelHeartbeats := #[] }
    listed := ← if listed then listClaims f claim.takes roles else pure #[]
    assumptions := claimAssumptions env [claim.reported]
    otherAssumptions := assumingClaims env (generated.toList.filter (· != claim.reported)) }

/-- Print what the plain report of `entry` and its JSON report say of stated assumptions. -/
def printAssumptions (entry : Entry) : MetaM Unit := do
  let print (text : String) := IO.println (text.replace "CertiLeanTest.Certify.Conditional." "")
  let field (json : Json) (name : String) : String :=
    s!"{name}: {((json.getObjVal? name).toOption.map (·.compress)).getD "no field"}"
  for line in entry.claimText ++ entry.listedLines do
    if (line.splitOn "assumption").length > 1 then print line
  let json := entry.json false
  print s!"{field json "reported"}, {field json "assumptions"}, {field json "otherAssumptions"}"
  for claim in ((json.getObjVal? "listedClaims").toOption.bind (·.getArr?.toOption)).getD #[] do
    if (claim.getObjVal? "assumptions") matches .ok _ then
      print s!"{field claim "theorem"}, {field claim "assumptions"}"

/--
info:     reached assumption: CertiLean.EndToEnd.ArgumentObjectsRepresented
reported: "bytes.certified.refines_graph", assumptions: no field, otherAssumptions: no field
theorem: "bytes.certified.refines_assumed", assumptions: ["CertiLean.EndToEnd.ArgumentObjectsRepresented"]
-/
#guard_msgs (whitespace := exact) in
#eval do printAssumptions (← entryOf ``bytes true)

-- A theorem that is no claim of the list is named.
/--
info:   assumption of bytes.certified.refines_assumed: CertiLean.EndToEnd.ArgumentObjectsRepresented
reported: "bytes.certified.refines_graph", assumptions: no field, otherAssumptions: [{"assumptions":["CertiLean.EndToEnd.ArgumentObjectsRepresented"],"theorem":"bytes.certified.refines_assumed"}]
-/
#guard_msgs (whitespace := exact) in
#eval do printAssumptions (← entryOf ``bytes false)

/-! The same holds for a match with a default arm on an object. The claim of the counted route reads there only tags
below `2 ^ 32`, and no inductive type has more constructors. The report states this bound as a domain and keeps the
claim with the assumption, which has no bound. -/

/-- A type with three constructors. -/
inductive Shade
  | light (n : Nat)
  | dark (n : Nat)
  | mixed (left right : Shade)

/-- The left part of a mixed shade, and any other shade itself: one arm for two constructors. -/
def leftmost : Shade → Shade
  | .mixed left _ => left
  | shade => shade

/--
info: refines_graph, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option certified.callerHeaps true in
check_conditional leftmost

/-- info: true -/
#guard_msgs in
#eval return defaultArmDomains (← getEnv) [``leftmost.certified.refines_graph] == #[defaultArmDomain] &&
  defaultArmDomains (← getEnv) [``leftmost.certified.typed_reached_assumed] == #[]

/-! A partial application that introduces a read only when its body joins the module. -/

/-- The list in one arm is a static object. -/
@[noinline] def staticTail (xs : List Nat) (n : Nat) : List Nat :=
  if n == 0 then [1, 2] else n :: xs

/-- This function passes a closure but reads no closed term itself. -/
@[noinline] def partialTail (f : (Nat → List Nat) → List Nat) (xs : List Nat) : List Nat :=
  f (staticTail xs)

/-- The earlier pass certifies this call under a premise on the closure of `staticTail`. -/
def useTail (f : (Nat → List Nat) → List Nat) (xs : List Nat) : List Nat :=
  partialTail f xs

/--
info: refines_graph, 1 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option certified.callerHeaps true in
check_conditional useTail

/-- A closure with no static objects needs the earlier proof to be requested explicitly. -/
@[noinline] def plainTail (xs : List Nat) (n : Nat) : List Nat :=
  if n == 0 then xs else n :: xs

/-- This function passes a closure but reads no closed term itself. -/
@[noinline] def passPlain (f : (Nat → List Nat) → List Nat) (xs : List Nat) : List Nat :=
  f (plainTail xs)

/-- The earlier pass certifies this call under a premise on the closure of `plainTail`. -/
def usePlain (f : (Nat → List Nat) → List Nat) (xs : List Nat) : List Nat :=
  passPlain f xs

/--
info: refines_graph, 1 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option certified.callerHeaps true in
check_conditional usePlain keepApplied

-- Keep the original claim. The new proof covers the closure built here and
-- still asks the caller for the runs of the argument closure.
run_elab do
  let env ← getEnv
  for ns in [``useTail ++ `certified, ``usePlain ++ `certified] do
    let some old := env.find? (ns ++ `refines) | throwError "missing original proof"
    unless (leadingBinders old.type).any fun (_, type) =>
        type.isAppOf ``CertiLean.EndToEnd.Closing.BuiltClosuresRun do
      throwError "expected the earlier claim with a premise on the built closure"
    unless claimPremises env (ns ++ `refines_graph) == some #[nestedClosuresPremise] do
      throwError "expected only the premise on the argument closure"

end CertiLeanTest.Certify.Conditional
