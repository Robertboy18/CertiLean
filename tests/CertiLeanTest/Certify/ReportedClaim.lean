/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Report

/-!
# Tests for the claim that the report puts first

A certified function can have several claims: at any memory of a caller that meets some premises, at
every memory reached from the initial memory by the steps of `ReachedFrom` (closures and constructor
objects), and from the start of the program only. `CertiLeanCertify.reportedClaim` decides which of
them the report puts first, which one gives it the premises and the scope, and which ones it lists
beside it. A claim without premises is reported as one only when its memories can hold what the
function takes. `stated` prints the lines of the plain report for these claims.

* A function that takes an array, a string, a thunk, a task or a mutable reference is reported with
  the premises of its claim at any memory. The report lists the reached claim beside it, with its
  scope: `Row.first`, and `applyTo`, which calls a closure.
* `nanoseconds` takes a pair and reads a once cell. The principal claim of its decision is from the
  filled cells of an initial memory, which holds no pair of a caller. The report puts the claim at
  any memory first and lists that one as `start`.
* `labelled` keeps its claim at startup and gains one after the caller allocates the array.
  Only the startup claim has the premise. `greeting` takes a borrowed number, which is no object: it
  keeps its claim from the start without a premise.
* The claim after allocations of a caller (`refines_caller`) asks that the blocks of the initial memory
  are as they were there. The report names this with the memories of the claim, for `labelled` and for
  `greeting`. It has no domain, since the caller can also have allocated a big number.
* `firstOf` takes a value of a type variable. It keeps its claim at the reached memories, with the
  domain `reachedValues`. `applyAt` takes a function value and a number, and has both domains.
  `twice` takes a number too, but its claim is at every memory, big numbers included, so it has no
  domain. The separate built claim keeps its own layout restrictions.
-/

namespace CertiLeanTest.Certify.ReportedClaim

open Lean CertiLeanCertify
open CertiLean.Tactic.Certify (certificateSuffixes)

/-- The lines of the plain report about the claims of `f`, when the principal claim of its decision
is `f.certified.principal`: the claim that the report puts first and the one that it reads
(`reportedClaim`), its premises, domains and memories, and the other claims with theirs. A line is cut
at 100 characters. -/
def stated (f : Name) (principal : Name := `refines) : MetaM Unit := do
  let env ← getEnv
  let certified := f ++ `certified
  let generated := (certificateSuffixes.map (certified ++ ·)).toArray.filter env.contains
  let claim ← reportedClaim f (certified ++ principal) generated
  let others := claim.beside?.toList.map ("reached", ·) ++ claim.others
  let listed := listedRoles (("refines", claim.principal) :: others) claim.reported
  let entry : Entry := {
    name := f, externs := #[], others := #[]
    verdict := .certified {
      fragment := "", refines := claim.principal, returns? := none, axioms := #[]
      kernelHeartbeats := #[] }
    premises := claim.premises?.getD #[], classified := claim.premises?.isSome
    domains := claim.domains.map (·.text), argumentDomains := claim.domains
    level1Scope := claim.scope, reachedMemories? := claim.memories?
    listed := ← listClaims f claim.takes listed (others.map (·.2)).contains }
  let short (name : Name) := name.replacePrefix certified .anonymous
  let cut (line : String) := if line.length ≤ 100 then line else (line.take 97).toString ++ "..."
  let lines := #[s!"first {short claim.principal}, read {short claim.reported}"] ++
    entry.claimText ++ entry.listedLines
  IO.println ("\n".intercalate (lines.toList.map cut))

/-! ## Values of a type variable, function values and numbers -/

/-- The first of two values. -/
def firstOf {α β : Type} (x : α) (_ : β) : α := x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstOf

/--
info: first refines, read refines_reached
  domain: reachedValues: a value of a type variable and a function value that the function takes ...
  scope: EndToEnd.dispatcher, from every memory reached from the initial memory by emitted closur...
  reached: ClosureEntryReached
  other memories: CountsReady entry
  refines claim: CertiLeanTest.Certify.ReportedClaim.firstOf.certified.refines
    refines premise: CountsReady entry
-/
#guard_msgs in
#eval stated ``firstOf

/-- A number twice. -/
def twice (n : Nat) : Nat := n + n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twice

/--
info: first refines, read refines
  scope: EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contrac...
  digits claim: CertiLeanTest.Certify.ReportedClaim.twice.certified.refines_digits
    digits premise: MpzTied caller
    digits scope: LP64 dispatcher projection identifiers and the Nat arithmetic family, for every...
  built claim: CertiLeanTest.Certify.ReportedClaim.twice.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``twice

/-- A call of a function of the caller on a number. -/
def applyAt (f : Nat → Nat) (n : Nat) : Nat := f n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyAt
#assert_axioms applyAt.certified.refines applyAt.certified.total applyAt.certified.refines_direct_built

/--
info: first refines, read refines
  domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int from -2^31 to 2^...
  domain: reachedValues: a value of a type variable and a function value that the function takes ...
  scope: runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend, ...
  reached: the call runs from every memory reached from the initial memory by emitted closure pla...
  reached: ClosureEntryReached
  other memories: CountsReady entry, EmbeddedClosureHeapRelation caller
  directApplications claim: CertiLeanTest.Certify.ReportedClaim.applyAt.certified.refines_direct
    directApplications domain: reachedNumbers: a Nat that the function takes is below 2^63 and an...
    directApplications domain: reachedValues: a value of a type variable and a function value tha...
    directApplications premise: The code map gives a pointer for every name, including closures s...
    directApplications scope: runtime CertiLean.CompCert.V318.Concrete.Runtime.directApplicationR...
  directBuiltApplications claim: CertiLeanTest.Certify.ReportedClaim.applyAt.certified.refines_di...
    directBuiltApplications premise: CountsReady entry
    directBuiltApplications premise: MpzTied caller (every big number has its value and its heade...
    directBuiltApplications premise: EmbeddedClosureHeapRelation caller (every closure is at its ...
    directBuiltApplications premise: RouteForeignDirect calls (at each depth, supplied calls retu...
    directBuiltApplications premise: The code map gives a pointer for every name, including closu...
    directBuiltApplications scope: every runtime with the data layers of the generated main (EndT...
  built claim: CertiLeanTest.Certify.ReportedClaim.applyAt.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built premise: CodePointers program context codes
    built premise: ArgumentClosuresRun calls (at each nesting depth of closure calls, every call ...
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``applyAt

/-! ## Functions that take an array -/

/-- A row of a table. -/
structure Row where
  /-- The cells. -/
  cells : Array Nat
  /-- The place of the row. -/
  place : Nat

/-- The cells of a row. -/
def Row.first (row : Row) : Array Nat := row.cells

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Row.first
#assert_axioms Row.first.certified.refines
#assert_axioms Row.first.certified.total

/--
info: first refines, read refines
  premise: CountsReady entry
  scope: runtime CertiLean.EndToEnd.Closing.Input.headerRuntime
  reached claim: CertiLeanTest.Certify.ReportedClaim.Row.first.certified.refines_reached
    reached premise: CountsReady entry
    reached scope: runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reac...
  built claim: CertiLeanTest.Certify.ReportedClaim.Row.first.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``Row.first

/-- A call of a function of the caller on an array. -/
def applyTo (f : Array Nat → Nat) (xs : Array Nat) : Nat := f xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTo
#assert_axioms applyTo.certified.refines applyTo.certified.total applyTo.certified.refines_direct_built

/--
info: first refines, read refines
  premise: CountsReady entry
  premise: EmbeddedClosureHeapRelation caller
  scope: runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend, ...
  reached: the call runs from every memory reached from the initial memory by emitted closure pla...
  reached: ClosureEntryReached
  other memories: CountsReady entry, EmbeddedClosureHeapRelation caller
  directApplications claim: CertiLeanTest.Certify.ReportedClaim.applyTo.certified.refines_direct
    directApplications premise: CountsReady entry
    directApplications premise: EmbeddedClosureHeapRelation caller
    directApplications premise: The code map gives a pointer for every name, including closures s...
    directApplications scope: runtime CertiLean.CompCert.V318.Concrete.Runtime.directApplicationR...
  directBuiltApplications claim: CertiLeanTest.Certify.ReportedClaim.applyTo.certified.refines_di...
    directBuiltApplications premise: CountsReady entry
    directBuiltApplications premise: MpzTied caller (every big number has its value and its heade...
    directBuiltApplications premise: EmbeddedClosureHeapRelation caller (every closure is at its ...
    directBuiltApplications premise: RouteForeignDirect calls (at each depth, supplied calls retu...
    directBuiltApplications premise: The code map gives a pointer for every name, including closu...
    directBuiltApplications scope: every runtime with the data layers of the generated main (EndT...
  built claim: CertiLeanTest.Certify.ReportedClaim.applyTo.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built premise: CodePointers program context codes
    built premise: ArgumentClosuresRun calls (at each nesting depth of closure calls, every call ...
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``applyTo

/-! ## Claims from the start of the program -/

/-- A string, whatever the number. -/
def greeting (_ : @& Nat) : String := "hello"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean greeting
#assert_axioms greeting.certified.refines greeting.certified.total

/--
info: first refines, read refines
  domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int from -2^31 to 2^...
  scope: EndToEnd.dispatcher at the initial memory
  built claim: CertiLeanTest.Certify.ReportedClaim.greeting.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built premise: StaticValues.PlacedAt caller
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``greeting

/--
info: first refines_caller, read refines_caller
  scope: EndToEnd.dispatcher after caller allocations extending the initialized world, with all o...
  reached: PreservesExistingBlocks
  other memories: start.Extends allocation, initial.PreservesExistingBlocks entry
  general claim: CertiLeanTest.Certify.ReportedClaim.greeting.certified.refines
    general domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int from -...
    general scope: EndToEnd.dispatcher at the initial memory
  built claim: CertiLeanTest.Certify.ReportedClaim.greeting.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built premise: StaticValues.PlacedAt caller
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``greeting `refines_caller

/-- A name and an array. -/
def labelled (cells : Array Nat) : String × Array Nat := ("cells", cells)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean labelled

/--
info: first refines, read refines
  premise: only from the start of the program (its initial memory, or after its initializers), be...
  scope: EndToEnd.dispatcher at the initial memory
  built claim: CertiLeanTest.Certify.ReportedClaim.labelled.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built premise: StaticValues.PlacedAt caller
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``labelled

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms labelled.certified.refines labelled.certified.refines_caller

/--
info: first refines_caller, read refines_caller
  scope: EndToEnd.dispatcher after caller allocations extending the initialized world, with all o...
  reached: PreservesExistingBlocks
  other memories: start.Extends allocation, initial.PreservesExistingBlocks entry
  general claim: CertiLeanTest.Certify.ReportedClaim.labelled.certified.refines
    general premise: only from the start of the program (its initial memory, or after its initial...
    general scope: EndToEnd.dispatcher at the initial memory
  built claim: CertiLeanTest.Certify.ReportedClaim.labelled.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built premise: StaticValues.PlacedAt caller
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``labelled `refines_caller

/-- The nanoseconds of a time in seconds and nanoseconds. -/
def nanoseconds (time : Int × Int) : Int := time.1 * 1000000000 + time.2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nanoseconds

-- The stores supply the warm cells. Keep both general claims with their premises.
/--
info: first refines_initial_cells, read refines_initial_cells_reached
  domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int from -2^31 to 2^...
  scope: generated-main data runtime with the assumed big-number contracts and the Int arithmetic...
  refines claim: CertiLeanTest.Certify.ReportedClaim.nanoseconds.certified.refines_initial_cells
    refines domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int from -...
    refines premise: only from the start of the program (its initial memory, or after its initial...
  general claim: CertiLeanTest.Certify.ReportedClaim.nanoseconds.certified.refines
    general premise: OnceStatics.Warm caller
    general premise: CountsReady entry
    general premise: countedBigArguments caller arguments
    general scope: generated-main data runtime with the assumed big-number contracts and the Int ...
  generalReached claim: CertiLeanTest.Certify.ReportedClaim.nanoseconds.certified.refines_reached
    generalReached domain: reachedNumbers: a Nat that the function takes is below 2^63 and an Int...
    generalReached premise: OnceStatics.Warm caller
    generalReached scope: generated-main data runtime with the assumed big-number contracts and t...
  built claim: CertiLeanTest.Certify.ReportedClaim.nanoseconds.certified.refines_built
    built domain: builtMemories: HeapHeld need codes strings reserved allocation state memory, wi...
    built premise: OnceStatics.Warm caller
    built scope: every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)...
-/
#guard_msgs in
#eval stated ``nanoseconds `refines_initial_cells

/-- An enum selects between two kinds of graph objects. -/
def objects (b : Bool) (_ : match b with | true => Array Nat | false => String) : Unit := ()

/-- One branch needs a task, which the graph construction cannot supply. -/
def withTask (b : Bool) (_ : match b with | true => String | false => Task Nat) : Unit := ()

run_meta do
  unless ← graphArguments ``objects do throwError "expected both branches to admit graphs"
  if ← graphArguments ``withTask then throwError "a task escaped the graph argument check"

end CertiLeanTest.Certify.ReportedClaim
