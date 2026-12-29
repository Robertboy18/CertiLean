/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Evaluation.WordRun
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Everywhere
import CertiLean.Tactic.Certify.Report.Claim.Form

/-! # Natural literals of 64 bits on the counted route

`RouteWitness.plainCheck` takes `let x := n` for `2 ^ 32 ≤ n < 2 ^ 63` when the program has the inline function
`lean_uint64_to_nat`. The linked programs of `Config.WordLinked` have it, and so has the program of an input with
`Closing.Input.withWords`, which certify uses for a module with such a literal.
-/

namespace CertiLeanTest.Certify.RouteWord

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime

private def x : FVarId := ⟨`x⟩
private def literal (type : Expr) (n : Nat) : Code .impure :=
  .let ⟨x, `x, type, .lit (.nat n)⟩ (.return x)

section Check

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {header : Program.HeaderBoundary}
  {primitives : CertiLean.Runtime.Primitives}
  (profile : RouteProfile program runtime ids header primitives)
  (callee : JoinedCallee program runtime)

/-- Both ends of the range pass the check. -/
example (words : profile.words.isSome = true) (literals : profile.literal.isSome = true) :
    (RouteWitness.plainCheck profile callee false false false
        (literal ImpureType.tobject (2 ^ 32)) &&
      RouteWitness.plainCheck profile callee false false false
        (literal ImpureType.tobject (2 ^ 63 - 1))) = true := by
  simp only [RouteWitness.plainCheck, literal, words, literals]
  decide

/-- A smaller literal is a call of `lean_unsigned_to_nat`, which the body validator takes. -/
example : RouteWitness.plainCheck profile callee false false false
    (literal ImpureType.tobject (2 ^ 32 - 1)) = false := by
  cases words : profile.words.isSome <;> cases literals : profile.literal.isSome <;>
    simp only [RouteWitness.plainCheck, literal, words, literals] <;> decide

/-- From `2 ^ 63` on the function allocates a big number, which the node does not take. -/
example : RouteWitness.plainCheck profile callee true true true
    (literal ImpureType.tobject (2 ^ 63)) = false := by
  cases words : profile.words.isSome <;> cases literals : profile.literal.isSome <;>
    simp only [RouteWitness.plainCheck, literal, words, literals] <;> decide

/-- Without the function in the program the node is rejected. -/
example (words : profile.words.isSome = false) : RouteWitness.plainCheck profile callee true true true
    (literal ImpureType.tobject (2 ^ 32)) = false := by
  simp only [RouteWitness.plainCheck, literal, words, Bool.false_and]

end Check

/-- A linked program whose file calls `lean_uint64_to_nat` meets the premise of the node. -/
example {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}
    (linked : Config.WordLinked
      (Config.mk LP64ClightContext.context rfl HeaderStage.clight1 initializers main) e)
    (valid : e.Valid (Config.mk LP64ClightContext.context rfl HeaderStage.clight1 initializers main) r)
    (needed : WordBoundary.demanded
      (e.fileUnit (Config.mk LP64ClightContext.context rfl HeaderStage.clight1 initializers main)) = true) :
    Nonempty (WordProgramBoundary linked.program) :=
  linked.programBoundary valid needed

/-! ## Certificates -/

/-- The nanoseconds of `days` days. The factor is a constant object of the C file. Its initializer calls
`lean_uint64_to_nat`, and then `lean_nat_to_int`, which allocates a big number. -/
def nanoseconds (days : Int) : Int := days * 86400000000000

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nanoseconds

-- The initializer runs in the source and in C from the initial memory, so nothing is assumed of the constant.
example := (nanoseconds.certified.refines_initial_cells :
  ∀ base, RouteRuntime nanoseconds.certified.again.program base .none
    (CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.family.entries ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry) →
    CountedEvaluatedCellRuns base _ _ _ _ _ _ nanoseconds.certified.once_units _ _ _ _ _ _ _ _)

/-- The first number of a list moved by `2 ^ 40`: a literal in the body of the function, after a match that drops. -/
def farther : List Nat → List Nat
  | [] => []
  | n :: rest => (n + 1099511627776) :: rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean farther

example := (farther.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries))

-- The programs of both claims have the function that the literals call. The claim after the initializer is of the
-- second decision on `nanoseconds` (`certifyRecordedCostingWithMembers`), which has its own input.
example : nanoseconds.certified.again.input.DefinesWords := Closing.Input.definesWords_withWords _ _ _
example : farther.certified.input.DefinesWords := Closing.Input.definesWords_withWords _ _ _

/-- Both ends of the range, each in an arm: `2 ^ 32` and `2 ^ 63 - 1`. -/
def ends (low : Bool) : List Nat → List Nat
  | [] => []
  | n :: rest => (if low then n + 4294967296 else n + 9223372036854775807) :: rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ends

example := (ends.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries))
example : ends.certified.input.DefinesWords := Closing.Input.definesWords_withWords _ _ _

/-- One item to the front: a function without such a literal. -/
def onto (n : Nat) (rest : List Nat) : List Nat := n :: rest

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean onto
#assert_axioms onto.certified.refines
#assert_axioms onto.certified.total

-- The scope in the report names both entries for a claim about such a program, none for another.
run_meta do
  let env ← getEnv
  let entries := [
    "in the program of the C file and the inline function lean_uint64_to_nat of lean.h",
    "and the declaration of lean_big_uint64_to_nat"]
  let named (claim : Name) := entries.filter fun entry =>
    ((CertiLeanCertify.claimReport env claim).2.splitOn entry).length == 2
  for claim in [``farther.certified.refines, ``farther.certified.refines_trees,
      ``nanoseconds.certified.refines_initial_cells] do
    unless named claim == entries do
      throwError "{claim}: {(CertiLeanCertify.claimReport env claim).2}"
  for claim in [``onto.certified.refines, ``onto.certified.refines_trees] do
    unless (named claim).isEmpty do throwError "{claim}: a program without the two entries"

/-! ## The claims in larger programs -/

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere farther

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere onto

-- These claims are about the programs that contain the program of the certificate. For `farther` it has the function
-- beside the C file, for `onto` it is the C file.
example : farther.certified.worlds.input.DefinesWords := Closing.Input.definesWords_withWords _ _ _
example : onto.certified.worlds.input.whole = onto.certified.worlds.input.file := rfl

-- The docstring of each of these claims says which program it is.
run_meta do
  let env ← getEnv
  let within := "every program that contains the program of its certificate"
  let file := "The program of the certificate is its C file."
  let words := "The program of the certificate is its C file together with the inline function `lean_uint64_to_nat` of \
    `lean.h`, which its natural literals from `2 ^ 32` on call, and the declaration of `lean_big_uint64_to_nat`."
  for (ns, program) in [(`CertiLeanTest.Certify.RouteWord.farther.certified.worlds, words),
      (`CertiLeanTest.Certify.RouteWord.onto.certified.worlds, file)] do
    for claim in [`refines_in, `refines_over_worlds, `certified_in, `body_ready_everywhere] do
      let some doc ← findDocString? env (ns ++ claim) | throwError "{ns ++ claim}: no docstring"
      unless (doc.splitOn within).length == 2 && doc.trimAsciiEnd.toString.endsWith program do
        throwError "{ns ++ claim}: {doc}"

#assert_axioms LocatedEntryRelation.wordLetSimulation RouteStep.wordLiteralWith
  RouteWitness.plainCheck_sound RouteWitness.check_sound RouteBodyReady.mono
  Closing.Input.withWords Closing.Input.definesWords_withWords Closing.Input.DefinesWords.within
  Closing.Input.DefinesWords.boundary

end CertiLeanTest.Certify.RouteWord
