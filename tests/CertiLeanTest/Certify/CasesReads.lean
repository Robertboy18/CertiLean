/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on object `cases` whose arms read closed terms

A body that begins with `cases` on an object parameter and whose arms read extracted closed terms
(ground statics, whose globals point to static objects, or once cells, `lean_obj_once`) is taken by
the run check with `cases` beside the table of its statics and the once targets of its reads
(`BodyProfile.checkRunCases` at both). `refines` is then `TaggedStaticsCountedRefines`, from
`BodyProfile.checkRunCases_taggedStaticsCountedRefines`: the claim of `StaticsCountedRefines` from
callers whose entry frame is `ConstructorsTagged` and whose arguments are constructor values
(`ObjectTagDiscriminant`). The theorem holds for every body that the check accepts; the functions
below are examples. Before this route the once route rejected them in phase G ("a hole reads a
constant"): its body validator has no `cases` on an object.

* `nameOf` returns a string literal in each arm: two ground statics, no once cell.
* `bigOr` returns a big integer in one arm and `0` in the other: two once cells, no ground static.
* `pairOr` builds a pair in each arm, of a closed term in one of them. The compiler reuses the cell
  of the matched sum for the pair (a reset join point), which the run check does not take: the routes
  before the last passes reject it in phase S, and the counted route (`Tactic.Certify.CountedRoute`)
  certifies it.
-/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.CasesReads

/-- A tree of integer sums: an object `cases` on it has two constructor arms. -/
inductive Term where
  | num (k : Int)
  | add (a : Int) (rest : Term)

/-- The name of the head constructor, a string literal in each arm. -/
def nameOf : Term → String
  | .num _ => "num"
  | .add _ _ => "add"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nameOf

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms nameOf.certified.refines nameOf.certified.total

/-- `refines` of `nameOf` is `TaggedStaticsCountedRefines` at the program and the runtime of the
inline-closure header, from headroom 0 to 0, at every value of its two ground statics, with no once
cell. -/
example :=
  (nameOf.certified.refines :
    ∀ value, TaggedStaticsCountedRefines
      (Closing.Input.headerProgram nameOf.certified.input nameOf.certified.inline_closure)
      (Closing.Input.headerRuntime nameOf.certified.input nameOf.certified.inline_closure)
      _ _ _ ⟨_, value⟩ (OnceTarget.statics [] value)
      nameOf.certified.function nameOf.certified.declaration nameOf.certified.code 0 0)

/-- `100000000000000000000` for a number and `0` for a sum: each arm reads the once cell of its
closed term. -/
def bigOr : Term → Int
  | .num _ => 100000000000000000000
  | .add _ _ => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bigOr

/-- `refines` of `bigOr` is `TaggedStaticsCountedRefines` at every value of the reads, with the
once cells of its closed terms, under the premise that the value of each term has its type. -/
example :=
  (bigOr.certified.refines :
    ∀ value, (∀ target : OnceTarget
        (Closing.Input.headerProgram bigOr.certified.input bigOr.certified.inline_closure),
        target ∈ _ → GeneratedValueType (value target.name) (.const target.typeName [])) →
      TaggedStaticsCountedRefines
        (Closing.Input.headerProgram bigOr.certified.input bigOr.certified.inline_closure)
        (Closing.Input.headerRuntime bigOr.certified.input bigOr.certified.inline_closure)
        _ _ _ ⟨[], value⟩ (OnceTarget.statics _ value)
        bigOr.certified.function bigOr.certified.declaration bigOr.certified.code 0 0)

/-- The pair of a big integer and `0` for a number, of `a` and `0` for a sum: the second arm builds
its pair in the reused cell of the sum, inside a reset join point. -/
def pairOr : Term → Int × Int
  | .num _ => (100000000000000000000, 0)
  | .add a _ => (a, 0)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: cases on x.9 : obj: the discriminant has the type obj in the emitter context, not UInt8
  line: join point resetjp.12 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pairOr

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairOr

/-- `refines` of `pairOr` is the claim of the counted route with closed terms, at every value of its
once cells of their types. -/
example :=
  (pairOr.certified.refines :
    ∀ value, _ → HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _)

end CertiLeanTest.Certify.CasesReads
