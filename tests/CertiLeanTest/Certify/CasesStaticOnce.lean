/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on object `cases` beside a ground static and a once cell

A body that begins with `cases` on an object parameter and whose arms read extracted closed terms
is taken by the run check with `cases` beside the table of its statics and the once targets of its
reads (`BodyProfile.checkRunCases`), and `refines` is `TaggedStaticsCountedRefines`, from
`BodyProfile.checkRunCases_taggedStaticsCountedRefines`. `labelOr` reads one of each: a string
literal (a ground static, whose global points to a static object) in one arm and the decimal digits
of a big integer (a once cell, `lean_obj_once`) in the other, so its claim has one entry in the
table of statics and one once target.

The claim is about one call: the caller world places the statics and holds the once cell warm by
premise (`TaggedStaticsCountedRefines`). It does not say what the start of the module puts in
memory, and it fills no cold cell. The theorem holds for every body that the check accepts;
`labelOr` is one example.
-/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.CasesStaticOnce

/-- A tree of integer sums: an object `cases` on it has two constructor arms. -/
inductive Term where
  | num (k : Int)
  | add (a : Int) (rest : Term)

/-- The name of the head constructor for a number and the decimal digits of a big integer for a
sum: the first arm reads a ground static, the second the once cell of its closed term. -/
def labelOr : Term → String
  | .num _ => "num"
  | .add _ _ => toString (100000000000000000000 : Int)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean labelOr

/-- `refines` of `labelOr` is `TaggedStaticsCountedRefines` at every value of the reads, with one
ground static and one once cell, under the premise that the value of the cell has its type. -/
example :=
  (labelOr.certified.refines :
    ∀ value, (∀ target : OnceTarget
        (Closing.Input.headerProgram labelOr.certified.input labelOr.certified.inline_closure),
        target ∈ _ → GeneratedValueType (value target.name) (.const target.typeName [])) →
      TaggedStaticsCountedRefines
        (Closing.Input.headerProgram labelOr.certified.input labelOr.certified.inline_closure)
        (Closing.Input.headerRuntime labelOr.certified.input labelOr.certified.inline_closure)
        _ _ _ ⟨[_], value⟩ (OnceTarget.statics [_] value)
        labelOr.certified.function labelOr.certified.declaration labelOr.certified.code 0 0)

end CertiLeanTest.Certify.CasesStaticOnce
