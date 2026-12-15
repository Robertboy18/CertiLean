/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Tests for partial applications to boxed scalar parameters on the counted route

A function of a scalar parameter that returns a closure over it, such as an `Ord` instance built
from a `Bool` flag, has the body `let _x.1 := box flag; let _x.2 := pap g._boxed _x.1;
return _x.2`: the compiler boxes the scalar and partially applies the boxed wrapper `g._boxed` of
a function `g` of the C file. No plain fragment takes the `box`, and the line route takes no
partial application. The selection gives such a body to the callee route
(`Closing.ProjectedLineReady.hasPartialApplication`), whose bodies may box a scalar of a type that
Lean boxes before a partial application (`Closing.ProjectedLineReady.box`), and the counted route
certifies it.

`ordFlag` boxes a `Bool`, a `UInt8` in the IR, and `addWordTo` boxes a `UInt32`. `stepsIf` boxes
its `Bool` twice, for two closures that it stores in a structure, and `charTests` boxes a `Char`
three times, for three lambdas. `instBEqMessage` boxes a parameter of an enumeration.

Every parameter of these functions is a scalar, so no argument can point into the source heap:
`f.certified.counted` is the claim of the counted route from every caller whose memory has the counts
(`EntryCountedRefines`), and `f.certified.refines` is the claim from the initial memory of the program
and the empty source heap with no premise, `ScalarEntry` of `EntryCountedInitialRuns`
(`EntryCountedRefines.initialRuns`). The last examples state both for `ordFlag`, `stepsIf` and
`addWordTo`, and the first part of `refines` of `ordFlag`.
-/

namespace CertiLean.Tactic.CountedPapScalarTests

/-- The comparison of natural numbers, reversed when `flip` holds, kept out of line, so that its
callers partially apply it. -/
@[noinline] def compareFlag (flip : Bool) (a b : Nat) : Ordering :=
  if flip then compare b a else compare a b

/-- The `Ord` instance of `compareFlag flip`: the compiler boxes `flip` and partially applies the
boxed wrapper `compareFlag._boxed` to it. -/
@[instance_reducible]
def ordFlag (flip : Bool) : Ord Nat := ⟨compareFlag flip⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordFlag

/-- `ordFlag true` compares in reverse. -/
example : (ordFlag true).compare 1 2 = .gt := rfl

/-- `n + 1` when `flag` holds, `n` otherwise, kept out of line. -/
@[noinline] def addIf (flag : Bool) (n : Nat) : Nat := if flag then n + 1 else n

/-- `2 * n` when `flag` holds, `n` otherwise, kept out of line. -/
@[noinline] def doubleIf (flag : Bool) (n : Nat) : Nat := if flag then 2 * n else n

/-- Two functions on natural numbers. -/
structure Steps where
  /-- The first function. -/
  first : Nat → Nat
  /-- The second function. -/
  second : Nat → Nat

/-- `addIf flag` and `doubleIf flag`: the compiler boxes `flag` twice, partially applies the two
boxed wrappers and stores the two closures in the structure. -/
def stepsIf (flag : Bool) : Steps := ⟨addIf flag, doubleIf flag⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stepsIf

/-- `stepsIf true` adds one, then doubles. -/
example : (stepsIf true).second ((stepsIf true).first 3) = 8 := rfl

/-- The sum of two words, kept out of line. -/
@[noinline] def addWord (k n : UInt32) : UInt32 := k + n

/-- A function on words, which the compiler represents by the function. -/
structure WordStep where
  /-- The function. -/
  run : UInt32 → UInt32

/-- `addWord k`: the compiler boxes the `UInt32` `k` and partially applies `addWord._boxed`. -/
def addWordTo (k : UInt32) : WordStep := ⟨addWord k⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addWordTo

/-- `addWordTo 2` adds two. -/
example : (addWordTo 2).run 3 = 5 := by decide

/-- Three tests of a natural number against the code point of a character. -/
structure CharTests where
  /-- Equality with the code point. -/
  equal : Nat → Bool
  /-- Below the code point. -/
  below : Nat → Bool
  /-- Above the code point. -/
  above : Nat → Bool

/-- The three tests of `c`: the compiler boxes the `UInt32` of `c` once for each of the three
lambdas, partially applies their boxed wrappers and stores the three closures in the structure. -/
def charTests (c : Char) : CharTests :=
  ⟨fun n => n == c.toNat, fun n => n < c.toNat, fun n => c.toNat < n⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean charTests

/-- `charTests 'a'` takes `97` as equal. -/
example : (charTests 'a').equal 97 = true := by decide

/-- The direction of a message. -/
inductive Direction where
  /-- From the client. -/
  | request
  /-- From the server. -/
  | response

/-- A message of a direction. -/
structure Message (direction : Direction) where
  /-- Its size. -/
  size : Nat

/-- Two messages of a direction are equal when their sizes are, for a request, and when the first
is at most the second, for a response; kept out of line. -/
@[noinline] def Message.same (direction : Direction) (first second : Message direction) : Bool :=
  match direction with
  | .request => first.size == second.size
  | .response => first.size ≤ second.size

/-- The `BEq` instance of the messages of every direction: the compiler boxes the direction, a
`UInt8` in the IR, and partially applies `Message.same._boxed` to it. -/
instance instBEqMessage {direction : Direction} : BEq (Message direction) :=
  ⟨Message.same direction⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqMessage

/-- Two requests of the same size are equal. -/
example : ((⟨2⟩ : Message .request) == ⟨2⟩) = true := by decide

section Statements

open Lean Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- `ordFlag.certified.counted` is the refinement at the arities of the declaration of `ordFlag` and
of the definition at the index 1 of the C file. -/
example :
    EntryCountedRefines ordFlag.certified.program ordFlag.certified.function
      ordFlag.certified.declaration ordFlag.certified.code 0
      (GlobalInfo.ofDecls (ordFlag.certified.declaration ::
        ordFlag.certified.evaluation.declarationsAt [1])) :=
  ordFlag.certified.counted

/-- The definition at the index 1 of the C file of `ordFlag` is the boxed wrapper
`compareFlag._boxed`, with the three parameters of `compareFlag`. -/
theorem ordFlag_target :
    (ordFlag.certified.evaluation.declarationsAt [1]).map (fun declaration =>
      (declaration.name, declaration.params.size)) =
      [(`CertiLean.Tactic.CountedPapScalarTests.compareFlag._boxed, 3)] := by
  decide +kernel

/-- The certified body of `ordFlag` boxes its parameter, and partially applies a function. -/
theorem ordFlag_boxes :
    Closing.ProjectedLineReady.hasBox ordFlag.certified.code = true ∧
      Closing.ProjectedLineReady.hasPartialApplication ordFlag.certified.code = true := by
  decide +kernel

/-- `stepsIf.certified.counted` is the refinement at the arities of the declaration of `stepsIf` and
of the definitions at the indices 1 and 3 of the C file, the boxed wrappers of `addIf` and
`doubleIf`. -/
example :
    EntryCountedRefines stepsIf.certified.program stepsIf.certified.function
      stepsIf.certified.declaration stepsIf.certified.code 0
      (GlobalInfo.ofDecls (stepsIf.certified.declaration ::
        stepsIf.certified.evaluation.declarationsAt [1, 3])) :=
  stepsIf.certified.counted

/-- `addWordTo.certified.counted` is the refinement at the arities of the declaration of
`addWordTo` and of the definition at the index 1 of the C file. -/
example :
    EntryCountedRefines addWordTo.certified.program addWordTo.certified.function
      addWordTo.certified.declaration addWordTo.certified.code 0
      (GlobalInfo.ofDecls (addWordTo.certified.declaration ::
        addWordTo.certified.evaluation.declarationsAt [1])) :=
  addWordTo.certified.counted

/-- `ordFlag.certified.refines` is the claim from the initial memory and the empty source heap, at the
arities of `ordFlag.certified.counted`, for the declaration of `ordFlag`, whose parameter is a
scalar. -/
example :
    ScalarEntry ordFlag.certified.declaration
      (EntryCountedInitialRuns ordFlag.certified.program ordFlag.certified.function
        ordFlag.certified.declaration ordFlag.certified.code
        (GlobalInfo.ofDecls (ordFlag.certified.declaration ::
          ordFlag.certified.evaluation.declarationsAt [1]))) :=
  ordFlag.certified.refines

/-- The parameters of the declaration of `ordFlag` are scalars, the first part of
`ordFlag.certified.refines`. -/
example : scalarParameters ordFlag.certified.declaration.params.toList = true :=
  ordFlag.certified.refines.1

/-- `stepsIf.certified.refines` is the claim from the initial memory and the empty source heap. -/
example :
    ScalarEntry stepsIf.certified.declaration
      (EntryCountedInitialRuns stepsIf.certified.program stepsIf.certified.function
        stepsIf.certified.declaration stepsIf.certified.code
        (GlobalInfo.ofDecls (stepsIf.certified.declaration ::
          stepsIf.certified.evaluation.declarationsAt [1, 3]))) :=
  stepsIf.certified.refines

/-- `addWordTo.certified.refines` is the claim from the initial memory and the empty source heap. -/
example :
    ScalarEntry addWordTo.certified.declaration
      (EntryCountedInitialRuns addWordTo.certified.program addWordTo.certified.function
        addWordTo.certified.declaration addWordTo.certified.code
        (GlobalInfo.ofDecls (addWordTo.certified.declaration ::
          addWordTo.certified.evaluation.declarationsAt [1]))) :=
  addWordTo.certified.refines

end Statements

end CertiLean.Tactic.CountedPapScalarTests
