/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLeanExamples.Source.DropRC
public import CertiLean.Source.Record

/-!
# The corpus: definitions and their recorded compiled code

The corpus definitions are compiled here by Lean 4.37's stock compiler with the
reference-counting passes off (`certiLean.source.dropRC`, see `CertiLeanExamples.Source.DropRC`) and
`compiler.extract_closed` off. `#record_impure` stores the final impure LCNF of each compiled
declaration as a kernel constant `….impure : Decl .impure`; the checks in
`CertiLean.Source.Corpus.*` are proved about these constants.
-/

@[expose] public section

set_option certiLean.source.dropRC true
set_option compiler.extract_closed false

namespace CertiLean.Source.Corpus

/-- Parity by structural recursion. -/
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => !isEven n

/-- The root of the check `isEven 10 = true`. -/
def rootIsEven10 (_ : Unit) : Bool := isEven 10

/-- The root of the check `isEven 7 = true`, which is false. -/
def rootIsEven7 (_ : Unit) : Bool := isEven 7

/-- Counting up by structural recursion. -/
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

/-- The root of the check `count 10 = 10`. -/
def rootCount10 (_ : Unit) : Bool := decide (count 10 = 10)

/-- The root of the check `count 0 = 0`. -/
def rootCount0 (_ : Unit) : Bool := decide (count 0 = 0)

/-- `0 + 1 + ⋯ + n` by structural recursion. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

/-- The root of the check `sumTo 100 = 5050`. -/
def rootSumTo100 (_ : Unit) : Bool := decide (sumTo 100 = 5050)

/-- The root of the check `2 ≤ count 3 ∧ count 3 < 5`. -/
def rootCountBounds (_ : Unit) : Bool := decide (2 ≤ count 3 ∧ count 3 < 5)

/-- `3 ^ n` in `UInt32`, by structural recursion on a `Nat`. -/
def pow3 : Nat → UInt32
  | 0 => 1
  | n + 1 => 3 * pow3 n

/-- The root of the check `pow3 5 = 243`. -/
def rootPow3 (_ : Unit) : Bool := decide (pow3 5 = 243)

/-- The successor, kept out of line so that its caller passes it a big `Nat`. -/
@[noinline] def addOne (n : Nat) : Nat := n + 1

/-- The truncated predecessor, kept out of line. -/
@[noinline] def subOne (n : Nat) : Nat := n - 1

/-- The root of the check `subOne (addOne (2 ^ 64)) = 2 ^ 64`; `2 ^ 64` is compiled to an MPZ
literal. -/
def rootSubOneAddOne (_ : Unit) : Bool := decide (subOne (addOne (2 ^ 64)) = 2 ^ 64)

mutual
/-- Parity by mutual structural recursion, with `oddM`. -/
def evenM : Nat → Bool
  | 0 => true
  | n + 1 => oddM n

/-- Odd parity by mutual structural recursion, with `evenM`. -/
def oddM : Nat → Bool
  | 0 => false
  | n + 1 => evenM n
end

/-- The root of the check `evenM 7 = false`. -/
def rootEvenM7 (_ : Unit) : Bool := decide (evenM 7 = false)

/-- A function whose compiled code has one join point: both branches of the `if` jump to it, with
different values of `x`. Kept out of line so that the root calls it. -/
@[noinline] def jpEx (n : Nat) : Nat :=
  let x := if n < 5 then n + 1 else n - 4
  x * x - x * 2

/-- The root of the check `jpEx 7 = 3`. -/
def rootJpEx7 (_ : Unit) : Bool := decide (jpEx 7 = 3)

end CertiLean.Source.Corpus

namespace CertiLean.Source.Corpus

#record_impure isEven as isEven.impure
#record_impure rootIsEven10._redArg as rootIsEven10.redArg.impure
#record_impure rootIsEven10 as rootIsEven10.impure
#record_impure rootIsEven7._redArg as rootIsEven7.redArg.impure
#record_impure rootIsEven7 as rootIsEven7.impure
#record_impure count as count.impure
#record_impure rootCount10._redArg as rootCount10.redArg.impure
#record_impure rootCount10 as rootCount10.impure
#record_impure rootCount0._redArg as rootCount0.redArg.impure
#record_impure rootCount0 as rootCount0.impure
#record_impure sumTo as sumTo.impure
#record_impure rootSumTo100._redArg as rootSumTo100.redArg.impure
#record_impure rootSumTo100 as rootSumTo100.impure
#record_impure rootCountBounds._redArg as rootCountBounds.redArg.impure
#record_impure rootCountBounds as rootCountBounds.impure
#record_impure pow3 as pow3.impure
#record_impure rootPow3._redArg as rootPow3.redArg.impure
#record_impure rootPow3 as rootPow3.impure
#record_impure addOne as addOne.impure
#record_impure subOne as subOne.impure
#record_impure rootSubOneAddOne._redArg as rootSubOneAddOne.redArg.impure
#record_impure rootSubOneAddOne as rootSubOneAddOne.impure
#record_impure evenM as evenM.impure
#record_impure oddM as oddM.impure
#record_impure rootEvenM7._redArg as rootEvenM7.redArg.impure
#record_impure rootEvenM7 as rootEvenM7.impure
#record_impure jpEx as jpEx.impure
#record_impure rootJpEx7._redArg as rootJpEx7.redArg.impure
#record_impure rootJpEx7 as rootJpEx7.impure

end CertiLean.Source.Corpus
