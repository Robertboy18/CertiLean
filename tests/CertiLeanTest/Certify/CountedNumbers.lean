/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Calls of the number table on the counted route

A module of the counted route may call the operations of `Source.Model.NumberOp` beside its
reference-count steps. One function for each kind of operation:

* `mixAll` mixes a hash once for each cell of a list, and drops the cells;
* `sizeOf32` converts the head of a list to a `USize` with a proof of its bound, and `charOf` to the
  character with that code: the first word has 64 bits, so its C function also has a branch for big
  numbers, and the second has 32;
* `zerosOf` counts the trailing zeros of the head, which may be a big number;
* `signedHead` puts the integer of a 64-bit word, which may be a big number, in the place of the
  head, and `signedHead8` that of an `Int8`;
* `negHead` consumes the head: `Int.negSucc` releases its argument;
* `seeded` reads a closed word, which its initializer converts from a number.
-/

namespace CertiLeanTest.Certify.CountedNumbers

open CertiLean.EndToEnd

/-- Mixes `h` with itself once for each cell. -/
def mixAll (h : UInt64) : List Nat → UInt64
  | [] => h
  | _ :: rest => mixAll (mixHash h h) rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixAll

example := (mixAll.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- The head of a list of numbers below `2 ^ 32` as a `USize`. -/
def sizeOf32 (x : List Nat) (bound : ∀ y ∈ x, y < 4294967296) : USize :=
  match x with
  | [] => 0
  | y :: _ => USize.ofNat32 y (bound y (.head _))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeOf32

example := (sizeOf32.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

/-- The character whose code is the head of a list of codes. -/
def charOf (x : List Nat) (valid : ∀ y ∈ x, y.isValidChar) : Char :=
  match x with
  | [] => 'a'
  | y :: _ => Char.ofNatAux y (valid y (.head _))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean charOf

example := (charOf.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

/-- The number of trailing zeros in place of the head. -/
def zerosOf (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => y.trailingZeros :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zerosOf

example := (zerosOf.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- The integer of a word in place of the head. -/
def signedHead (w : Int64) (x : List Int) : List Int :=
  match x with
  | [] => []
  | _ :: ys => w.toInt :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signedHead

example := (signedHead.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- The integer of a word of 8 bits in place of the head. -/
def signedHead8 (w : Int8) (x : List Int) : List Int :=
  match x with
  | [] => []
  | _ :: ys => w.toInt :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signedHead8

example := (signedHead8.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- The negative successor of the head, which consumes the reference to it. -/
def negHead (x : List Nat) : List Int :=
  match x with
  | [] => []
  | y :: _ => [Int.negSucc y]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negHead

example := (negHead.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- The word of a number below `2 ^ 64`. -/
@[noinline] def wordOf (n : Nat) (bound : n < 18446744073709551616) : UInt64 :=
  UInt64.ofNatLT n bound

/-- Mixes `h` with a closed word once for each cell. -/
def seeded (h : UInt64) : List Nat → UInt64
  | [] => h
  | _ :: rest => seeded (mixHash h (wordOf 1723 (by decide))) rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean seeded

-- The initializer runs in the initial memory, so no premise on the closed word is left.
example := fun gives base runtime => (seeded.certified.refines_initial_cells gives base runtime :
  CountedEvaluatedCellRuns _ _ _ _ _ _ _ (seeded.certified.once_units gives) _ _ _ _ _ _ _ _
    (.tables gives))

-- Only the boxed unit argument selects the target word-size contract.
example (s : CertiLean.Runtime.State) :
    CellReplay.table ``System.Platform.getNumBits [.tagged 0] s = some (s, .tagged 64) := rfl

example (s : CertiLean.Runtime.State) :
    CellReplay.table ``System.Platform.getNumBits [.tagged 1] s = none := rfl

-- The four target flags stay symbolic. A non-unit argument never selects one.
example (q : CertiLean.Source.Model.PlatformFlag) (s : CertiLean.Runtime.State) :
    CellReplay.table q.name [.tagged 0] s = some (s, .scalar (.uint8 q.value.toUInt8)) := by
  cases q <;> rfl

example (q : CertiLean.Source.Model.PlatformFlag) (s : CertiLean.Runtime.State) :
    CellReplay.table q.name [.tagged 1] s = none := by
  cases q <;> rfl

-- Word cardinalities use an exponent equal to the word width.
example (s : CertiLean.Runtime.State) :
    CellReplay.table ``Nat.pow [.tagged 2, .tagged 64] s =
      some (CertiLean.Source.Model.natResult? s (2 ^ 64)) := rfl

-- Reject expensive powers before computing the result.
example (s : CertiLean.Runtime.State) :
    CellReplay.table ``Nat.pow [.tagged 2, .tagged 4097] s = none := rfl

end CertiLeanTest.Certify.CountedNumbers
