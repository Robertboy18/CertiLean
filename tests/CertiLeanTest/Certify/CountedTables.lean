/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.CountedRoute

/-!
# Calls of the tables of standard externs on the counted route

A module of the counted route may call the operations of the `Array` table, the reads of byte arrays,
the exported `Nat` functions and the exact quotients beside its reference-count steps, `cases`,
joins, in-place stores, partial applications and calls. Its claims have the switch `externs = true`: the
source model has the calls of the tables (`Primitives.withTables`) and the runtime their contracts
(`Concrete.Runtime.externBase`).

* `headFrom` reads an array and puts the entry in the cell of a list;
* `longer` measures the strings of a list and drops the short ones;
* `gcds` calls the exported `Nat.gcd` between the reset and the reuse of a cell;
* `quotients` divides exactly;
* `byteFrom` reads a byte array;
* `allFrom` calls itself and reads an array in the body of a join point;
* `readLater` builds a closure whose body reads an array;
* `pushHead` pushes on an array, and `fill` stores lists in an array of lists, pushes and pops: the
  array may have any number of references, and the element that a store gives up is any object.

`f.certified.externs_ready` states what such a claim asks of the program (`ExternsReady`), proved for
each of these programs. A module without a call of a table has its claim at `externs = false`, whose
source model has no such calls (`CertiLeanTest.Certify.CountedRoute`).

The route rejects a program that defines an operation of the tables without a refinement on it, with
its C name in the reason: `pushByte` pushes on a byte array.
-/

namespace CertiLeanTest.Certify.CountedTables

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (ExternsReady)
open CertiLeanTest.Certify.CountedRoute (candidateText)

/-- Puts the entry of `xs` at `i` in place of the head of a list. -/
def headFrom (xs : Array Nat) (i : Nat) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if h : i < xs.size then xs[i] :: ys else y :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headFrom

example := (headFrom.certified.refines : HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ _ true)

/-- The program of `headFrom` defines the reads as their contracts describe them. -/
example : ∃ need base inputs, ExternsReady need headFrom.certified.program base inputs :=
  ⟨_, _, _, headFrom.certified.externs_ready⟩

/-- `headFrom` at every reached memory: no premise on the arguments. -/
example : ∃ runtime projectionIds model view,
    CountedReachedRuns headFrom.certified.program runtime projectionIds model view
      headFrom.certified.function headFrom.certified.declaration headFrom.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, headFrom.certified.refines_reached⟩

/-- Keeps the strings of more than `n` bytes. -/
def longer (n : Nat) : List String → List String
  | [] => []
  | s :: rest => if n < s.utf8ByteSize then s :: longer n rest else longer n rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean longer

example := (longer.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-- Every element replaced by its greatest common divisor with `d`. -/
def gcds (d : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => Nat.gcd d y :: gcds d ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gcds

example := (gcds.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-- Divides the head by `d` when that is exact. -/
def quotients (d : Nat) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if h : d ∣ y then Nat.divExact y d h :: ys else ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean quotients

example := (quotients.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-- Puts the byte of `b` at `i` in place of the head of a list. -/
def byteFrom (b : ByteArray) (i : Nat) (x : List UInt8) : List UInt8 :=
  match x with
  | [] => []
  | y :: ys => if h : i < b.size then b[i] :: ys else y :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteFrom

example := (byteFrom.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-- The entries of `xs` at the numbers of a list, `d` where there is none. -/
def allFrom (xs : Array Nat) (d : Nat) (x acc : List Nat) : List Nat :=
  match x with
  | [] => acc
  | y :: ys => allFrom xs d ys ((if h : y < xs.size then xs[y] else d) :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean allFrom

example := (allFrom.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-- A closure that reads the array later, at the head of a list. -/
def readLater (xs : Array Nat) (x : List Nat) : Nat → Nat :=
  match x with
  | [] => fun i => i
  | y :: _ => fun i => if h : i < xs.size then xs[i] else y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readLater

/-- Pushes the head of a list on an array after a read of its size. The array may have other
references; the push then copies it. -/
def pushHead (xs : Array Nat) (x : List Nat) : Array Nat :=
  match x with
  | [] => xs
  | y :: _ => if xs.size < y then xs.push y else xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pushHead

/-- A push may release the old array, so the claim has the switches `drops` and `writes` too. -/
example := (pushHead.certified.refines : HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := true, writes := true }
    _ _ _ _ _ true)

/-- `pushHead` at every reached memory: no premise on the arguments. -/
example : ∃ runtime projectionIds model view,
    CountedReachedRuns pushHead.certified.program runtime projectionIds model view
      pushHead.certified.function pushHead.certified.declaration pushHead.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, pushHead.certified.refines_reached⟩

/-- Stores the numbers of a list at the places below the size, in an array of lists: the element that
a store gives up is a list, which the runtime may release. -/
def fill (xs : Array (List Nat)) (i : Nat) (x : List Nat) : Array (List Nat) :=
  match x with
  | [] => xs.pop
  | y :: ys => if h : i < xs.size then fill (xs.set i [y] h) (i + 1) ys else xs.push ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fill

example := (fill.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ true)

/-! ## Rejections -/

/-- Pushes the head of a list on a byte array after a read of its size. -/
def pushByte (b : ByteArray) (x : List UInt8) : ByteArray :=
  match x with
  | [] => b
  | y :: _ => if b.size < y.toNat then b.push y else b

/--
info: the counted route has no refinement for the calls of lean_byte_array_push beside calls of the
tables of standard externs
-/
#guard_msgs (whitespace := lax) in
#eval candidateText ``pushByte

/-! ## Reports -/

/-- The runtime scope that the report states for a claim of the counted route with calls of the
tables. -/
def tablesScope : String :=
  "generated-main data runtime with the assumed big-number, Nat arithmetic, Int arithmetic, Array, \
    String and Thunk contracts and those of the exported Nat runtime functions, of the exact \
    quotients of Nat and Int, of the slow path of Int.natAbs, of the writes of arrays with any \
    number of references, of the reads of byte arrays, of the number table (conversions between \
    numbers and words, trailing-zero counts, hashes), of the exported functions on floats, of the \
    comparison of names, of the hash of strings and of panicCore"

run_meta do
  let env ← getEnv
  let scope (claim : Name) := (CertiLeanCertify.claimReport env claim).2
  unless scope ``headFrom.certified.refines == tablesScope do
    throwError "headFrom.certified.refines: {scope ``headFrom.certified.refines}"
  unless (scope ``headFrom.certified.refines_reached).startsWith tablesScope do
    throwError "headFrom.certified.refines_reached: {scope ``headFrom.certified.refines_reached}"
  -- The tie of the reads of arrays is a premise at any other memory, and none at the reached ones.
  let (premises?, _) := CertiLeanCertify.claimReport env ``headFrom.certified.refines
  unless (premises?.getD #[]).contains CertiLeanCertify.routeReadPremise do
    throwError "headFrom.certified.refines: {premises?}"
  let ((reached?, _), _) :=
    CertiLeanCertify.claimReportWithReached env ``headFrom.certified.refines_reached
  unless reached? == some #[] do
    throwError "headFrom.certified.refines_reached: {reached?}"

end CertiLeanTest.Certify.CountedTables
