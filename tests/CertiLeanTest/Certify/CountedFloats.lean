/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Calls of the exported functions on floats on the counted route

A module of the counted route may call the operations of `Source.Model.ScalarOp`, which touch no
object, beside its reference-count steps:

* `bitsAll` adds the bits of a `Float` once for each cell of a list, and drops the cells;
* `nanHead` puts the test for a NaN of a `Float32` in the place of the head of a list;
* `bitsFrom` calls the number table in the same body.
-/

namespace CertiLeanTest.Certify.CountedFloats

open CertiLean.EndToEnd

/-- Adds the bits of `a` once for each cell. -/
def bitsAll (a : Float) (acc : UInt64) : List Nat → UInt64
  | [] => acc
  | _ :: rest => bitsAll a (acc + a.toBits) rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bitsAll

example := (bitsAll.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- Whether `a` is a NaN, in place of the head. -/
def nanHead (a : Float32) (x : List Bool) : List Bool :=
  match x with
  | [] => []
  | _ :: ys => a.isNaN :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nanHead

example := (nanHead.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- Mixes the bits of `a` into a hash once for each cell. -/
def bitsFrom (a : Float) (h : UInt64) : List Nat → UInt64
  | [] => h
  | _ :: rest => bitsFrom a (mixHash h a.toBits) rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bitsFrom

example := (bitsFrom.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

end CertiLeanTest.Certify.CountedFloats
