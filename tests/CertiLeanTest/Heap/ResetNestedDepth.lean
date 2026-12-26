/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Nested resets of two and three levels

`Outer.setO` updates a field of the middle structure: two nested reset blocks, certified. `Outer.setB` and
`Outer.setA` update a field of the innermost structure (an object field and a `UInt8` field): the compiled
body has three nested reset blocks, each reused in place or by a fresh constructor. The routes before the last
passes reject both. The counted route certifies both updates, including the scalar store in
`Outer.setA`.
-/

namespace CertiLeanTest.Heap.ResetNestedDepth

structure Inner where
  a : UInt8
  b : Nat
  c : Nat

structure Mid where
  inner : Inner
  s : UInt8
  o : Nat

structure Outer where
  mid : Mid
  x : Nat

def Outer.setO (t : Outer) (v : Nat) : Outer :=
  { t with mid := { t.mid with o := v } }

def Outer.setB (t : Outer) (v : Nat) : Outer :=
  { t with mid := { t.mid with inner := { t.mid.inner with b := v } } }

def Outer.setA (t : Outer) (v : UInt8) : Outer :=
  { t with mid := { t.mid with inner := { t.mid.inner with a := v } } }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.setO

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point resetjp.6 is not a let, a cases block on a byte or a return
  line: join point resetjp.6 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes Outer.setB

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.setB
example := (Outer.setB.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point resetjp.6 is not a let, a cases block on a byte or a return
  line: join point resetjp.6 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes Outer.setA

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Outer.setA
example := (Outer.setA.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

end CertiLeanTest.Heap.ResetNestedDepth
