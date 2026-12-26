/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# Header calls of imported functions and closure bodies

The two array operations convert between words and naturals in opposite directions.
Each certificate covers the recompiled array functions in the caller's translation unit.
-/

namespace CertiLeanTest.Certify.InlineConversions

open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

def indexed (xs : Array Nat) (n : Nat) := xs.zipIdx n

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Certify.InlineConversions.indexed (witness hole, without node checks):
let _x.3 := Array.zipIdx._redArg xs.1 n.2; the search has no case for this node, and the search
with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (whitespace := lax) in
certilean indexed

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: certilean: checked the C file with recompiled imports [Array.zipIdx._redArg,
 _private.Init.Data.Array.Basic.0.Array.mapFinIdxMUnsafe.map._at_.Array.zipIdx.spec_0._redArg]
-/
#guard_msgs (drop warning, all) in
certilean indexed with_imports

example := (indexed.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry ++ Contract.NatArith.family.entries))

def appended (xs ys : Array Nat) := xs ++ ys

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: certilean: checked the C file with recompiled imports [Array.append._redArg,
 _private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Array.append.spec_0._redArg]
-/
#guard_msgs (drop warning, all) in
certilean appended with_imports

example := (appended.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry))

-- Only the partially applied function calls the addition row.
@[noinline] def useWord (f : UInt32 → UInt32) (x : UInt32) := f x
@[noinline] def addWord (k x : UInt32) := k + x
def partialWord (k x : UInt32) := useWord (addWord k) x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean partialWord

example := (partialWord.certified.refines :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

-- Signed casts store the result in a local after an inner call.
def firstSigned : List Nat → Int16
  | [] => 0
  | n :: _ => Int16.ofNat n

def firstInt : List Int → Int32
  | [] => 0
  | n :: _ => Int32.ofInt n

certilean firstSigned
certilean firstInt

#assert_axioms CertiLean.EmitC.OfNatClight.clight1_ofNat_steps_of_unboxSteps
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNat_callReturn
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.intOfNat_callReturn
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofInt_callReturn

end CertiLeanTest.Certify.InlineConversions
