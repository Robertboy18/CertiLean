/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Passes.Boxing.Calls
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls

/-!
# Closure applications in bodies that call themselves in tail position

A body that applies a closure parameter and then calls itself in tail position is the loop of
`List.elem`, `List.any`, `List.all`, `List.lookup` and of the map queries of `Std` (their
`_redArg` auxiliaries).

* `elemLike` is such a loop: a `cases` block on the list parameter whose `cons` arm applies the
  closure parameter to the other parameter and the head, then branches on the result, and whose
  `false` arm calls `elemLike` on the tail in tail position. The closure cases route at self tail
  calls (`Counted.tails?`) certifies it under the premises on the closure applications and the
  named premise `Closing.SelfTailCallsFrom` at the room of the body.
* `allTwice` applies its closure parameter again after its own call, which is not in tail
  position: the body is no loop, and the counted closure route certifies it, its own call being
  a call like any other. It marks the boundary of the self tail case.
* `AL.containsR` is the loop of `elemLike` over an association list with erased type parameters:
  its body is the auxiliary `AL.containsR._redArg`, which the public function calls, and the call
  of a member of its module from such a wrapper is not certified yet.
* The premise `ApplicationsKeepFrameShapes` of the self tail claim has an instance: the matched
  applications of the call relation without calls (`MatchedApplyClosure.keepsFrameShapes`).
-/

namespace CertiLean.Tactic.ClosureSelfTailTests

/-- A self tail loop over a list that applies its closure parameter to every element. -/
def elemLike (f : Nat → Nat → Bool) (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => f a x || elemLike f a xs

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean elemLike

/-- A recursive body that applies its closure parameter before and after its own call; certified. -/
def allTwice (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => f x && allTwice f xs && f x

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean allTwice

/-- The loop of `elemLike` over an association list whose type parameters are erased. -/
inductive AL (α : Type u) (β : α → Type v) where
  | nil
  | cons (a : α) (b : β a) (tail : AL α β)

/-- Whether a key of the list is equal to `a` under `beq`. -/
def AL.containsR (beq : α → α → Bool) (a : α) : AL α β → Bool
  | .nil => false
  | .cons k _ l => beq k a || l.containsR beq a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.ClosureSelfTailTests.AL.containsR
-/
#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean AL.containsR

open CertiLean.CompCert.V318.Concrete.Runtime in
example : ApplicationsKeepFrameShapes (MatchedApplyClosure fun _ _ _ _ _ => False) :=
  MatchedApplyClosure.keepsFrameShapes (fun _ _ _ _ _ called => called.elim)
    (fun _ _ _ _ _ called => called.elim)

end CertiLean.Tactic.ClosureSelfTailTests
