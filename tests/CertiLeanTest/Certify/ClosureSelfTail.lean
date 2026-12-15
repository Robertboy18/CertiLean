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
  `false` arm calls `elemLike` on the tail in tail position. The counted closure route has no self
  tail step and the self tail route has no step for a closure application, so the body validator
  leaves a hole in the body.
* `allTwice` applies its closure parameter again after its own call, which is not in tail
  position: the body is no loop, and the counted closure route certifies it, its own call being
  a call like any other. It marks the boundary of the self tail case.
-/

namespace CertiLean.Tactic.ClosureSelfTailTests

/-- A self tail loop over a list that applies its closure parameter to every element. -/
def elemLike (f : Nat → Nat → Bool) (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => f a x || elemLike f a xs

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLean.Tactic.ClosureSelfTailTests.elemLike
-/
#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean elemLike

/-- A recursive body that applies its closure parameter before and after its own call; certified. -/
def allTwice (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => f x && allTwice f xs && f x

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean allTwice

end CertiLean.Tactic.ClosureSelfTailTests
