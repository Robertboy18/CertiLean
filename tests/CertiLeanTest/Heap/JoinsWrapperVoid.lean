/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Wrappers of a joins member at a void parameter

An action of `EIO` with erased type arguments compiles to a wrapper `let y := f._redArg x ◾;
return y` and its member `f._redArg`, whose body is an object `cases` on `x` with reset blocks or
join points; both take the world token, a parameter of the void type `lcVoid`, which the emitter
leaves out of the parameters of their C functions.

The theorem of the covered route for a wrapper of a joins member
(`Closing.Input.coveredJoinsWrapperRefines`) has no premise that the parameters of the member or
of the wrapper are not void, and concludes `CoveredJoinsPresentEntryRefines`, at the C arguments of
the parameters that are not void. The wrapper below still stays rejected: it passes the erased
argument `◾` at the void parameter of its member, and the call check of the covered route takes
only calls whose arguments are all variables.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd

namespace CertiLeanTest.Heap.JoinsWrapperVoid

/-- The right value of a sum as an action of `EIO`. -/
def rightIO {α β : Type} (s : α ⊕ β) : EIO Nat (Option β) :=
  match s with
  | .inr b => pure (some b)
  | .inl _ => pure none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.JoinsWrapperVoid.rightIO (witness hole, without node checks): let _x.25 := CertiLeanTest.Heap.JoinsWrapperVoid.rightIO._redArg s.23 ◾; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean rightIO

end CertiLeanTest.Heap.JoinsWrapperVoid
