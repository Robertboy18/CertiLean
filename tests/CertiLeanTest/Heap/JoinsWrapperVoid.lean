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
(`Closing.Input.coveredJoinsWrapperPresentRefines`) has no premise that the parameters of the
member or of the wrapper are not void, and concludes `CoveredJoinsPresentEntryRefines`, at the C
arguments of the parameters that are not void. Its call check `BodyModule.coveredPresentCallAt`
takes the erased argument `◾` at the void parameter of the member and locals at the others, so
the wrapper below is certified, for every program of this form.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd

namespace CertiLeanTest.Heap.JoinsWrapperVoid

/-- The right value of a sum as an action of `EIO`. -/
def rightIO {α β : Type} (s : α ⊕ β) : EIO Nat (Option β) :=
  match s with
  | .inr b => pure (some b)
  | .inl _ => pure none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean rightIO

end CertiLeanTest.Heap.JoinsWrapperVoid
