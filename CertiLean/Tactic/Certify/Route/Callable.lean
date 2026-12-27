/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Declaration

/-!
# Callable members of a closure world

The kernel can share the reductions of the function table across all members if it computes
their answers together. Bit `i` of `callableMask` is the check at position `i`. Positions outside
the list have a zero bit.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.RouteWorld

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A member must be in the built table and have the C signature expected by `lean_apply_n`. -/
def callableCheck (context : EmitC.Direct.Context) (input : Closing.Input) : Bool :=
  Closing.builtCheck context input.declaration input.identifier &&
  Source.Claim.typeBeq (ClightSemantics.functionType input.function)
    (ClosureApplicationRuntimeLayer.calleeFunctionType input.declaration.params.toList.length)

/-- Pack the results starting with the first member in the least significant bit. -/
def callableMask (context : EmitC.Direct.Context) : List Closing.Input → Nat
  | [] => 0
  | input :: rest => (callableCheck context input).toNat + 2 * callableMask context rest

/-- Every decoded bit agrees with the individual check, including repeated inputs. -/
theorem testBit_callableMask (context : EmitC.Direct.Context) (inputs : List Closing.Input) (i : Nat) :
    (callableMask context inputs).testBit i =
      (inputs[i]?.map (callableCheck context)).getD false := by
  induction inputs generalizing i with
  | nil => simp [callableMask]
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [callableMask, Nat.testBit_zero]
      cases h : callableCheck context x <;> simp [h]
    | succ i =>
      rw [callableMask, Nat.testBit_succ,
        show ((callableCheck context x).toNat + 2 * callableMask context xs) / 2 =
          callableMask context xs by
            have : (callableCheck context x).toNat ≤ 1 := by cases callableCheck context x <;> decide
            omega]
      exact ih i

/-- Compute the names in member order. An undecided check cannot be treated as a negative. -/
meta def callableNames (context inputs : Expr) (members : List Module.Member) : MetaM (List Name) := do
  let .lit (.natVal mask) ← Body.kernelWhnf (mkApp2 (mkConst ``callableMask) context inputs)
    | throwError "the kernel does not decide the callable members"
  return members.zipIdx.filterMap fun (member, i) =>
    if mask.testBit i then some member.name else none

end CertiLean.Tactic.Certify.RouteWorld
