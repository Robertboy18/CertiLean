/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticChain

/-!
# Source equations for two binary calls

The signed and unsigned arithmetics share the same proof for the caller.
These rules supply the individual header executions from the slices of
the checked program and prove agreement with the full source application.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open EndToEnd OwnedNumber

variable {i : Closing.Input} {l : Layout} {s : DirectCall.Slots 3}
  {fs : List Clight.Ident} {B : Type}

/-- Only a remainder may retain an argument. The caller of this rule
must discharge a nonzero denominator from the source telescope. -/
def BuildsFresh (k : NatArithClight.Kind) (b : Nat) : Prop :=
  match k with
  | .mod => b ≠ 0
  | _ => True

/-- Natural arithmetic on every input for which the operations build
their results and the guard holds unconditionally. -/
theorem natural {k h : NatArithClight.Kind}
    (ok : Checked i l s (NatArithRun.lp64Function k) (NatArithRun.lp64Function h) fs)
    (one : NatArithRun.Slice i.program k) (two : NatArithRun.Slice i.program h)
    (u : NatArith.unrestricted k = true) (v : NatArith.unrestricted h = true)
    (a b c : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (first : BuildsFresh k b)
    (second : BuildsFresh h (l.pick c ((NatArithRun.kindOp k).apply a b)))
    (eqn : view result =
      let mid := (NatArithRun.kindOp k).apply a b
      (NatArithRun.kindOp h).apply (l.pick mid c) (l.pick c mid)) :
    Computes i s Numbers.nat a b c view inj result := by
  refine total ok view inj result
    (OwnedNumber.natural one (Arithmetic.guard_of_unrestricted u a b)
      (by rintro rfl; exact first)) ?_
  rw [eqn]
  exact OwnedNumber.natural two (Arithmetic.guard_of_unrestricted v _ _)
    (by rintro rfl; exact second)

/-- Signed source arithmetic is checked by evaluating both operations,
including the order of the operands of the second call. -/
theorem signed {k h : IntArithClight.Kind}
    (ok : Checked i l s (IntArithRun.lp64Function k) (IntArithRun.lp64Function h) fs)
    (one : IntArithRun.SliceCore i.program k) (two : IntArithRun.SliceCore i.program h)
    (u : k.builds = true) (v : h.builds = true)
    (abi₁ : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (abi₂ : fundefType (.internal (IntArithRun.lp64Function h)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (a b c : Int) (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : ((IntArithRun.intOp k).eval [a, b]).bind (fun mid =>
      (IntArithRun.intOp h).eval [l.pick mid c, l.pick c mid]) = some (view result)) :
    Computes i s Numbers.int a b c view inj result := by
  cases eq : (IntArithRun.intOp k).eval [a, b] with
  | none => rw [eq] at eqn; contradiction
  | some mid =>
    rw [eq] at eqn
    exact total ok view inj result (OwnedNumber.signed one u abi₁ eq)
      (OwnedNumber.signed two v abi₂ eqn)

end CertiLean.EmitC.ArithmeticChain
