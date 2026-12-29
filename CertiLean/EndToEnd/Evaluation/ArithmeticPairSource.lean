/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticPair

/-!
# Source equations with a reused parameter or unary negation

The selected operand is read from its original slot even when both input
values alias in memory.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Pair

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open EndToEnd OwnedNumber

variable {i : Closing.Input} {l : Layout} {s : DirectCall.Slots 2}
  {fs : List Clight.Ident} {B : Type} {single useLeft : Bool}

/-- Natural arithmetic with one operand supplied to both calls. -/
theorem natural {k h : NatArithClight.Kind}
    (ok : Checked i l s false useLeft (NatArithRun.lp64Function k)
      (NatArithRun.lp64Function h) fs)
    (one : NatArithRun.Slice i.program k) (two : NatArithRun.Slice i.program h)
    (u : NatArith.unrestricted k = true) (v : NatArith.unrestricted h = true)
    (a b : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (first : BuildsFresh k b)
    (second : BuildsFresh h (l.pick (remaining useLeft a b) ((NatArithRun.kindOp k).apply a b)))
    (eqn : view result =
      let mid := (NatArithRun.kindOp k).apply a b
      let c := remaining useLeft a b
      (NatArithRun.kindOp h).apply (l.pick mid c) (l.pick c mid)) :
    Computes i s Numbers.nat a b view inj result := by
  have start := OwnedNumber.natural one (Arithmetic.guard_of_unrestricted u a b)
    (by rintro rfl; exact first)
  refine total (mid := (NatArithRun.kindOp k).apply a b) ok view inj result
    ⟨start.abi, start.run⟩ ?_
  rw [eqn]
  exact OwnedNumber.natural two (Arithmetic.guard_of_unrestricted v _ _)
    (by rintro rfl; exact second)

/-- The arithmetic header for the first signed call can use one parameter
or both. Its stated signature must match this selection. -/
theorem begins {p : CheckedProgram} {k : IntArithClight.Kind} {a b mid : Int}
    (slice : IntArithRun.SliceCore p k) (builds : k.builds = true)
    (abi : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function (operands single object object) object Clight.defaultCallingConvention)
    (eqn : (IntArithRun.intOp k).eval (operands single a b) = some mid) :
    Begins p single Numbers.int (IntArithRun.lp64Function k) a b mid := by
  refine ⟨abi, ?_⟩
  intro d m x y left right
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p d.ghost) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have targets : IntArithRun.Slice p k := ⟨slice, builds⟩
  have reads : Numbers.Args Numbers.int d.ghost m (operands single x y) (operands single a b) := by
    cases single
    · exact .cons left (.cons right .nil)
    · exact .cons left .nil
  exact OwnedNumber.ofInt (targets.returnsEval scalar (Code.registry p d.ghost)
    (IntArith.contracts p d.ghost) d.ghost_framed m eqn fun t h =>
      ⟨Contract.IntArith.family.admits_of_satisfiable ((reader d).ready t),
        reads.values d.ghost_framed h⟩)

/-- Evaluate both signed calls, including unary first calls. -/
theorem signed {k h : IntArithClight.Kind}
    (ok : Checked i l s single useLeft (IntArithRun.lp64Function k)
      (IntArithRun.lp64Function h) fs)
    (one : IntArithRun.SliceCore i.program k) (two : IntArithRun.SliceCore i.program h)
    (u : k.builds = true) (v : h.builds = true)
    (abi₁ : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function (operands single object object) object Clight.defaultCallingConvention)
    (abi₂ : fundefType (.internal (IntArithRun.lp64Function h)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (a b : Int) (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : ((IntArithRun.intOp k).eval (operands single a b)).bind (fun mid =>
      let c := remaining useLeft a b
      (IntArithRun.intOp h).eval [l.pick mid c, l.pick c mid]) = some (view result)) :
    Computes i s Numbers.int a b view inj result := by
  cases eq : (IntArithRun.intOp k).eval (operands single a b) with
  | none => rw [eq] at eqn; contradiction
  | some mid =>
    rw [eq] at eqn
    exact total ok view inj result (begins one u abi₁ eq) (OwnedNumber.signed two v abi₂ eqn)

end CertiLean.EmitC.ArithmeticChain.Pair
