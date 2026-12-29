/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticTripleRun
public import CertiLean.EndToEnd.Evaluation.TransferSigned

/-!
# Source equations for three arithmetic operations

Natural remainders require a nonzero proof only where the caller
cannot recover ownership of a retained numerator.
For signed arithmetic the arities of both outer calls are checked by
the source evaluations and the actual Clight signatures.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Triple

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open EndToEnd OwnedNumber

variable {i : Closing.Input} {q : Caller} {fs : List Clight.Ident} {B : Type}

/-- A natural remainder consuming the intermediate as denominator
requires a proof of nonzero. In the opposite order it may retain the
intermediate and hand it to the third call. -/
def CanTransfer (l : Layout) (k : NatArithClight.Kind) (mid : Nat) : Prop :=
  if l.reverse then BuildsFresh k mid else True

/-- Three binary natural operations with a possibly retained intermediate. -/
theorem naturalWith {k h j : NatArithClight.Kind} {s : DirectCall.Slots 3}
    (ok : Checked i q false s (NatArithRun.lp64Function k)
      (NatArithRun.lp64Function h) (NatArithRun.lp64Function j) fs)
    (one : NatArithRun.Slice i.program k) (two : NatArithRun.Slice i.program h)
    (three : NatArithRun.Slice i.program j)
    (u : NatArith.unrestricted k = true) (v : NatArith.unrestricted h = true)
    (w : NatArith.unrestricted j = true)
    (a b c : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (first : BuildsFresh k b)
    (second : CanTransfer q.layout h ((NatArithRun.kindOp k).apply a b))
    (third : BuildsFresh j a)
    (eqn : view result =
      let mid := (NatArithRun.kindOp k).apply a b
      let next := (NatArithRun.kindOp h).apply (q.layout.pick mid c) (q.layout.pick c mid)
      (NatArithRun.kindOp j).apply next a) :
    Computes (single := false) i s Numbers.nat a b c view inj result := by
  let mid := (NatArithRun.kindOp k).apply a b
  let next := (NatArithRun.kindOp h).apply (q.layout.pick mid c) (q.layout.pick c mid)
  have start := OwnedNumber.natural one (Arithmetic.guard_of_unrestricted u a b)
    (by rintro rfl; exact first)
  have last := OwnedNumber.natural three (Arithmetic.guard_of_unrestricted w next a)
    (by rintro rfl; exact third)
  have middle : Transfer i.program Numbers.nat (NatArithRun.lp64Function h) q.layout
      mid c next := by
    by_cases mod : h = .mod ∧ q.layout.reverse = false
    · obtain ⟨rfl, forward⟩ := mod
      simp only [next, Layout.pick, forward, Bool.false_eq_true, ↓reduceIte]
      exact Transfer.mod two forward
    refine Transfer.ofBinary (OwnedNumber.natural two (Arithmetic.guard_of_unrestricted v _ _) ?_)
    rintro rfl
    have order : q.layout.reverse = true := by
      cases h : q.layout.reverse
      · exact False.elim (mod ⟨rfl, h⟩)
      · rfl
    simp only [Layout.pick, CanTransfer, order, ↓reduceIte] at second ⊢
    exact second
  refine totalWith (mid := mid) (next := next) ok view inj result ⟨start.abi, start.run⟩ middle ?_
  rw [eqn]
  exact ⟨last.abi, last.run⟩

/-- Three binary natural operations. The first parameter supplies the
right operand of the final call. -/
theorem natural {k h j : NatArithClight.Kind} {s : DirectCall.Slots 3}
    (ok : Checked i q false s (NatArithRun.lp64Function k)
      (NatArithRun.lp64Function h) (NatArithRun.lp64Function j) fs)
    (one : NatArithRun.Slice i.program k) (two : NatArithRun.Slice i.program h)
    (three : NatArithRun.Slice i.program j)
    (u : NatArith.unrestricted k = true) (v : NatArith.unrestricted h = true)
    (w : NatArith.unrestricted j = true)
    (a b c : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (first : BuildsFresh k b)
    (second : BuildsFresh h (q.layout.pick c ((NatArithRun.kindOp k).apply a b)))
    (third : BuildsFresh j a)
    (eqn : view result =
      let mid := (NatArithRun.kindOp k).apply a b
      let next := (NatArithRun.kindOp h).apply (q.layout.pick mid c) (q.layout.pick c mid)
      (NatArithRun.kindOp j).apply next a) :
    Computes (single := false) i s Numbers.nat a b c view inj result := by
  refine naturalWith ok one two three u v w a b c view inj result first ?_ third eqn
  unfold CanTransfer
  split
  · rename_i order
    simpa only [Layout.pick, order, ↓reduceIte] using second
  · trivial

/-- A signed remainder can retain the fresh intermediate when it is
passed as the numerator. The other two operations build their results. -/
theorem signedWith {k h j : IntArithClight.Kind} {single : Bool}
    {s : DirectCall.Slots (count single)}
    (ok : Checked i q single s (IntArithRun.lp64Function k)
      (IntArithRun.lp64Function h) (IntArithRun.lp64Function j) fs)
    (one : IntArithRun.SliceCore i.program k) (two : IntArithRun.SliceCore i.program h)
    (three : IntArithRun.SliceCore i.program j)
    (u : k.builds = true) (v : h.builds = true ∨ q.layout.reverse = false) (w : j.builds = true)
    (abi₁ : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function (Pair.operands single object object) object Clight.defaultCallingConvention)
    (abi₂ : fundefType (.internal (IntArithRun.lp64Function h)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (abi₃ : fundefType (.internal (IntArithRun.lp64Function j)) =
      .function (Pair.operands single object object) object Clight.defaultCallingConvention)
    (a b c : Int) (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : ((IntArithRun.intOp k).eval (Pair.operands single a (right single a b))).bind
      (fun mid => ((IntArithRun.intOp h).eval [q.layout.pick mid c, q.layout.pick c mid]).bind
        (fun next => (IntArithRun.intOp j).eval (Pair.operands single next a))) =
          some (view result)) :
    Computes i s Numbers.int a b c view inj result := by
  cases eq₁ : (IntArithRun.intOp k).eval (Pair.operands single a (right single a b)) with
  | none => rw [eq₁] at eqn; contradiction
  | some mid =>
    rw [eq₁, Option.bind_some] at eqn
    cases eq₂ : (IntArithRun.intOp h).eval [q.layout.pick mid c, q.layout.pick c mid] with
    | none => rw [eq₂] at eqn; contradiction
    | some next =>
      rw [eq₂] at eqn
      exact totalWith ok view inj result (Pair.begins one u abi₁ eq₁)
        (Transfer.signed two v abi₂ eq₂) (Pair.begins three w abi₃ eqn)

/-- Three signed operations, with either one or two input words in the
first and last calls. Only operations that build their results are admitted. -/
theorem signed {k h j : IntArithClight.Kind} {single : Bool} {s : DirectCall.Slots (count single)}
    (ok : Checked i q single s (IntArithRun.lp64Function k)
      (IntArithRun.lp64Function h) (IntArithRun.lp64Function j) fs)
    (one : IntArithRun.SliceCore i.program k) (two : IntArithRun.SliceCore i.program h)
    (three : IntArithRun.SliceCore i.program j)
    (u : k.builds = true) (v : h.builds = true) (w : j.builds = true)
    (abi₁ : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function (Pair.operands single object object) object Clight.defaultCallingConvention)
    (abi₂ : fundefType (.internal (IntArithRun.lp64Function h)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (abi₃ : fundefType (.internal (IntArithRun.lp64Function j)) =
      .function (Pair.operands single object object) object Clight.defaultCallingConvention)
    (a b c : Int) (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : ((IntArithRun.intOp k).eval (Pair.operands single a (right single a b))).bind
      (fun mid => ((IntArithRun.intOp h).eval [q.layout.pick mid c, q.layout.pick c mid]).bind
        (fun next => (IntArithRun.intOp j).eval (Pair.operands single next a))) =
          some (view result)) :
    Computes i s Numbers.int a b c view inj result := by
  exact signedWith ok one two three u (.inl v) w abi₁ abi₂ abi₃ a b c view inj result eqn

end CertiLean.EmitC.ArithmeticChain.Triple
