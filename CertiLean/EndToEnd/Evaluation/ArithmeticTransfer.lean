/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.RetainedStep
public import CertiLean.EndToEnd.Evaluation.ArithmeticTriple

/-!
# Consuming an arithmetic intermediate

The next operation may build a result or retain its owned first argument.
In the latter case the generated decrement balances the increment, so
both paths leave exactly one fresh result available to the caller.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber

/-- A binary operation consuming a previous result. A retained result
must refer to the intermediate, never an original parameter. -/
structure Transfer {A : Type} (p : CheckedProgram) (e : Numbers.Codec A)
    (g : Clight.Function) (l : Layout) (mid c r : A) : Prop where
  abi : fundefType (.internal g) =
    .function [object, object] object Clight.defaultCallingConvention
  cast : ∀ {d : DigitTable} {m v n}, Numbers.Reads e d.ghost m v n → Scalar.CanonicalFor object v
  run : ∀ {d : DigitTable} {t u z}, Numbers.Reads e d.ghost t u mid →
    Numbers.Reads e d.ghost t z c →
    Builds p d g [l.pick u z, l.pick z u] t e r ∨
      (l.reverse = false ∧ r = mid ∧ ∃ b, u = .pointer b .zero ∧
        NatRemainder.CallRetainsNat p (chosenBase p d.ghost) d.ghost g [u, z] t u)

variable {A : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn g : Clight.Function} {m initial t : Memory.State} {xs : List Value}
  {l : Layout} {u z : Value} {mid c r : A}

/-- An operation building a fresh result is safe in either order. -/
theorem Transfer.ofBinary (op : Binary p e g (l.pick mid c) (l.pick c mid) r) :
    Transfer p e g l mid c r := by
  refine ⟨op.abi, fun h => op.cast h, ?_⟩
  intro d t u z first second
  left
  cases order : l.reverse <;> simp only [Layout.pick, order, Bool.false_eq_true, ↓reduceIte] at op ⊢
  · exact op.run first second
  · exact op.run second first

/-- Execute the second call and the first release. Preserve every
unrelated local, including aliases between original parameters. -/
theorem Transfer.step {tail : Clight.Statement}
    (op : Transfer p e g l mid c r)
    (site : Site p fn l.second g)
    (release : ExternalTarget p fn l.dec decrement [object] .void Clight.defaultCallingConvention)
    (ne : l.first.dst ≠ l.second.dst)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (first : Stored p d locals m initial initial t l.first.dst u e mid)
    (other : Reads p (chosenBase p d.ghost) locals t l.other z)
    (rz : Numbers.Reads e d.ghost t z c)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    let rt := chosenBase p d.ghost
    ∃ final w, Saved p d locals m initial final l.second.dst w e r ∧
      (∀ {x y}, x ≠ l.second.dst → Reads p rt locals t x y → Reads p rt locals final x y) ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (.sequence
          (instruction l.second (l.pick l.first.dst l.other) (l.pick l.other l.first.dst))
          (releaseThen l.dec l.first.dst tail)) .stop locals latest t) tr
        (.executing fn tail .stop locals (latest.set l.second.tmp w) final) := by
  have ru : Numbers.Reads e d.ghost t u mid := ⟨first.value, first.fresh.live⟩
  have passed : EvalExprList (clightModel p (chosenBase p d.ghost)) locals latest t
      [.variable (l.pick l.first.dst l.other) object, .variable (l.pick l.other l.first.dst) object]
      [object, object] [l.pick u z, l.pick z u] := by
    obtain ⟨_, x, hx⟩ := first.read
    obtain ⟨_, y, hy⟩ := other
    by_cases order : l.reverse = true <;> simp only [Layout.pick, order, ↓reduceIte]
    · exact .cons (.lvalue (.local y) hy) ((op.cast rz).cast_eq _)
        (.cons (.lvalue (.local x) hx) ((op.cast ru).cast_eq _) .nil)
    · exact .cons (.lvalue (.local x) hx) ((op.cast ru).cast_eq _)
        (.cons (.lvalue (.local y) hy) ((op.cast rz).cast_eq _) .nil)
  rcases op.run ru rz with built | ⟨forward, rfl, b, rfl, retain⟩
  · obtain ⟨_, w, second, call⟩ := OwnedNumber.step built op.abi release.namesNodup
      site entry first.frame latest passed
    obtain ⟨final, saved, move, _, steps⟩ := resume (tail := tail) second release entry
      (second.keep ne first.read) first.fresh (latest.set l.second.tmp w)
    obtain ⟨_, start⟩ := call (releaseThen l.dec l.first.dst tail)
    exact ⟨final, w, ⟨saved.frame, Nat.le_trans first.next saved.next,
      saved.read, freshFrom saved.fresh first.next, saved.value⟩,
      fun diff h => move (second.keep diff h), _, start.trans steps⟩
  · simp only [Layout.pick, forward, Bool.false_eq_true, ↓reduceIte] at passed ⊢
    obtain ⟨_, saved, move, _, steps⟩ := retainedStep (l := l) (tail := tail)
      retain op.abi site release ne entry first latest passed
    exact ⟨_, _, saved, move, _, steps⟩

end CertiLean.EmitC.ArithmeticChain
