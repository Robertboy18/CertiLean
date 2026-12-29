/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-!
# Controls for numerical caller certificates

Check that the generated argument order matters independently of source
simplification. A single object slot cannot supply two arbitrary numbers,
while two distinct slots can both hold the same MPZ pointer.
-/

namespace CertiLean.Tactic.NumericControls

open CompCert.V318 Concrete Concrete.Runtime
open EmitC Header.Inline
open Header.Inline.ObjectBody (object)

structure Bounds where
  lo : Nat
  hi : Nat

def gap (b : Bounds) : Nat := b.hi - b.lo

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gap

example (b : Bounds) :
    NaturalOperands.Computes gap.certified.input
      ((NaturalOperands.inspect gap.certified.function 0 [0, 1] true).get (by decide +kernel))
      b.lo b.hi (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent)
        (fun n => n) (fun _ _ h => h)) (gap b) :=
  gap.certified.total b

/-- The generated binary call after both projections. -/
private def arguments : Clight.Statement → Option (Clight.Ident × Clight.Ident)
  | .label _ body => arguments body
  | .sequence (.sequence (.sequence _ (.call _ _ [.variable x _, .variable y _])) _) _ =>
    some (x, y)
  | .sequence _ next => arguments next
  | _ => none

-- The compiler reads lo first and passes it second to subtraction.
example (fs) :
    ¬ NaturalOperands.Checked gap.certified.input
      ((NaturalOperands.inspect gap.certified.function 0 [0, 1] false).get (by decide +kernel))
      object fs := by
  intro h
  have bad := congrArg (fun f => arguments f.body) h.shape
  revert bad
  decide +kernel

example :
    (NaturalOperands.inspect gap.certified.function 0 [0, 0] true).isNone = true := by
  decide +kernel

-- The numeral must be the exponent in the rule with a bounded literal.
example {i fs} {l : NaturalOperands.Layout} (reversed : l.reverse = true) :
    ¬ NaturalOperands.Operation i l .shiftRight fs := by
  intro h
  rcases h.allowed with free | ⟨order, _⟩
  · contradiction
  · rw [reversed] at order
    contradiction

-- Aliasing fixes the number even for two distinct positions.
example {m : Memory.State} {b : Block} {i j : Fin 256} {v : Value} {a c : Nat}
    (left : NumericField.Holds .natural m b i v a)
    (right : NumericField.Holds .natural m b j v c) : a = c :=
  Option.some.inj (left.number.value.symm.trans right.number.value)

-- With arbitrary-precision numbers the selected data are realizable.
example (a c : Nat) :=
  NumericField.placePair (i := 0) (j := 1) (by decide) (2 ^ 130 + a) (2 ^ 130 + c)

-- An even low word or an MPZ pointer holding a small natural cannot
-- represent an input number under the selected codec.
example (m : Memory.State) : MpzGhost.ofExtent.natOf m (.long 2) = none := rfl

example {m : Memory.State} {b : Block} (h : MpzGhost.ofExtent.mpzOf m b = some 1) :
    MpzGhost.ofExtent.natOf m (.pointer b .zero) = none := by
  rw [MpzGhost.natOf, ite_eq_left rfl, h]
  rfl

-- The LP64 precondition includes empty containers.
example : ObjectMeasure.Kind.array.Fits 0 := by
  simp only [ObjectMeasure.Kind.Fits]
  decide +kernel

example : ObjectMeasure.Kind.bytes.Fits ByteArray.empty := by
  simp only [ObjectMeasure.Kind.Fits]
  decide +kernel

example : ObjectMeasure.Kind.floats.Fits FloatArray.empty := by
  simp only [ObjectMeasure.Kind.Fits]
  decide +kernel

example : (ObjectMeasure.Kind.text .bytes).Fits "" := by
  simp only [ObjectMeasure.Kind.Fits, TextTest.Fits]
  decide +kernel

example : ¬ ObjectMeasure.Kind.array.Fits (2 ^ 63) := by
  simp only [ObjectMeasure.Kind.Fits]
  decide +kernel

end CertiLean.Tactic.NumericControls
