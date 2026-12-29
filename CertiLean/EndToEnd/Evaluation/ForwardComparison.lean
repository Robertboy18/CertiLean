/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ForwardingUnary
public import CertiLean.EndToEnd.Evaluation.MeasureCaller

/-!
# Numerical tests in an arity-reduced worker

The wrapper's sole live operand is supplied to a separately checked unary
function. Reuse the same preliminary execution and the same comparison
contract as the direct caller, retaining the preservation result needed
to resume the wrapper.
-/

@[expose] public section

namespace CertiLean.EmitC

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement
open Contract (NatComparison)
open ForwardingTest (Borrowed)

local notation "byte" => ScalarClight.uint8Type

namespace NaturalOperands

/-- A unary argument can supply both fields or a single number that
will be compared with a checked literal. -/
def Layout.borrow (j : Closing.Input) (l : Layout) (a b : Nat) : Borrowed where
  holds m v := l.setup.Holds m v a b
  covers := by
    obtain ⟨call, _, v, _, _, _, _, h⟩ := (inputs j.program (chosenBase j.program MpzGhost.ofExtent)
      l.arg l.setup a b).covers ()
    exact ⟨call.memory, v, h⟩
  cast := by
    intro m v holds
    generalize l.setup = setup at *
    cases setup with
    | direct _ => exact NumericField.canonical (k := .natural) holds
    | projected _ _ => obtain ⟨_, _, rfl, _⟩ := holds; trivial
    | pair _ _ _ => obtain ⟨_, _, _, rfl, _⟩ := holds; trivial
  preserved := by
    intro m t v holds ext
    generalize l.setup = setup at *
    cases setup with
    | direct _ => exact Numbers.Reads.preserved holds Numbers.extent.framed ext
    | projected _ _ =>
      obtain ⟨_, _, rfl, h⟩ := holds
      exact ⟨_, _, rfl, h.preserved ext⟩
    | pair _ _ _ =>
      obtain ⟨_, _, _, rfl, x, y⟩ := holds
      exact ⟨_, _, _, rfl, x.preserved ext, y.preserved ext⟩

/-- The complete worker preserves the frame of the forwarding call. -/
theorem Prepared.compare {j : Closing.Input} {l : Layout} {xs : List Value} {m : Memory.State}
    {a b : Nat} {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (ready : Prepared j l byte a b xs m)
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid j.program j.function ⟨l.callee, l.tmp, l.dst⟩ c ids)
    (ret : j.function.returnType = byte) (result : Bool)
    (eqn : NatCompare.natTest c a b = result) : ForwardingTest.Run j xs m result := by
  obtain ⟨_, _, _, _, latest, _, _, entry, frame, x, y, n, k, _, run⟩ := ready
  obtain ⟨final, kept, _, done⟩ := returnComparison (l := l) domain test ret result eqn
    entry frame x y n k latest
  exact ⟨final, kept, _, run.trans done⟩

/-- A wrapper selecting one argument and a worker loading the numerical
operands from that argument. -/
theorem forward {i j : Closing.Input} {l : Layout} {outer : DirectCall.Layout}
    {s : DirectCall.Slots 1} {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (ok : Comparison j l c ids)
    (left : l.arg.before = []) (right : l.arg.after = [])
    (wrapper : ForwardingTest.Checked i j outer s ([l.callee, ids.compare] ++ l.setup.helpers))
    (a b : Nat) (value : l.setup.value b = b) (result : Bool)
    (eqn : NatCompare.natTest c (l.pick a b) (l.pick b a) = result) :
    ForwardingTest.Computes i s (l.borrow j a b) result := by
  apply ForwardingTest.unary wrapper
  intro m v h
  have ready := start ok.checked value h [] [] (by rw [left]; rfl) (by rw [right]; rfl)
  exact ready.compare ok.domain ok.test (by rw [ok.checked.shape]; rfl) result eqn

end NaturalOperands

namespace ObjectMeasure

/-- An enclosing frame can neither invalidate an earlier source object
nor change the selected pointer within it. -/
theorem Link.preserved {f : Option NaturalOperands.Slot} {m t : Memory.State} {src obj : Block}
    (h : Link f m src obj) (ext : m.PreservesExistingBlocks t) : Link f t src obj := by
  cases f with
  | none => exact h
  | some slot => exact ⟨ext.validBlock h.1, ((ext.agrees src h.1).load _ _).symm.trans h.2⟩

/-- Preserve the exact representation of the direct size test, including
the source length bound. -/
def Reader.borrow (j : Closing.Input) (r : Reader) (k : Kind)
    (a : k.Source) (fits : k.Fits a) : Borrowed where
  holds m v := ∃ src obj, v = .pointer src .zero ∧ Link r.field m src obj ∧ k.Holds a m obj
  covers := by
    obtain ⟨call, _, src, _, obj, _, _, _, path, holds⟩ :=
      (inputs j.program (chosenBase j.program MpzGhost.ofExtent) r k a fits).covers ()
    exact ⟨call.memory, _, src, obj, rfl, path, holds⟩
  cast := by rintro m _ ⟨_, _, rfl, _, _⟩; trivial
  preserved := by
    rintro m t _ ⟨src, obj, rfl, path, holds⟩ ext
    exact ⟨src, obj, rfl, path.preserved ext, ObjectMeasure.preserved holds ext⟩

/-- The complete caller selecting one live source argument and comparing
its measured count with a literal in either order. -/
theorem forward {i j : Closing.Input} {l : Layout} {k : Kind} {c : NatComparison}
    {ids : NatCompareClight.Identifiers} {outer : DirectCall.Layout} {s : DirectCall.Slots 1}
    (ok : Checked j l k byte [l.callee, ids.compare])
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid j.program j.function ⟨l.callee, l.tmp, l.dst⟩ c ids)
    (left : l.reader.arg.before = []) (right : l.reader.arg.after = [])
    (wrapper : ForwardingTest.Checked i j outer s ([l.callee, ids.compare] ++
      CompareBranch.Literal.helpers ++ (if l.reader.field.isSome then NumericField.helpers else [])))
    (a : k.Source) (result : Bool)
    (eqn : NatCompare.natTest c (l.suffix.pick (k.count a) l.lit.value.toNat)
      (l.suffix.pick l.lit.value.toNat (k.count a)) = result) :
    ∀ fits, ForwardingTest.Computes i s (l.reader.borrow j k a fits) result := by
  intro fits
  apply ForwardingTest.unary wrapper
  rintro m _ ⟨src, obj, rfl, path, holds⟩
  have ready := start ok fits path holds [] [] (by rw [left]; rfl) (by rw [right]; rfl)
  exact ready.compare domain test (by rw [ok.shape]; rfl) result eqn

end ObjectMeasure

end CertiLean.EmitC
