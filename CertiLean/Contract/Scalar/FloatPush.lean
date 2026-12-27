/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Series

import all Init.Data.FloatArray.Basic

/-!
# The value returned by a sequence of `lean_float_array_push` calls

The proof relates the registered runtime rule to Lean's `FloatArray.push`
and to the whole sequence of appends used in `List.toFloatArray`. It begins
with the scalar arguments to the calls. Traversal and release of the linked
list belong to the caller.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray

open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Source.Model.ScalarPush (capacity)

variable {m out : Memory.State} {a : FloatArray} {c : Nat} {p v : Value} {xs : List Float}

/-- A newly reserved, empty scalar array is a valid starting point for
the sequence. No unused data slot needs an initial value. -/
theorem reserved {k : ScalarKind} (built : ScalarReserve.Stores k m 0 c out)
    (small : c < k.capacityLimit) :
    ArrayAt k out (.pointer m.nextBlock Offset.zero) [] c := by
  refine ⟨Nat.zero_le _, built.layout.empty, _, 1, rfl, ?_,
    space_of_layout built.layout (ScalarKind.capacity_fits small).2⟩
  unfold Memory.State.validBlock
  rw [built.frame.1, FrontendHelpers.positiveSucc_toNat]
  omega

/-- The bit-exact postcondition of the registered runtime rule on every
Lean array and every input double. -/
theorem float_push (ghost : MpzGhost) (x : Float)
    (held : ArrayAt .float m p (a.data.toList.map Float.toBits) c)
    (step : floatArrayPushEntry.rule ghost [p, .float x.toBits] m v out) :
    ArrayAt .float out v ((a.push x).data.toList.map Float.toBits) (capacity (a.size + 1) c) := by
  have after := ArrayAt.next (k := .float) (x := x.toBits) (v := v) (out := out) held step
  cases a
  simpa [FloatArray.push, FloatArray.size] using after

/-- Lean's tail-recursive loop appends its entire input in order. The
accumulator may already contain any sequence of doubles. -/
private theorem toFloatArray_loop (ys : List Float) (a : FloatArray) :
    (List.toFloatArray.loop ys a).data.toList = a.data.toList ++ ys := by
  induction ys generalizing a with
  | nil => simp [List.toFloatArray.loop]
  | cons _ _ ih =>
    cases a
    rw [List.toFloatArray.loop, ih]
    simp [FloatArray.push]

/-- The list underlying Lean's result is exactly the input list. -/
theorem toFloatArray_data (ys : List Float) : ys.toFloatArray.data.toList = ys := by
  unfold List.toFloatArray
  rw [toFloatArray_loop]
  rfl

/-- A run on any empty buffer returns all bits of Lean's conversion in order. -/
theorem toFloatArray (initial : ArrayAt .float m p [] c)
    (calls : Appends .float (xs.map Float.toBits) m p out v) :
    ArrayAt .float out v (xs.toFloatArray.data.toList.map Float.toBits)
      (finalCapacity 0 c xs.length) := by
  simpa [toFloatArray_data] using calls.result initial

/-- Exact existence criterion for the append sequence. This also applies
to a persistent empty buffer supplied by the program's initializer. -/
theorem toFloatArray_runs (initial : ArrayAt .float m p [] c) :
    (∃ out v, Appends .float (xs.map Float.toBits) m p out v) ↔ Fits .float 0 c xs.length := by
  constructor
  · rintro ⟨_, _, step⟩
    simpa using step.fits initial
  · intro small
    exact initial.appends (by simpa using small)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray
