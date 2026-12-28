/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Counted.TableProfile
public import CertiLean.Source.Claim.TableHeap
public import CertiLean.Source.Claim.ScalarArray

import all CertiLean.Runtime.Box
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The managed result of `FloatArray.data`

Lean 4.37.0, runtime/object.cpp:2779–2790, reads each double in order,
allocates a separate box for it in an ordinary array and releases the
consumed scalar array. `Answer` describes the resulting object tree,
independently of which C block is allocated first.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatData

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.Runtime (State Scalar HeapObject BoxEvaluation UnboxEvaluation SynchronousRelease)
open CertiLean.Source.Model (Answer CapacityFits ScalarKind)

/-- A fresh tag-zero box. Lean's LP64 accessor writes the raw double at
offset zero of the scalar area (lean.h:3267–3271, 969–972). -/
def box (x : UInt64) : Answer :=
  .node 0 [] (((Scalar.floatBits x).storedBytes? .little).getD [])

/-- A boxed array with one independent child per element. -/
def answer (xs : List UInt64) : Answer := .array xs.length (xs.map box)

/-- The answer's child is the actual runtime box for this bit pattern. -/
theorem boxEvaluation (x : UInt64) (s : State) :
    BoxEvaluation .little ImpureType.float (.scalar (.floatBits x)) s
      ((box x).run [] s).1 ((box x).run [] s).2 := by
  exact .float

/-- Each boxed value unboxes to the original bits, including NaN payloads. -/
theorem roundTrip (x : UInt64) (s : State) :
    UnboxEvaluation .little ImpureType.float ((box x).run [] s).2
      ((box x).run [] s).1 ((box x).run [] s).1 (.scalar (.floatBits x)) :=
  (boxEvaluation x s).unbox

/-- The result shares no old object. -/
theorem noSharing (xs : List UInt64) : (answer xs).kept = [] := by
  change Answer.allKept (xs.map box) = []
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- The boxes carry eight bytes each. The remaining bound is exactly the
LP64 object-array allocation bound. -/
theorem fits {xs : List UInt64} (size : CapacityFits xs.length) : (answer xs).Fits := by
  refine ⟨by simp, size, ?_⟩
  change Answer.AllFit (xs.map box)
  clear size
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨rfl, ⟨by decide, by decide, ?_, trivial⟩, ih⟩
    change 8 < RuntimeLimits.lean64.maxCtorScalarBytes
    decide

/-- The scalar array payload is read exactly once, then all boxes and the
object array are new, and the input is released after copying. -/
def Step (args : List CertiLean.Runtime.Value) (s t : State) (r : CertiLean.Runtime.Value) : Prop :=
  ∃ address o n c bytes, args = [.heap address] ∧ s.heap address = some o ∧
    o.payload = .scalarArray 8 n c bytes ∧
    let xs := ScalarKind.float.elements bytes
    let made := (answer xs).run [] s
    CapacityFits xs.length ∧ r = made.2 ∧ SynchronousRelease [.heap address] made.1 [] t

/-- The sole operation is the Lean projection with an owned array parameter. -/
def table : Source.Model.CallTable Unit where
  name _ := ``FloatArray.data
  symbol _ := "lean_float_array_data"
  dropped _ := [false]
  Step _ := Step
  name_inj _ := Subsingleton.elim _ _

/-- Only counted allocations and the final release change the heap.
No source local is modified. -/
theorem frame {args s t r} (step : Step args s t r) :
    (∀ id, t.read id = s.read id) ∧ s.TableStep t := by
  obtain ⟨a, _, _, _, bytes, _, _, _, _, _, drop⟩ := step
  have made := Answer.frame [] (answer (ScalarKind.float.elements bytes)) s
  exact ⟨fun id => (drop.preserves_read id).trans (made.1 id),
    .trans made.2 (SynchronousRelease.tableStep (value? := some (.heap a)) drop)⟩

/-- Adding this table preserves source ownership and constructor checks. -/
theorem keepsInPlace {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace) :
    (p.withTable table).KeepsInPlace :=
  CheckedTable.keepsInPlace safe fun _ _ _ _ _ step => (frame step).2

end CertiLean.CompCert.V318.Concrete.Runtime.FloatData
