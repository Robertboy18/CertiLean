/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module


public import CertiLean.Tactic.Certify.FloatData.Boxes
public import CertiLean.Runtime.RefCount.Leaf

import all CertiLean.Runtime.Box

/-!
# Reading the boxed result of an array projection

A live scalar array has no child references. Its release cannot change
the new array or any of the new boxes. In particular the order and bits
of all the elements survive the release, including for an empty input.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatData

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.Runtime
open CertiLean.Source.Model (Answer CapacityFits ScalarKind arrayObject)

/-- The box addresses are consecutive and disjoint from the old heap.
Each address holds precisely the box of the corresponding input word. -/
theorem children (xs : List UInt64) (s : State) :
    let result := Answer.runs [] (xs.map box) s
    result.1.next = s.next + xs.length ∧
    (∀ b, b < s.next → result.1.heap b = s.heap b) ∧
    result.2.length = xs.length ∧
    ∀ i x, xs[i]? = some x →
      result.2[i]? = some (.heap (s.next + i)) ∧
        result.1.heap (s.next + i) =
          some (HeapObject.initialBoxedScalar .little (.floatBits x)) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl, rfl, fun i x h => by simp at h⟩
  | cons x xs ih =>
    let head := HeapObject.initialBoxedScalar .little (.floatBits x)
    let next := (s.allocate head).1
    have one : next.next = s.next + 1 := rfl
    obtain ⟨last, earlier, length, elements⟩ := ih next
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [one, Nat.add_assoc, Nat.add_comm 1] at last
      exact last
    · intro b before
      exact (earlier b (Nat.lt_succ_of_lt before)).trans
        (State.allocate_preserves_lookup s head b (Nat.ne_of_lt before))
    · exact congrArg Nat.succ length
    · intro i word found
      cases i with
      | zero =>
        obtain rfl : x = word := Option.some.inj found
        exact ⟨rfl, (earlier s.next (Nat.lt_succ_self _)).trans (s.allocate_lookup head)⟩
      | succ i =>
        have reads := elements i word found
        rw [one, Nat.add_assoc, Nat.add_comm 1] at reads
        exact reads

variable {s t : State} {address : Address} {o : HeapObject}
  {n c : Nat} {bytes : List UInt8} {result : CertiLean.Runtime.Value}

/-- The element count read from the payload is exactly the header's size. -/
theorem count (valid : s.WellFormed RuntimeLimits.lean64)
    (found : s.heap address = some o) (payload : o.payload = .scalarArray 8 n c bytes) :
    (ScalarKind.float.elements bytes).length = n := by
  have shape := valid.validObjects _ _ found
  rw [HeapObject.Valid, payload] at shape
  exact ScalarKind.length shape.2.2.2.2.2

/-- Any live input whose output allocation fits has a source step. The
result is placed directly after the last box in the source heap. -/
theorem total (valid : s.WellFormed RuntimeLimits.lean64)
    (found : s.heap address = some o) (payload : o.payload = .scalarArray 8 n c bytes)
    (size : CapacityFits n) : ∃ t, Step [.heap address] s t (.heap (s.next + n)) := by
  let xs := ScalarKind.float.elements bytes
  let children' := Answer.runs [] (xs.map box) s
  let made := (answer xs).run [] s
  have length : xs.length = n := count valid found payload
  obtain ⟨last, earlier, -⟩ := children xs s
  have next : children'.1.next = s.next + n := last.trans (congrArg _ length)
  have below := valid.heapBelowNext _ _ found
  have prior : ∀ i, address < s.next + i :=
    fun i => Nat.lt_of_lt_of_le below (Nat.le_add_right _ i)
  have old : made.1.heap address = some o :=
    (State.allocate_preserves_lookup children'.1 (arrayObject xs.length children'.2)
      address (by rw [next]; exact Nat.ne_of_lt (prior n))).trans
      ((earlier _ below).trans found)
  have leaf : o.payload.synchronousChildren? = some [] := by rw [payload]; rfl
  obtain ⟨t, released⟩ := ReferenceDecrement.leaf_exists (check := true) old leaf
    (valid.validObjects _ _ found).1
  cases released with
  | genericHeap _ release =>
    exact ⟨t, address, o, n, c, bytes, rfl, found, payload, length.symm ▸ size,
      congrArg CertiLean.Runtime.Value.heap next.symm, release⟩

/-- Every source step, for any starting count, leaves a counted array of
the actual size and capacity. Unboxing each element in the final heap
recovers the exact input bits at that position. -/
theorem reads (valid : s.WellFormed RuntimeLimits.lean64)
    (found : s.heap address = some o) (payload : o.payload = .scalarArray 8 n c bytes)
    (step : Step [.heap address] s t result) :
    result = .heap (s.next + n) ∧ ∃ values, values.length = n ∧
      t.heap (s.next + n) = some (arrayObject n values) ∧
      ∀ i x, (ScalarKind.float.elements bytes)[i]? = some x →
        values[i]? = some (.heap (s.next + i)) ∧
        UnboxEvaluation .little ImpureType.float (.heap (s.next + i)) t t
          (.scalar (.floatBits x)) := by
  obtain ⟨_, _, _, _, _, same, old, shape, _, rfl, release⟩ := step
  cases same
  cases Option.some.inj (found.symm.trans old)
  cases shape.symm.trans payload
  let xs := ScalarKind.float.elements bytes
  let made := Answer.runs [] (xs.map box) s
  have length : xs.length = n := count valid found payload
  obtain ⟨last, earlier, len, elements⟩ := children xs s
  have next : made.1.next = s.next + n := last.trans (congrArg _ length)
  have below := valid.heapBelowNext _ _ found
  have prior : ∀ i, address < s.next + i :=
    fun i => Nat.lt_of_lt_of_le below (Nat.le_add_right _ i)
  let array := arrayObject xs.length made.2
  have kept : (made.1.allocate array).1.heap address = some o :=
    (State.allocate_preserves_lookup made.1 array address
      (by rw [next]; exact Nat.ne_of_lt (prior n))).trans
      ((earlier _ below).trans found)
  have step' : ReferenceDecrement (.heap address) 1 true false none
      (made.1.allocate array).1 t := .genericHeap rfl release
  have leaf : o.payload.synchronousChildren? = some [] := by rw [payload]; rfl
  refine ⟨congrArg CertiLean.Runtime.Value.heap next, made.2, len.trans length, ?_, ?_⟩
  · rw [step'.leaf_other kept leaf (Nat.ne_of_gt (prior n)), ← next, State.allocate_lookup]
    exact congrArg (fun k => some (arrayObject k made.2)) length
  · intro i x atIndex
    obtain ⟨pointer, boxed⟩ := elements i x atIndex
    have inside : i < xs.length := List.getElem?_eq_some_iff.mp atIndex |>.choose
    have final : t.heap (s.next + i) =
        some (HeapObject.initialBoxedScalar .little (.floatBits x)) := by
      rw [step'.leaf_other kept leaf (Nat.ne_of_gt (prior i)),
        State.allocate_preserves_lookup _ _ _ (by
          rw [next, ← length]
          exact Nat.ne_of_lt (Nat.add_lt_add_left inside _))]
      exact boxed
    exact ⟨pointer, .float final rfl rfl rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime.FloatData
