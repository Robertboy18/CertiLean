/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Cursor

/-!
# Lexicographic comparison as a Clight loop

Induct on the remaining bytes of the left input. A step with equal
leading bytes reads both and continues one byte later. Every other
case returns immediately in the same memory.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (t1 t2 t3 t4 t5)

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {l : LocalEnvironment (clightModel p rt)} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {i : Nat} {xs ys : List UInt8}

/-- The complete comparison with no disjointness or nonempty assumptions. -/
theorem Reply.loop_runs (q : Reply) (at_i : t t2 = some (.long (UInt64.ofNat i)))
    (left : Cursor m t t4 t1 i xs) (right : Cursor m t t5 t3 i ys) :
    Runs (clightModel p rt) l uint8Type q.loop t m
      (.returned (.int (q.encode (compare xs ys))) m) := by
  induction xs generalizing ys i t with
  | nil =>
    cases ys with
    | nil =>
      exact .loopReturn (.ifThenElse (decision := false) (left.test at_i) rfl
        (.ifThenElse (decision := false) (right.test at_i) rfl (q.done_runs .eq)))
    | cons =>
      exact .loopReturn (.ifThenElse (decision := false) (left.test at_i) rfl
        (.ifThenElse (decision := true) (right.test at_i) rfl (q.done_runs .lt)))
  | cons x xs ih =>
    cases ys with
    | nil =>
      exact .loopReturn (.ifThenElse (decision := true) (left.test at_i) rfl
        (.ifThenElse (decision := false) (right.test at_i) rfl (q.done_runs .gt)))
    | cons y ys =>
      have xy := left.less (l := l) right at_i
      have yx := right.less (l := l) left at_i
      rw [List.compare_cons_cons]
      by_cases lt : x < y
      · rw [decide_eq_true lt] at xy
        rw [Std.compare_eq_lt.mpr lt]
        exact .loopReturn (.ifThenElse (decision := true) (left.test at_i) rfl
          (.ifThenElse (decision := true) (right.test at_i) rfl
            (.ifThenElse (decision := true) xy rfl (q.done_runs .lt))))
      rw [decide_eq_false lt] at xy
      by_cases gt : y < x
      · rw [decide_eq_true gt] at yx
        rw [Std.compare_eq_gt.mpr gt]
        exact .loopReturn (.ifThenElse (decision := true) (left.test at_i) rfl
          (.ifThenElse (decision := true) (right.test at_i) rfl
            (.ifThenElse (decision := false) xy rfl
              (.ifThenElse (decision := true) yx rfl (q.done_runs .gt)))))
      rw [decide_eq_false gt] at yx
      rw [Std.compare_eq_eq_iff_eq.mpr (show x = y by
        rw [UInt8.lt_iff_toNat_lt] at lt gt
        exact UInt8.toNat_inj.mp (by omega))]
      have add := Utf8Position.Advance.add (p := p) (rt := rt) (m := m)
        (v := fun _ _ => none) at_i (k := 1) (by decide) (by decide)
      exact .loopNext (.ifThenElse (decision := true) (left.test at_i) rfl
        (.ifThenElse (decision := true) (right.test at_i) rfl
          (.ifThenElse (decision := false) xy rfl
            (.ifThenElse (decision := false) yx rfl (.setTemp (Utf8Validate.evaluate add))))))
        (.inl rfl) .skip (ih rfl (left.next (by decide +kernel) (by decide +kernel))
          (right.next (by decide +kernel) (by decide +kernel)))

end CertiLean.Tactic.Header.Inline.ByteOrder
