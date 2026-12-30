/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.String.Memcmp

/-!
# Sign dependence of the byte comparison wrappers

The C++ wrappers in runtime/object.cpp lines 2263–2299 and 2609–2634
test a signed `int` returned by `std::memcmp`. On equal prefixes the
whole-buffer operations compare lengths. These lemmas justify lowering
the calls to unsigned-byte lexicographic comparison for **any** signed
return magnitude with the specified sign. There is no claim about a
particular libc implementation.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- What each caller returns after observing the comparison result. -/
inductive Reply
  | equal
  | less
  | order

def Reply.encode : Reply → Ordering → UInt32
  | .equal => eqCode
  | .less => ltCode
  | .order => orderingCode

/-- The only part of the result specified by `memcmp`. -/
def sign (r : Int) : Ordering :=
  if r < 0 then .lt else if 0 < r then .gt else .eq

/-- The three consumers of the result on equal-length slices. -/
def Reply.slice : Reply → Int → UInt32
  | .equal, r => if r = 0 then 1 else 0
  | .less, r => if r < 0 then 1 else 0
  | .order, r => if r < 0 then 0 else if 0 < r then 2 else 1

theorem Reply.slice_eq (q : Reply) {r : Int} {x y : List UInt8}
    (specified : sign r = compare x y) :
    q.slice r = q.encode (compare x y) := by
  rw [← specified]
  cases q <;> simp only [slice, sign, encode]
    <;> (repeat' split) <;> first | rfl | omega

/-- The result of comparing the shorter length of two buffers. -/
def common (x y : List UInt8) : Ordering :=
  compare (x.take (min x.length y.length)) (y.take (min x.length y.length))

/-- The four ordered tests of the two three-way comparison wrappers. -/
theorem order_of_sign {r : Int} {x y : List UInt8} (specified : sign r = common x y) :
    (if r < 0 then 0 else if 0 < r then 2 else if x.length < y.length then 0
      else if y.length < x.length then 2 else 1) = orderingCode (compare x y) := by
  rw [List.compare_eq_compare_take_min_then]
  change _ = orderingCode ((common x y).then _)
  rw [← specified, sign, Nat.compare_eq_ite_lt]
  (repeat' split) <;> rfl

/-- The short-circuit test of the strict order wrappers. -/
theorem less_of_sign {r : Int} {x y : List UInt8} (specified : sign r = common x y) :
    (if r < 0 ∨ (r = 0 ∧ x.length < y.length) then 1 else 0) = ltCode (compare x y) := by
  rw [List.compare_eq_compare_take_min_then]
  change _ = ltCode ((common x y).then _)
  rw [← specified, sign, Nat.compare_eq_ite_lt]
  (repeat' split) <;> first | rfl | omega

end CertiLean.Tactic.Header.Inline.ByteOrder
