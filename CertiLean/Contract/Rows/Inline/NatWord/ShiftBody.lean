/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.NatWord.Tag
public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Contract.Rows.Inline.ToNat
public import CertiLean.Simulation.Rows.Unsigned
public import CertiLean.Contract.Rows.Nat.Shift

/-!
# The fast path of `lean_nat_shiftl`

Lean 4.37.0, lean.h:1891–1908. The first test after unboxing is for
zero, before even the representation of the count is inspected. For a
nonzero base the two last comparisons check both that the result can be
tagged and that the shift lost no bits. Each comparison is a separate
branch, preserving the short circuit. `LEAN_LIKELY` is a branch hint.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.NatWord.Shift

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (arg1 arg2 object sizeTemp size t1 t2 t3 t4)

local notation "cName" => LP64ClightContext.sourceIdentifier

def isZero : Expr := .binary .equal (sizeTemp t2) (.constInt 0 signedIntType) signedIntType
def belowWidth : Expr := .binary .less (sizeTemp t3) (UIntHeaderClight.sizeBits size) signedIntType
def limit : Expr := .binary .shiftRight (.constLong 18446744073709551615 size) one size
def fitsTag : Expr := .binary .lessEqual (sizeTemp t4) limit signedIntType
def reversible : Expr := .binary .equal (.binary .shiftRight (sizeTemp t4) (sizeTemp t3) size) (sizeTemp t2) signedIntType

def trial : Statement :=
  .sequence (.setTemp t4 (.binary .shiftLeft (sizeTemp t2) (sizeTemp t3) size))
    (.ifThenElse fitsTag
      (.ifThenElse reversible (.return (some (boxed (sizeTemp t4)))) .skip) .skip)

def nonzero : Statement :=
  .ifThenElse (scalar arg2)
    (.sequence (.setTemp t3 (unboxed arg2)) (.ifThenElse belowWidth trial .skip)) .skip

def fast : Statement :=
  .ifThenElse (scalar arg1)
    (.sequence (.setTemp t2 (unboxed arg1))
      (.sequence (.ifThenElse isZero (.return (some arg1)) .skip) nonzero)) .skip

def slow : Statement :=
  .sequence (.call (some t1)
    (.variable (cName "lean_nat_big_shiftl")
      (.function [object, object] object Clight.defaultCallingConvention)) [arg1, arg2])
    (.return (some (.tempVariable t1 object)))

def function : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a1", object), (cName "a2", object)]
  variables := []
  temporaries := [(t1, object), (t2, size), (t3, size), (t4, size)]
  body := .sequence fast slow

def code : Code where
  symbol := "lean_nat_shiftl"
  function := function

/-- The scalar model already proves the shift range, both successful
comparisons, and the exact returned word for a nonzero base. -/
theorem fast_checks {a b : Nat} (ha : a < Source.Model.bound)
    (hb : b < Source.Model.bound) (positive : a ≠ 0) (fits : a <<< b < Source.Model.bound) :
    let x := UInt64.ofNat a
    let y := UInt64.ofNat b
    let r := x <<< y
    x ≠ 0 ∧ y < 64 ∧ r ≤ Contract.NatArith.maxSmall ∧ r >>> y = x ∧
      taggedWord r.toNat = taggedWord (a <<< b) := by
  have nz : UInt64.ofNat a ≠ 0 := by
    intro h
    apply positive
    rw [← UInt64.toNat_ofNat_of_lt' (Nat.lt_trans ha (by decide)), h]
    rfl
  have success := Contract.NatCall.shiftFast_tagged ha hb
  simp only [Contract.NatCall.shiftFast, Contract.OfNat.taggedWord_shiftRight ha,
    Contract.OfNat.taggedWord_shiftRight hb, ite_eq_right nz, ite_eq_left fits] at success
  split at success
  · rename_i short
    split at success
    · rename_i ok
      exact ⟨nz, short, ok.1, ok.2, Value.long.inj (Option.some.inj success)⟩
    · contradiction
  · contradiction

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {mem : Memory.State}

/-- Compare `size_t` with the signed literal zero after promotion. -/
theorem test_zero {x : UInt64} (read : temps t2 = some (.long x)) :
    EvalExpr (clightModel p rt) locals temps mem isZero
      (Scalar.valueOfBool (decide (x = 0))) :=
  .binary (.temp read) .constInt (ObjectBody.equal_words x 0 mem)

/-- The guard on the shift amount uses the LP64 width. -/
theorem test_width {y : UInt64} (h : temps t3 = some (.long y)) (short : y < 64) :
    EvalExpr (clightModel p rt) locals temps mem belowWidth (.int 1) := by
  have width : EvalExpr (clightModel p rt) locals temps mem
      (UIntHeaderClight.sizeBits size) (.long 64) :=
    .binary .sizeOf .constInt (UIntType.binary_mul_sizeBits mem)
  refine .binary (.temp h) width ?_
  change some (Scalar.valueOfBool (decide (y.toNat < (64 : UInt64).toNat))) = _
  rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mp short)]
  rfl

/-- `r <= SIZE_MAX >> 1` is true on the fast path. -/
theorem test_limit {r : UInt64} (h : temps t4 = some (.long r))
    (small : r ≤ Contract.NatArith.maxSmall) :
    EvalExpr (clightModel p rt) locals temps mem fitsTag (.int 1) := by
  have bound : EvalExpr (clightModel p rt) locals temps mem limit (.long Contract.NatArith.maxSmall) :=
    .binary .constLong .constInt (Clight1Literal.sizeMaximum_shiftRight p rt mem)
  refine .binary (.temp h) bound ?_
  change some (Scalar.valueOfBool (decide (r.toNat ≤ Contract.NatArith.maxSmall.toNat))) = _
  rw [decide_eq_true (UInt64.le_iff_toNat_le.mp small)]
  rfl

end CertiLean.Tactic.Header.Inline.NatWord.Shift
