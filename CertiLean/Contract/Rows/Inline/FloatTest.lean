/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.BitCast
public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Contract.Rows.Inline.Floats

/-!
# Lowering IEEE classification to Clight

The three C++ classification builtins in Lean 4.37.0's runtime/object.cpp
test the exponent and fraction of the argument. This file gives their
Clight lowering and proves it against the existing IEEE bit predicates
of the concrete model, on every bit pattern. The tests do not inspect
the sign or perform floating-point arithmetic on a signaling NaN.

The source identification of the builtins is part of the transcription.
The proof evaluates all the masks and comparisons in Clight. There are
no calls to an external classifier and no assumptions about such calls.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Floats

open CertiLean.CompCert.V318 ClightSemantics Concrete
open CertiLean.CompCert.V318.Clight (CType Expr)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC ScalarClight

/-- The three unary IEEE classifications of runtime/object.cpp. -/
inductive Classification
  | nan
  | finite
  | infinity

namespace Format

/-- The unsigned integer type holding the representation of a float. -/
def unsigned : Format → CType
  | .double => uint64Type
  | .single => uint32Type

def integer : (f : Format) → f.Bits → Value
  | .double, w => .long w
  | .single, w => .int w

theorem bytes (f : Format) (w : f.Bits) :
    BitCast.SameBytes f.type (f.value w) f.unsigned (f.integer w) := by
  cases f
  · exact BitCast.double w
  · exact BitCast.single w

def literal : (f : Format) → f.Bits → Expr
  | .double, w => .constLong w uint64Type
  | .single, w => .constInt w uint32Type

def exponent : (f : Format) → f.Bits
  | .double => 0x7ff0000000000000
  | .single => 0x7f800000

def fraction : (f : Format) → f.Bits
  | .double => 0x000fffffffffffff
  | .single => 0x007fffff

/-- Check whether a field of `bits` has the given value (or differs
from it). Both operands of the comparison have the same unsigned type. -/
def field (f : Format) (bits : Expr) (mask value : f.Bits) (equal : Bool) : Expr :=
  .binary (if equal then .equal else .notEqual)
    (.binary .and bits (f.literal mask) f.unsigned) (f.literal value) signedIntType

/-- The normalized test on the unsigned representation. The conjunction
of two zero-or-one comparison results is an integer bitwise and. -/
def test (f : Format) (op : Classification) (bits : Expr) : Expr :=
  match op with
  | .finite => f.field bits f.exponent f.exponent false
  | .nan => .binary .and (f.field bits f.exponent f.exponent true)
      (f.field bits f.fraction f.zero false) signedIntType
  | .infinity => .binary .and (f.field bits f.exponent f.exponent true)
      (f.field bits f.fraction f.zero true) signedIntType

/-- The predicates already used by the model of float values. -/
def classify : (f : Format) → Classification → f.Bits → Bool
  | .double, .nan, w => FloatFormat.isNaN w
  | .double, .finite, w => FloatFormat.isFinite w
  | .double, .infinity, w => FloatFormat.isInf w
  | .single, .nan, w => FloatFormat.isNaN w
  | .single, .finite, w => FloatFormat.isFinite w
  | .single, .infinity, w => FloatFormat.isInf w

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)} {temps : TempEnvironment (clightModel p rt)}
  {m : Memory.State} {f : Format} {w : f.Bits} {e : Expr}

def fieldTest : (f : Format) → f.Bits → f.Bits → f.Bits → Bool → Bool
  | .double, w, mask, value, true => decide (w &&& mask = value)
  | .double, w, mask, value, false => decide (w &&& mask ≠ value)
  | .single, w, mask, value, true => decide (w &&& mask = value)
  | .single, w, mask, value, false => decide (w &&& mask ≠ value)

theorem field_eval (mask value : f.Bits) (equal : Bool) (typed : e.typeOf = f.unsigned)
    (bits : EvalExpr (clightModel p rt) locals temps m e (f.integer w)) :
    EvalExpr (clightModel p rt) locals temps m (f.field e mask value equal)
      (Scalar.valueOfBool (f.fieldTest w mask value equal)) := by
  cases f with
  | double =>
    have masked : EvalExpr (clightModel p rt) locals temps m
        (.binary .and e (.constLong mask uint64Type) uint64Type) (.long (w &&& mask)) :=
      .binary bits .constLong (by rw [typed]; rfl)
    cases equal
    · refine .binary masked .constLong ?_
      simp only [fieldTest, decide_not]
      exact congrArg (fun b => some (Scalar.valueOfBool (!b)))
        (ObjectBody.equal_decide UInt64.toBitVec_inj.mp (w &&& mask) value)
    · exact .binary masked .constLong (ObjectBody.equal_words _ _ _)
  | single =>
    have masked : EvalExpr (clightModel p rt) locals temps m
        (.binary .and e (.constInt mask uint32Type) uint32Type) (.int (w &&& mask)) :=
      .binary bits .constInt (by rw [typed]; rfl)
    cases equal
    · refine .binary masked .constInt ?_
      simp only [fieldTest, decide_not]
      exact congrArg (fun b => some (Scalar.valueOfBool (!b)))
        (ObjectBody.equal_decide UInt32.toBitVec_inj.mp (w &&& mask) value)
    · exact .binary masked .constInt (congrArg (fun b => some (Scalar.valueOfBool b))
        (ObjectBody.equal_decide UInt32.toBitVec_inj.mp (w &&& mask) value))

private theorem and_eval {a b : Expr} {u v : Bool}
    (ta : a.typeOf = signedIntType) (tb : b.typeOf = signedIntType)
    (first : EvalExpr (clightModel p rt) locals temps m a (Scalar.valueOfBool u))
    (second : EvalExpr (clightModel p rt) locals temps m b (Scalar.valueOfBool v)) :
    EvalExpr (clightModel p rt) locals temps m (.binary .and a b signedIntType)
      (Scalar.valueOfBool (u && v)) :=
  .binary first second (by rw [ta, tb]; cases u <;> cases v <;> rfl)

/-- The unsigned masks implement the existing IEEE predicates for both
formats, including infinities and all signaling and quiet NaNs. -/
theorem test_eval (op : Classification) (typed : e.typeOf = f.unsigned)
    (bits : EvalExpr (clightModel p rt) locals temps m e (f.integer w)) :
    EvalExpr (clightModel p rt) locals temps m (f.test op e)
      (Scalar.valueOfBool (f.classify op w)) := by
  cases op with
  | finite =>
    have h := field_eval f.exponent f.exponent false typed bits
    cases f <;> exact h
  | nan =>
    have h := and_eval rfl rfl (field_eval f.exponent f.exponent true typed bits)
      (field_eval f.fraction f.zero false typed bits)
    cases f <;> simp only [classify, FloatFormat.isNaN, Bool.decide_and] <;> exact h
  | infinity =>
    have h := and_eval rfl rfl (field_eval f.exponent f.exponent true typed bits)
      (field_eval f.fraction f.zero true typed bits)
    cases f <;> simp only [classify, FloatFormat.isInf, Bool.decide_and] <;> exact h

theorem test_type (f : Format) (op : Classification) (e : Expr) :
    (f.test op e).typeOf = signedIntType := by
  cases op <;> rfl

local notation "a" => LP64ClightContext.sourceIdentifier "a"

/-- runtime/object.cpp lines 2007–2009 and 2059–2061. Keep the
explicit conversion to C++ bool and the return conversion to uint8_t. -/
def predicate (f : Format) (op : Classification) : Clight.Function :=
  BitCast.unary a f.type uint8Type <| .return <| some <| .cast
    (f.test op (BitCast.read a f.type f.unsigned)) boolType

theorem predicate_computes (f : Format) (op : Classification) (w : f.Bits) :
    Computes p rt (f.predicate op) [f.value w] (.int (f.classify op w).toUInt8.toUInt32) := by
  refine (f.bytes w).computes ?_
  intro locals temps m k _ bits final free
  have tested := test_eval op rfl bits
  have asBool : EvalExpr (clightModel p rt) locals temps m
      (.cast (f.test op (BitCast.read a f.type f.unsigned)) boolType)
      (Scalar.valueOfBool (f.classify op w)) :=
    .cast tested (by rw [test_type]; cases f.classify op w <;> rfl)
  exact ⟨_, .single (.returnSome asBool (by cases f.classify op w <;> rfl) free)⟩

end Format

end CertiLean.Tactic.Header.Inline.Floats
