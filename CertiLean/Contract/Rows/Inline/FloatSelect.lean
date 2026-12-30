/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.FloatChoice
public import CertiLean.Contract.Rows.Inline.FloatPair

/-!
# Running the portable extrema branches of lean.h

This is the explicit alternative to the elementwise compiler builtins
in lean.h. It is selected when the compiler lacks the corresponding
builtin. The short-circuit tests are expanded to branches. Repeated
classification of an unchanged argument is shared and the discarded
pure comparison has no effect in the Clight model. The NaN test and
signbit use the actual bytes of the two parameters. No property about
the compiler builtins or floating-point exception flags is required.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Extremum

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC ScalarClight

local notation "aId" => LP64ClightContext.sourceIdentifier "a"
local notation "bId" => LP64ClightContext.sourceIdentifier "b"

def nanTest (f : Width) (name : Clight.Ident) : Expr :=
  f.test .nan (BitCast.read name f.type f.unsigned)

def signTest (f : Width) : Expr :=
  f.field (BitCast.read aId f.type f.unsigned) (signMask f) f.zero false

def compare (f : Width) (op : Clight.BinaryOperation) : Expr :=
  .binary op (.variable aId f.type) (.variable bId f.type) signedIntType

def left (f : Width) : Statement := .return (some (.variable aId f.type))
def right (f : Width) : Statement := .return (some (.variable bId f.type))
def sum (f : Width) : Statement :=
  .return (some (.binary .add (.variable aId f.type) (.variable bId f.type) f.type))

/-- For equal inputs, the sign bit selects the correct signed zero.
For unequal inputs, use the strict comparison of the requested order. -/
def ordinary (f : Width) (high : Bool) : Statement :=
  .ifThenElse (compare f .equal)
    (.ifThenElse (signTest f) (if high then right f else left f) (if high then left f else right f))
    (.ifThenElse (compare f (if high then .greater else .less)) (left f) (right f))

/-- Return the sum on a propagating NaN path, and the other operand
when the number variant sees just one NaN. -/
def body (f : Width) (op : Mode) : Statement :=
  .ifThenElse (nanTest f aId)
    (if op.number then .ifThenElse (nanTest f bId) (sum f) (right f) else sum f)
    (.ifThenElse (nanTest f bId) (if op.number then left f else sum f) (ordinary f op.high))

def function (f : Width) (op : Mode) : Clight.Function :=
  BitCast.pair aId bId f.type f.type (body f op)

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)} {temps : TempEnvironment (clightModel p rt)}
  {m : Memory.State} {k : Continuation (clightModel p rt)} {fn : Clight.Function}
  {f : Width} {x y : f.Bits}

private abbrev Returns (fn : Clight.Function) (locals : LocalEnvironment (clightModel p rt))
    (temps : TempEnvironment (clightModel p rt)) (m : Memory.State)
    (k : Continuation (clightModel p rt)) (f : Width) (s : Statement) (w : f.Bits) : Prop :=
  Reaches (Clight1FunctionEntry p rt) fn locals m k (.executing fn s k locals temps m)
    (.returned (f.value w))

private theorem branch {e : Expr} {b : Bool} {s t : Statement}
    (test : EvalExpr (clightModel p rt) locals temps m e (Scalar.valueOfBool b))
    (typed : e.typeOf = signedIntType)
    (yes : Returns fn locals temps m k f s x) (no : Returns fn locals temps m k f t y) :
    Returns fn locals temps m k f (.ifThenElse e s t) (if b then x else y) := by
  have truth : (clightModel p rt).boolValue (Scalar.valueOfBool b) e.typeOf m = some b := by
    rw [typed]
    cases b <;> rfl
  refine Reaches.prepend (.single (.ifThenElse test truth)) ?_
  cases b
  · exact no
  · exact yes

private theorem ordered_returns (high : Bool)
    (first : Returns fn locals temps m k f (left f) x)
    (second : Returns fn locals temps m k f (right f) y)
    {observed : Tests}
    (eq : EvalExpr (clightModel p rt) locals temps m (compare f .equal)
      (Scalar.valueOfBool observed.equal))
    (sign : EvalExpr (clightModel p rt) locals temps m (signTest f)
      (Scalar.valueOfBool observed.negative))
    (lt : EvalExpr (clightModel p rt) locals temps m (compare f .less)
      (Scalar.valueOfBool observed.less))
    (gt : EvalExpr (clightModel p rt) locals temps m (compare f .greater)
      (Scalar.valueOfBool observed.greater)) :
    Returns fn locals temps m k f (ordinary f high)
      (if observed.equal then (if observed.negative != high then x else y)
        else if (if high then observed.greater else observed.less) then x else y) := by
  have tie : (if observed.negative != high then x else y) =
      if observed.negative then (if high then y else x) else (if high then x else y) := by
    cases observed.negative <;> cases high <;> rfl
  rw [tie]
  cases high
  · exact branch eq rfl (branch sign rfl first second) (branch lt rfl first second)
  · exact branch eq rfl (branch sign rfl second first) (branch gt rfl first second)

private theorem selection (op : Mode) (observed : Tests) (z : f.Bits)
    (first : Returns fn locals temps m k f (left f) x)
    (second : Returns fn locals temps m k f (right f) y)
    (added : Returns fn locals temps m k f (sum f) z)
    (an : EvalExpr (clightModel p rt) locals temps m (nanTest f aId)
      (Scalar.valueOfBool observed.firstNaN))
    (bn : EvalExpr (clightModel p rt) locals temps m (nanTest f bId)
      (Scalar.valueOfBool observed.secondNaN))
    (eq : EvalExpr (clightModel p rt) locals temps m (compare f .equal)
      (Scalar.valueOfBool observed.equal))
    (sign : EvalExpr (clightModel p rt) locals temps m (signTest f)
      (Scalar.valueOfBool observed.negative))
    (lt : EvalExpr (clightModel p rt) locals temps m (compare f .less)
      (Scalar.valueOfBool observed.less))
    (gt : EvalExpr (clightModel p rt) locals temps m (compare f .greater)
      (Scalar.valueOfBool observed.greater)) :
    Returns fn locals temps m k f (body f op) (choose op observed x y z) := by
  have regular := ordered_returns op.high first second (observed := observed) eq sign lt gt
  have propagate : (if op.number && !observed.secondNaN then y else z) =
      if op.number then (if observed.secondNaN then z else y) else z := by
    cases op.number <;> cases observed.secondNaN <;> rfl
  unfold choose
  rw [propagate]
  obtain ⟨high, number⟩ := op
  cases number
  · exact branch an rfl added (branch bn rfl added regular)
  · have mixed := branch bn rfl added second
    exact branch an rfl mixed (branch bn rfl first regular)

/-- The exact word returned by the portable branch on every pair of
arguments, before reading it back through the source float relation. -/
theorem computes (f : Width) (op : Mode) (x y : f.Bits) :
    Computes p rt (function f op) [f.value x, f.value y] (f.value (result f op x y)) := by
  refine (f.bytes x).computesPair (f.bytes y) (by decide +kernel) ?_
  intro locals temps m k a b wa wb
  have sumEval : EvalExpr (clightModel p rt) locals temps m
      (.binary .add (.variable aId f.type) (.variable bId f.type) f.type)
      (f.value (add f x y)) := .binary a b (by cases f <;> rfl)
  refine selection op (tests f x y) (add f x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ free => ⟨_, .single (.returnSome a (f.value_casts x m) free)⟩
  · exact fun _ free => ⟨_, .single (.returnSome b (f.value_casts y m) free)⟩
  · exact fun _ free => ⟨_, .single (.returnSome sumEval (f.value_casts _ m) free)⟩
  · have h := Floats.Format.test_eval .nan rfl wa
    cases f <;> exact h
  · have h := Floats.Format.test_eval .nan rfl wb
    cases f <;> exact h
  · exact .binary a b (by cases f <;> rfl)
  · have h := Floats.Format.field_eval (signMask f) f.zero false rfl wa
    cases f <;> exact h
  · exact .binary a b (by cases f <;> rfl)
  · exact .binary a b (by cases f <;> rfl)

end CertiLean.Tactic.Header.Inline.Extremum
