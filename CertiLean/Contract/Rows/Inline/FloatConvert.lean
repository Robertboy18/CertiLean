/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.FloatTest

/-!
# Canonicalizing bit conversions in the runtime

Lean 4.37.0's runtime/object.cpp, lines 2018–2035 and 2070–2087.
A non-NaN result preserves every bit, including the sign of zero.
A NaN result has the positive quiet NaN pattern of this release.

The lowering inlines the local `ret` of the conversions from bits and
writes both branches with a return. The test of `ret` uses the unsigned
word itself. The proof that both views of the parameter have identical
bytes justifies this test, including on signaling NaNs. The choice of
the implementation-defined quiet NaN of C++ is part of the pinned
translation.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Floats.Format

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC ScalarClight

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The explicitly chosen integer constants of the conversions to bits. -/
def quiet : (f : Format) → f.Bits
  | .double => 0x7ff8000000000000
  | .single => 0x7fc00000

/-- The quiet NaNs of the pinned x86-64 Linux C++ implementation. -/
def quietFloat : Format → Expr
  | .double => .constFloat 0x7ff8000000000000 float64Type
  | .single => .constSingle 0x7fc00000 float32Type

/-- The canonicalization of the concrete float model. -/
def canonical : (f : Format) → f.Bits → f.Bits
  | .double, w => FloatFormat.canonical w
  | .single, w => FloatFormat.canonical w

theorem canonical_eq (f : Format) (w : f.Bits) :
    f.canonical w = if f.classify .nan w then f.quiet else w := by
  cases f <;> rfl

/-- Both conversions branch on the same classification, with an
unsigned or a floating-point literal as the first return. -/
def branch (f : Format) (bits nan ordinary : Expr) : Statement :=
  .ifThenElse (f.test .nan bits) (.return (some nan)) (.return (some ordinary))

def toBits (f : Format) : Clight.Function :=
  let bits := BitCast.read (cName "d") f.type f.unsigned
  BitCast.unary (cName "d") f.type f.unsigned (f.branch bits (f.literal f.quiet) bits)

def ofBits (f : Format) : Clight.Function :=
  let bits := Expr.variable (cName "u") f.unsigned
  let ordinary := BitCast.read (cName "u") f.unsigned f.type
  BitCast.unary (cName "u") f.unsigned f.type (f.branch bits f.quietFloat ordinary)

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)} {temps : TempEnvironment (clightModel p rt)}
  {m : Memory.State} {f : Format}

private theorem run_branch (fn : Clight.Function) (k : Continuation (clightModel p rt))
    (w : f.Bits) (view : f.Bits → Value) {bits nan ordinary : Expr}
    (typed : bits.typeOf = f.unsigned)
    (word : EvalExpr (clightModel p rt) locals temps m bits (f.integer w))
    (first : EvalExpr (clightModel p rt) locals temps m nan (view f.quiet))
    (second : EvalExpr (clightModel p rt) locals temps m ordinary (view w))
    (castFirst : (clightModel p rt).cast (view f.quiet) nan.typeOf fn.returnType m =
      some (view f.quiet))
    (castSecond : (clightModel p rt).cast (view w) ordinary.typeOf fn.returnType m =
      some (view w)) :
    Reaches (Clight1FunctionEntry p rt) fn locals m k
      (.executing fn (f.branch bits nan ordinary) k locals temps m)
      (.returned (view (f.canonical w))) := by
  have test := test_eval .nan typed word
  have truth : (clightModel p rt).boolValue (Scalar.valueOfBool (f.classify .nan w))
      (f.test .nan bits).typeOf m = some (f.classify .nan w) := by
    rw [test_type]
    cases f.classify .nan w <;> rfl
  refine Reaches.prepend (.single (.ifThenElse test truth)) ?_
  rw [canonical_eq]
  cases f.classify .nan w
  · exact fun _ free => ⟨_, .single (.returnSome second castSecond free)⟩
  · exact fun _ free => ⟨_, .single (.returnSome first castFirst free)⟩

theorem toBits_computes (f : Format) (w : f.Bits) :
    Computes p rt f.toBits [f.value w] (f.integer (f.canonical w)) := by
  refine (f.bytes w).computes ?_
  intro locals temps m k _ bits
  refine run_branch _ k w f.integer rfl bits ?_ bits ?_ ?_
  · cases f
    · exact .constLong
    · exact .constInt
  · cases f <;> rfl
  · cases f <;> rfl

theorem ofBits_computes (f : Format) (w : f.Bits) :
    Computes p rt f.ofBits [f.integer w] (f.value (f.canonical w)) := by
  refine (f.bytes w).symm.computes ?_
  intro locals temps m k bits converted
  refine run_branch _ k w f.value rfl bits ?_ converted ?_ ?_
  · cases f
    · exact .constFloat
    · exact .constSingle
  · cases f <;> rfl
  · cases f <;> rfl

end CertiLean.Tactic.Header.Inline.Floats.Format
