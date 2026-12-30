/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Step
public import CertiLean.Contract.Rows.Inline.Objects
public import CertiLean.Contract.Nat.Scalar
public import CertiLean.Runtime.Header.Inline.Loop
public import CertiLean.Runtime.Header.Inline.Original.ObjectTag

/-!
# The original tagging expressions on immediate arguments

The Clight expressions inline the three small functions of lean.h:366–368.
A tagged value is a word here, so the actual cast and low-bit test are
defined. There is no assertion that an arbitrary heap pointer can be
masked in the CompCert model.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.NatWord

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime Concrete.Laws
open CertiLean.CompCert.V318.Clight (Expr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (object size)

def scalar (e : Expr) : Expr :=
  let bit := Expr.binary .and (.cast e size) one size
  .cast (.binary .equal bit one signedIntType) uint8Type

def unboxed (e : Expr) : Expr :=
  .binary .shiftRight (.cast e size) one size

def boxed (e : Expr) : Expr :=
  .cast (.binary .or (.binary .shiftLeft (.cast e size) one size) one size) object

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {mem : Memory.State}
  {e : Expr} {n : Nat} {w : UInt64}

theorem lowBit (n : Nat) : taggedWord n &&& 1 = 1 := by
  have odd := congrArg UInt64.toNat (taggedWord_mod_two n)
  rw [UInt64.toNat_mod] at odd
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
  exact odd

theorem scalar_eval (ty : e.typeOf = object)
    (read : EvalExpr (clightModel p rt) locals temps mem e (.long (taggedWord n))) :
    EvalExpr (clightModel p rt) locals temps mem (scalar e) (.int 1) := by
  have bit : EvalExpr (clightModel p rt) locals temps mem
      (.binary .and (.cast e size) one size) (.long (taggedWord n &&& 1)) :=
    .binary (.cast read (by rw [ty]; rfl)) .constInt rfl
  rw [lowBit] at bit
  exact .cast (value := Value.int 1) (.binary bit .constInt rfl) rfl

theorem unboxed_eval (ty : e.typeOf = object)
    (read : EvalExpr (clightModel p rt) locals temps mem e (.long (taggedWord n)))
    (small : n < Source.Model.bound) :
    EvalExpr (clightModel p rt) locals temps mem (unboxed e) (.long (UInt64.ofNat n)) :=
  .binary (.cast read (by rw [ty]; rfl)) .constInt
    (IsScalarRuntimeLayer.shift_taggedWord p rt mem n small)

theorem boxed_eval (ty : e.typeOf = size)
    (read : EvalExpr (clightModel p rt) locals temps mem e (.long w)) :
    EvalExpr (clightModel p rt) locals temps mem (boxed e) (.long (taggedWord w.toNat)) := by
  have shift : EvalExpr (clightModel p rt) locals temps mem
      (.binary .shiftLeft (.cast e size) one size) (.long (boxShiftedWord w)) :=
    .binary (.cast read (by rw [ty]; rfl)) .constInt rfl
  rw [← Clight1Literal.boxTaggedWord_eq_taggedWord]
  exact .cast (value := Value.long (boxTaggedWord w)) (.binary shift .constInt rfl) rfl

/-- Read a boxed word at its actual Clight1 parameter block. -/
theorem argument {body : Clight.Function} {args : List Value} {initial : Memory.State}
    {id : Clight.Ident}
    (entry : FunctionEntry1 (clightModel p rt) (allocator p rt) body args initial locals temps mem)
    (member : ParameterValueMember (model := clightModel p rt) id object
      (.long (taggedWord n)) body.parameters args)
    (current : TempEnvironment (clightModel p rt)) :
    EvalExpr (clightModel p rt) locals current mem (.variable id object) (.long (taggedWord n)) := by
  obtain ⟨_, lookup, load⟩ := entry.parameterDereference (assignmentSeparation p rt)
    ((functionEntryLocalBlocksInjective p rt) entry) member
    ((byValueAssignment p rt).byValueReadback (by constructor) (fun _ => rfl))
  exact .lvalue (.local lookup) load

end CertiLean.Tactic.Header.Inline.NatWord
