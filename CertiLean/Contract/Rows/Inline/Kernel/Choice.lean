/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Kernel.Field

/-!
# Comparisons in the kernel cache constructors

Comparison of the two 16-bit depths uses C integer promotion. Range
and untruncated depth comparisons are unsigned. The helper `select`
performs the conditional assignment after the comparison.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.KernelData

open CertiLean.CompCert.V318 ClightSemantics Concrete
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}
  {var : Reader} {temps : TempEnvironment (clightModel p rt)} {x y : Expr}

def lt (x y : Expr) : Expr := .binary .less x y signedIntType
def large (x : Expr) : Expr :=
  .binary .greater x (.constInt 255 signedIntType) signedIntType

def select (id : Clight.Ident) (test yes no : Expr) : Statement :=
  .ifThenElse test (.setTemp id yes) (.setTemp id no)

theorem lt16 {u v : UInt16} (tx : x.typeOf = uint16Type) (ty : y.typeOf = uint16Type)
    (a : HasValue p rt mem var temps x (.int u.toUInt32))
    (b : HasValue p rt mem var temps y (.int v.toUInt32)) :
    HasValue p rt mem var temps (lt x y) (Scalar.valueOfBool (decide (u < v))) := by
  refine .binary a b (fun _ => ?_)
  rw [tx, ty]
  simp [header_simp]

theorem lt32 {u v : UInt32} (tx : x.typeOf = uint32Type) (ty : y.typeOf = uint32Type)
    (a : HasValue p rt mem var temps x (.int u))
    (b : HasValue p rt mem var temps y (.int v)) :
    HasValue p rt mem var temps (lt x y) (Scalar.valueOfBool (decide (u < v))) := by
  refine .binary a b (fun _ => ?_)
  rw [tx, ty]
  simp [header_simp, BitVec.ult, UInt32.lt_iff_toNat_lt]

theorem large16 {u : UInt16} (tx : x.typeOf = uint16Type)
    (a : HasValue p rt mem var temps x (.int u.toUInt32)) :
    HasValue p rt mem var temps (large x) (Scalar.valueOfBool (decide (255 < u))) := by
  refine .binary a (.int _ _) (fun _ => ?_)
  rw [tx]
  have h : FixedWord.signedLess 255 u.toUInt32 = decide (255 < u) :=
    UInt16.signedLess_toUInt32 255 u
  simp [header_simp, signedIntType, h]

theorem large32 {u : UInt32} (tx : x.typeOf = uint32Type)
    (a : HasValue p rt mem var temps x (.int u)) :
    HasValue p rt mem var temps (large x) (Scalar.valueOfBool (decide (255 < u))) := by
  refine .binary a (.int _ _) (fun _ => ?_)
  rw [tx]
  simp [header_simp, signedIntType, BitVec.ult, UInt32.lt_iff_toNat_lt]

def increment (x : Expr) : Expr :=
  .cast (.binary .add x one signedIntType) uint16Type

theorem more {u : UInt16} (tx : x.typeOf = uint16Type)
    (a : HasValue p rt mem var temps x (.int u.toUInt32)) :
    HasValue p rt mem var temps (increment x) (.int (u.toUInt32 + 1).toUInt16.toUInt32) := by
  apply HasValue.cast (u := .int (u.toUInt32 + 1))
  · exact .binary a (.int _ _) (fun _ => by rw [tx]; rfl)
  · intro m
    simp [header_simp, signedIntType]

/-- Both outcomes of the conditional assignment continue with the
selected value in the same temporary. -/
theorem select_run {id : Clight.Ident} {test yes no : Expr}
    {decision : Bool} {yesValue noValue : Value}
    {function : Clight.Function} {after : Memory.State} {v : Value}
    {pending : List Statement} (typed : test.typeOf = signedIntType)
    (checked : HasValue p rt mem var temps test (Scalar.valueOfBool decision))
    (left : HasValue p rt mem var temps yes yesValue)
    (right : HasValue p rt mem var temps no noValue)
    (rest : BodyUpdates p rt function after v .skip pending mem var
      (temps.set id (if decision then yesValue else noValue))) :
    BodyUpdates p rt function after v (select id test yes no) pending mem var temps := by
  refine .ifThenElse decision checked (fun _ => by rw [typed]; cases decision <;> rfl) ?_
  cases decision
  · exact .setTemp right rest
  · exact .setTemp left rest

end CertiLean.Tactic.Header.Inline.KernelData
