/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Kernel.Choice
public import CertiLean.Contract.Rows.Inline.Literal

/-!
# The checked natural field of a kernel cache word

Both cache constructors reject a heap number and then reject a payload
that does not fit the field. The two panic calls are in the Clight body.
The claimed source steps cover precisely the successful input ranges.
Neither panic is a contract or a reachable call on those ranges.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.KernelData

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (object char t1 t2)

local notation "cName" => LP64ClightContext.sourceIdentifier

inductive Cache
  | expression | level

namespace Cache

def symbol : Cache → String
  | .expression => "lean_expr_mk_data"
  | .level => "lean_level_mk_data"

def payload : Cache → String
  | .expression => "bvarRange"
  | .level => "depth"

def bound : Cache → Nat
  | .expression => 1048575
  | .level => 16777215

def message : Cache → String
  | .expression => "too many bound variables"
  | .level => "universe level depth is too big"

def panic (c : Cache) : Statement :=
  ObjectBody.panics "lean_internal_panic" [.pointer char noAttr]
    [LiteralStringLowering.clightExpr LP64ClightContext.context c.message
      (Literal.literalId c.message)]

def arg (c : Cache) : Expr := .variable (cName c.payload) object

/-- The upper limit is converted to size_t by the usual arithmetic
conversions. Both branches call the same panic routine. -/
def validate (c : Cache) (rest : Statement) : Statement :=
  .sequence (ObjectBody.testScalar t1 c.arg) <|
  .sequence (.ifThenElse (ObjectBody.negated t1) c.panic .skip) <|
  .sequence (ObjectBody.Called.statement ⟨t2, Inline.unbox.1,
    ObjectBody.unbox, [c.arg]⟩) <|
  .sequence (.ifThenElse (.binary .greater (.tempVariable t2 uint64Type)
    (.constLong (UInt64.ofNat c.bound) uint64Type) signedIntType) c.panic .skip) rest

def code (c : Cache) (body : Clight.Function) : Code where
  symbol := c.symbol
  function := body
  callees := [Inline.isScalar, Inline.unbox]

theorem small (c : Cache) : c.bound < Source.Model.bound := by cases c <;> decide

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}
  {var : Reader} {temps : TempEnvironment (clightModel p rt)}
  {c : Cache} {body : Clight.Function} {n : Nat}

private theorem below (fits : n ≤ c.bound) (mem : Memory.State) :
    (clightModel p rt).binary .greater (.long (UInt64.ofNat n)) uint64Type
      (.long (UInt64.ofNat c.bound)) uint64Type mem = some (.int 0) := by
  have bound : c.bound < 2 ^ 64 := Nat.lt_trans c.small (by decide)
  have answer := ObjectBody.less_words (program := p) (runtime := rt)
    bound (Nat.lt_of_le_of_lt fits bound) mem
  rw [decide_eq_false (Nat.not_lt.mpr fits)] at answer
  exact answer

/-- Each valid caller leaves its unboxed payload in the second
temporary. The result is available in the original, unchanged memory. -/
theorem checked {rest : Statement} {result : Value}
    (within : (c.code body).In p)
    (scalarFree : Inline.isScalar.1 ∉ (body.parameters ++ body.variables).map Prod.fst)
    (unboxFree : Inline.unbox.1 ∉ (body.parameters ++ body.variables).map Prod.fst)
    (scalars : IsScalarRuntimeLayer.Includes rt)
    (read : ∀ ts, HasValue p rt mem var ts c.arg (.long (taggedWord n)))
    (fits : n ≤ c.bound)
    (finish : BodyUpdates p rt body mem result rest [] mem var
      ((temps.set t1 (.int 1)).set t2 (.long (UInt64.ofNat n)))) :
    BodyUpdates p rt body mem result (c.validate rest) [] mem var temps := by
  have small := Nat.lt_of_le_of_lt fits c.small
  exact .sequence <|
    .external ⟨within.nodup, within.callee (.head _), scalarFree⟩
      (.cons (read _) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, scalars.call (.tagged (MpzGhost.taggedWord_odd small))⟩) <| .next <|
    .sequence <| .ifThenElse false
      (.unary (u := .int 1) (.temporary (ite_eq_left rfl)) fun _ => rfl) (fun _ => rfl) <|
    .next <| .sequence <|
    .call ⟨within.nodup, within.callee (.tail _ (.head _)), unboxFree⟩
      (.cons (read _) (fun _ => rfl) .nil) (ObjectBody.unbox_reads small) <|
    .next <| .sequence <| .ifThenElse false
      (.binary (.temporary (ite_eq_left rfl)) (.long _ _) (below fits)) (fun _ => rfl) <|
    .next finish

end Cache
end CertiLean.Tactic.Header.Inline.KernelData
