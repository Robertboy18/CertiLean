/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.StringPush.Body

/-!
# Evaluation of UTF-8 byte expressions
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline ObjectBody

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {p : CheckedProgram} {rt : Runtime.Interface} {m out : Memory.State}
  {vars : Reader} {temps : TempEnvironment (clightModel p rt)} {c : UInt32} {b : Block}

/-- Shift counts in the four arms are all strictly below the word width. -/
def Part.valid : Part → Bool
  | .ascii => true
  | .lead n _ | .follow n => decide (n.toNat < 32)

/-- Evaluation of the unsigned payload shift, including the bare argument. -/
private theorem shift_value (arg : HasValue p rt m vars temps scalar (.int c))
    {n : UInt32} (small : n.toNat < 32) :
    HasValue p rt m vars temps (shifted n) (.int (c >>> n)) := by
  unfold shifted
  split
  · subst n
    simpa using arg
  refine .binary arg (.int n _) (fun mem => ?_)
  have same : n % 32 = n := UInt32.toNat_inj.mp (Nat.mod_eq_of_lt small)
  conv => lhs; arg 5; rw [← same]
  have lt : (n % 32).toBitVec.toNat < 32 := by rw [same]; exact small
  simp only [scalar, var, signedIntType, header_simp, lt, ↓reduceIte, Option.map_some]
  rfl

private theorem shift_type (n : UInt32) : (shifted n).typeOf = uint32Type := by
  unfold shifted
  split <;> rfl

/-- The Clight expression computes the exact bits sent to the byte cast. -/
theorem Part.value (arg : HasValue p rt m vars temps scalar (.int c))
    {a : Part} (ok : a.valid = true) :
    HasValue p rt m vars temps a.expr (.int (a.word c)) := by
  cases a with
  | ascii => exact arg
  | lead n tag =>
    exact .binary (.int tag _) (shift_value arg (of_decide_eq_true ok))
      (fun _ => by rw [shift_type]; rfl)
  | follow n =>
    have payload : HasValue p rt m vars temps
        (.binary .and (shifted n) (.constInt 0x3f signedIntType) uint32Type)
        (.int ((c >>> n) &&& 0x3f)) :=
      .binary (shift_value arg (of_decide_eq_true ok)) (.int 0x3f _)
        (fun _ => by rw [shift_type]; rfl)
    exact .binary (.int 0x80 _) payload (fun _ => rfl)

/-- Narrowing preserves exactly the low eight bits. -/
theorem Part.byte (arg : HasValue p rt m vars temps scalar (.int c))
    {a : Part} (ok : a.valid = true) :
    HasValue p rt m vars temps (.cast a.expr uint8Type) (.int (a.word c).toUInt8.toUInt32) := by
  refine .cast (Part.value arg ok) (fun _ => ?_)
  have ty : a.expr.typeOf = uint32Type := by cases a <;> rfl
  rw [ty]
  rfl

end CertiLean.Tactic.Header.Inline.StringPush
