/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.ColdTests
public import CertiLean.Contract.String.Memcmp
public import CertiLean.Source.Claim.StringTests

/-! # Runtime tests on borrowed strings and byte positions -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringTests

open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)
open CertiLean.Source.Model (StringTestOp)

/-- Lean 4.37.0 object.cpp:2497 checks a tagged offset, rejecting a heap
index without reading it. Lines 2264 and 2279 compare the full byte strings
including embedded zeros. lean.h:1568 returns the less-than test as a byte.
All three require stringObjectRep, excluding the linear mark in m_other
(lean.h:1461–1479) even when the runtime can read the marked string. -/
def Call (op : StringTestOp) (args : List Value) (m : Memory.State) (r : Value)
    (out : Memory.State) : Prop :=
  match op with
  | .lt => StringLt args m r out
  | .cmp => ∃ a b x y, args = [a,b] ∧ stringObjectRep.holds m x a ∧
      stringObjectRep.holds m y b ∧ r = .int (orderingCode (String.compare x y)) ∧ out = m
  | .valid => ∃ a b x, args = [a,b] ∧ stringObjectRep.holds m x a ∧ out = m ∧
      ((∃ n, n < Source.Model.bound ∧ b = .long (taggedWord n) ∧
        r = Scalar.valueOfBool (String.Pos.Raw.isValid x ⟨n⟩)) ∨
        ∃ block, b = .pointer block Offset.zero ∧ r = .int 0)

def entry (op : StringTestOp) : Entry where
  spec := ⟨op.symbol, [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context], ScalarClight.uint8Type⟩
  rule _ := Call op

/-- Each test runs on a string, using itself as the second string or offset zero. -/
theorem exists_call (op : StringTestOp) {m : Memory.State} {t : String} {a : Value}
    (held : stringObjectRep.holds m t a) : ∃ b r, Call op [a,b] m r m := by
  cases op with
  | valid => exact ⟨_, _, _, _, t, rfl, held, rfl, .inl ⟨0, by decide, rfl, rfl⟩⟩
  | lt | cmp => exact ⟨a, _, _, _, t, t, rfl, held, held, rfl, rfl⟩

attribute [contract_family StringTestOp.all exists_call StringTestOp.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringTests
