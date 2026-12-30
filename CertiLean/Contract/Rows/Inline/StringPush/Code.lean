/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.StringPush.Body
public import CertiLean.Contract.Rows.Inline.Utf8
public import CertiLean.Contract.Exact.StringWrites

/-!
# Runtime boundary of the inline writer
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline ObjectBody

local notation "cName" => LP64ClightContext.sourceIdentifier
open Contract

/-- The slow call is reached only on a nonexclusive string, or when the
size including the terminator plus four bytes exceeds the capacity. -/
def Cold (vs : List Value) (m : Memory.State) : Prop :=
  ∃ b c count, vs = [.pointer b Offset.zero, .int c] ∧
    m.load .int32 b 0 = some (.int count) ∧
    (count = 1 → ∃ sz cap, m.load .int64 b 8 = some (.long sz) ∧
      m.load .int64 b 16 = some (.long cap) ∧
      sz.toNat + 4 < 2 ^ 64 ∧ cap.toNat < sz.toNat + 4)

/-- The runtime allocates a copy or expands the string and retries with space
for the scalar (object.cpp, lines 2223–2232). No in-place call with room is
covered by this contract. -/
def slow : Entry where
  spec := ⟨"lean_string_push_cold", [object, uint32Type], object⟩
  rule _ vs m v out := Cold vs m ∧ Contract.StringPush.counted vs m v out

/-- All allowed slow returns agree on the result and the memory. -/
instance : slow.Exact := .of_one fun x y => Contract.StringPush.counted_det x.2 y.2

/-- The field layout and all callees of the inline string writer. -/
def code : Code where
  symbol := "lean_string_push"
  function := push
  callees := String.cast :: coldFunction slow :: isExclusive
  contracts := [slow]
  fields := [countField, String.field "m_size" 8, String.field "m_capacity" 16,
    String.field "m_length" 24, String.field "m_data" 32]
  dropped := [false, false]

end CertiLean.Tactic.Header.Inline.StringPush
