/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.ByteOrder.SliceClaim
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info
import all Init.Data.String.Pattern.Memcmp

/-! Equal-length comparisons are on raw bytes, with no character boundary requirement. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline ByteOrder
open CertiLean.Source.Model (ArrayOp)
open String.Slice.Pattern.Internal

#assert_axioms prefix CertiLean.Tactic.Header.Inline.ByteOrder.Slice

example : GraphRefines (ArrayOp.table.Step .memcmp) (Slice.code .equal) Untied :=
  Slice.equal_refines.graph
example : GraphRefines (ArrayOp.table.Step .memcmpLt) (Slice.code .less) Untied :=
  Slice.less_refines.graph
example : GraphRefines (ArrayOp.table.Step .memcmpCompare) (Slice.code .order) Untied :=
  Slice.order_refines.graph

example : memcmpStr "é" "é" ⟨2⟩ ⟨0⟩ 0 (by decide +kernel) (by decide +kernel) = true :=
  by decide +kernel

example : memcmpStrLt "é" "é" ⟨1⟩ ⟨0⟩ 1 (by decide +kernel) (by decide +kernel) = true :=
  by decide +kernel

example : memcmpStrCompare "é" "a" ⟨1⟩ ⟨0⟩ 1 (by decide +kernel) (by decide +kernel) = .gt :=
  by decide +kernel

example : ¬ (⟨1⟩ : String.Pos.Raw).increaseBy 2 ≤ "é".rawEndPos := by decide +kernel

run_cmd do
  let env ← getEnv
  for n in [``memcmpStr, ``memcmpStrLt, ``memcmpStrCompare] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
