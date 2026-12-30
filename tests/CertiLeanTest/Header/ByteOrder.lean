/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.ByteOrder.Claim
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! The signed result of `memcmp`, equal prefixes, byte order and aliases. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline ByteOrder
open CertiLean.CompCert.V318.Concrete.Runtime.Contract

#assert_axioms prefix CertiLean.Tactic.Header.Inline.ByteOrder

example : GraphRefines (Reply.order.pair (id : ByteArray → ByteArray))
    (whole .bytes .order "lean_byte_array_compare") Untied := array_refines.graph

example : GraphRefines (Reply.less.pair (id : ByteArray → ByteArray))
    (whole .bytes .less "lean_byte_array_dec_lt") Untied := strict_refines.graph

example : GraphRefines (Reply.order.pair String.toByteArray)
    (whole .text .order "lean_string_compare") Untied := text_refines.graph

/-- The most negative signed 32-bit answer is admissible. -/
example : orderingCode (compare ([0x7f] : List UInt8) [0x80]) = 0 := by
  rw [← order_of_sign (r := -2147483648) (by decide +kernel)]
  decide +kernel

/-- A zero library answer on equal prefixes still permits a strict result. -/
example : ltCode (compare ([0xff] : List UInt8) [0xff, 0]) = 1 := by
  rw [← less_of_sign (r := 0) (by decide +kernel)]
  decide +kernel

example : Reply.order.slice 2147483647 = orderingCode (compare ([255] : List UInt8) [0]) :=
  Reply.slice_eq .order (r := 2147483647) (x := [255]) (y := [0]) (by decide +kernel)

example : sign 0 ≠ common [255] [0] := by decide +kernel
example : ByteArray.compare ⟨#[]⟩ ⟨#[]⟩ = .eq := by decide +kernel
example : ByteArray.compare ⟨#[255, 128]⟩ ⟨#[255, 127]⟩ = .gt := by decide +kernel
example : String.compare "a\x00é" "a\x00∃" = .lt := by decide +kernel

run_cmd do
  let env ← getEnv
  for n in [``ByteArray.compare, ``ByteArray.decidableLT, ``String.compare] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
