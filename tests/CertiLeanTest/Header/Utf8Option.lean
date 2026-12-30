/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Tactic.Certify.OptionalGraphs
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! The option distinguishes a successful default from a failed read. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline Utf8Option
open CertiLean.CompCert.V318.Concrete

#assert_axioms prefix CertiLean.Tactic.Header.Inline.Utf8Option

example : GraphRefines step code Untied := get_refines.graph
example : GraphRefines step code Untied := old_get_refines.graph

example : String.Pos.Raw.get? "A" ⟨0⟩ = some default := by decide +kernel
example : String.Pos.Raw.get? "\x00é∃𝒫" ⟨0⟩ = some (Char.ofNat 0) := by decide +kernel
example : String.Pos.Raw.get? "\x00é∃𝒫" ⟨6⟩ = some '𝒫' := by decide +kernel
example : String.Pos.Raw.get? "\x00é∃𝒫" ⟨8⟩ = none := by decide +kernel
example : String.Pos.Raw.get? "𝒫" ⟨4⟩ = none := by decide +kernel
example : String.Pos.Raw.get? "𝒫" ⟨2 ^ 163⟩ = none := by decide +kernel
example : register (some default) ≠ register none := by decide +kernel
example (s : CertiLean.Runtime.State) :
    ¬ Represents.Returns s (some default : Option Char) (.tagged 0) := by
  rintro ⟨_, _, h, _⟩
  cases h

example (s : CertiLean.Runtime.State) (c : Char) :
    (finish s (some c)).1.heap s.next = some (cell c) :=
  CertiLean.Runtime.State.allocate_lookup s (cell c)

set_option linter.deprecated false in
run_cmd do
  let env ← getEnv
  for n in [``String.Pos.Raw.get?, ``String.get?] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
