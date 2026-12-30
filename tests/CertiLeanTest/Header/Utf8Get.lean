/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.Utf8Get.Claim
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! All UTF-8 widths, default fallback and the domain of the strict reader. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline Utf8Get
open CertiLean.Source.Model (ArrayOp)

#assert_axioms prefix CertiLean.Tactic.Header.Inline.Utf8Get

example : Covers Mode.get.step Objects Mode.get.code := Mode.old_get_refines.covered
example : Covers Mode.get.step Objects Mode.get.code := Mode.internal_get_refines.covered
example : Covers Mode.bang.step Objects Mode.bang.code := Mode.old_bang_refines.covered

example : Step.Within (ArrayOp.table.Step .utf8Get) (.calls String.Pos.Raw.get) :=
  fun ⦃_ _ _ _⦄ wf call => Mode.get.within wf (Mode.of_table wf call)

example : String.Pos.Raw.get "\x00é∃𝒫" ⟨0⟩ = Char.ofNat 0 := by decide +kernel
example : String.Pos.Raw.get "\x00é∃𝒫" ⟨1⟩ = 'é' := by decide +kernel
example : String.Pos.Raw.get "\x00é∃𝒫" ⟨3⟩ = '∃' := by decide +kernel
example : String.Pos.Raw.get "\x00é∃𝒫" ⟨6⟩ = '𝒫' := by decide +kernel
example : String.Pos.Raw.get "\x00é∃𝒫" ⟨8⟩ = 'A' := by decide +kernel
example : String.Pos.Raw.get "" ⟨0⟩ = 'A' := by decide +kernel

example : Mode.bang.allowed "𝒫" 0 := ⟨by decide +kernel, by simp⟩
example : ¬ Mode.bang.allowed "𝒫" 2 := by
  intro bad
  have first := String.Pos.Raw.isValid_eq_true_iff.mpr bad.2
  exact (by decide +kernel : String.Pos.Raw.isValid "𝒫" ⟨2⟩ ≠ true) first
example : ¬ Mode.bang.allowed "𝒫" 4 := fun bad => (by decide +kernel : ¬4 < "𝒫".utf8ByteSize) bad.1

set_option linter.deprecated false in
run_cmd do
  let env ← getEnv
  for n in [``String.Pos.Raw.get, ``String.get, ``String.Internal.get,
      ``String.Pos.Raw.get!, ``String.get!] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
