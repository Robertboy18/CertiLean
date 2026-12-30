/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.Utf8Validate.Claim
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Validation accepts every scalar width, including NUL, and rejects
overlong forms, truncation, surrogates, and code points above U+10FFFF. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline Utf8Validate

#assert_axioms prefix CertiLean.Tactic.Header.Inline.Utf8Validate

example : Covers source (Scalars .byte) code := refines.covered

example : ByteArray.validateUTF8 ⟨#[]⟩ = true := by decide +kernel
example : ByteArray.validateUTF8
    ⟨#[0, 0xc2, 0x80, 0xe2, 0x82, 0xac, 0xf4, 0x8f, 0xbf, 0xbf]⟩ = true := by decide +kernel
example : ByteArray.validateUTF8 ⟨#[0xc0, 0x80]⟩ = false := by decide +kernel
example : ByteArray.validateUTF8 ⟨#[0x61, 0xe2, 0x82]⟩ = false := by decide +kernel
example : ByteArray.validateUTF8 ⟨#[0xed, 0xa0, 0x80]⟩ = false := by decide +kernel
example : ByteArray.validateUTF8 ⟨#[0xf4, 0x90, 0x80, 0x80]⟩ = false := by decide +kernel

run_cmd do
  let (row, _) ← certifyAudited (← `(certilean ByteArray.validateUTF8))
  unless row.fragment == headerFragment do
    throwError "expected a Clight body proof for UTF-8 validation"
