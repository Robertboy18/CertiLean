/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.Certificates
import CertiLean.ToClight.Identifier

/-!
# Tests for the identifiers of C names by their digits

A certificate gives the kernel the identifier of a C name by its digits (`Quote.identifierDigits`) or by its number
(`Quote.numbersProof`), both computed from the codes of the characters. The names here are the empty one, names of C
files, and characters of one to four bytes on both sides of each bound between these lengths.

* The kernel accepts the digits and the number of every name, and the number of an identifier that no name has.
* It refuses the digits of another name and the numbers of the same identifiers in another order. The check of the
  digits fails for the next number, and for the right number with a digit too few or too many.
* `Quote.unquoteSourceIdentifiers` replaces every name of a term, also one that occurs twice.
-/

namespace CertiLeanTest.Tactic.IdentifierDigits

open Lean Meta
open CertiLean.CompCert.V318 CertiLean.EmitC
open CertiLean.Tactic.Quote

/-- Names with characters of every length in UTF-8. -/
def names : List String :=
  ["", "a", "lean_inc", "_init_l_Std_TreeMap___auto__1___closed__0", "né→𝔸_1"] ++
    [0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff].map (String.singleton <| Char.ofNat ·)

/-- Identifiers of no name: they have a number of digits that no name has, or a byte that begins no character. -/
def unnamed : List Clight.Positive :=
  [.one, .bit1 .one, .bit0 (.bit1 .one), .bit1 (LP64ClightContext.sourceIdentifier "a"),
    .bit0 (LP64ClightContext.appendByte .one 0xff)]

/-- The identifier of `name` as the lowered file states it. -/
def quoted (name : String) : Expr := mkApp (mkConst ``LP64ClightContext.sourceIdentifier) (mkStrLit name)

/-- Whether the kernel accepts `proof` as a proof of `statement`. -/
def accepts (statement proof : Expr) : MetaM Bool :=
  return (← getEnv).addDeclCore 0 1000000
    (.thmDecl { name := `checked, levelParams := [], type := statement, value := proof }) none matches .ok _

-- The digits.
run_meta
  for name in names do
    let (digits, proof) := identifierDigits name
    unless ← accepts (← mkEq (quoted name) digits) proof do throwError "the digits of {repr name} are refused"
    for other in names do
      unless other == name do
        if ← accepts (← mkEq (quoted other) digits) proof then
          throwError "the digits of {repr name} are accepted for {repr other}"

/-- The check of the digits (`LP64ClightContext.sourceIdentifier_eq_ofDigits`) at the name `a`, whose character has the
code 97: `number`, with `count` digits below the first one. -/
noncomputable def passes (count number : Nat) : Bool :=
  Nat.beq (LP64ClightContext.nameNumber [97]) number && Nat.beq (Nat.div number (Nat.pow 2 count)) 1

example : passes 8 353 = true ∧ passes 8 354 = false ∧ passes 7 353 = false ∧ passes 9 353 = false := by
  decide +kernel

-- The numbers.
run_meta
  let keys := names.map LP64ClightContext.sourceIdentifier ++ unnamed
  unless unnamed.all (sourceName? · |>.isNone) do throwError "an identifier of no name is read as one"
  let numbers := mkApp4 (mkConst ``List.map [.zero, .zero]) (mkConst ``Clight.Positive) (mkConst ``Nat)
    (mkConst ``Clight.Positive.number) (quoteSourceIdentifiers (toExpr keys))
  let (literals, proof) := numbersProof keys
  unless ← accepts (← mkEq numbers literals) proof do throwError "the numbers of the names are refused"
  let (rotated, _) := numbersProof (keys.drop 1 ++ keys.take 1)
  if ← accepts (← mkEq numbers rotated) proof then throwError "the numbers are accepted in another order"

-- The names of a term.
run_meta
  let term ← mkListLit (mkConst ``Clight.Positive) ((names ++ names).map quoted)
  let (digits, proof) ← unquoteSourceIdentifiers term
  unless ← accepts (← mkEq term digits) proof do throwError "the digits in the term are refused"
  if digits.getUsedConstants.contains ``LP64ClightContext.sourceIdentifier then throwError "a name is left"

end CertiLeanTest.Tactic.IdentifierDigits
