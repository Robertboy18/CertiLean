/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.Runtime.Lowering.LP64
public import CertiLean.Runtime.Lowering.NameDigits

/-!
# Quoting Clight identifiers by their source names

`addValueReusing` quotes a computed value as a constructor term and proves the
equation `term = .ok literal` by `Eq.refl`, checked by the kernel. The Clight
identifier of a source name `s` is the `Clight.Positive`
`LP64ClightContext.sourceIdentifier s`, eight constructors for each UTF-8 byte of
`s`. As a constructor term, the kernel compares it with the computed
identifier constructor by constructor, after computing all the bits of the
computed one.

`quoteSourceIdentifiers` replaces each constructor term of `Clight.Positive`
that is the identifier of a source name `s` by the application
`LP64ClightContext.sourceIdentifier "s"`, which denotes the same value. The
lowering leaves its identifiers as applications of `sourceIdentifier` to the
names, so the kernel compares the two applications by comparing the names, and
computes no bits. A term is replaced only when `sourceIdentifier` of the
decoded name is the quoted value (`sourceName?`), and the equation that the
kernel checks is the same, so the replacement changes the cost of the check
and not what it proves.

The certifier passes `quoteSourceIdentifiers` to `addValueReusing` as the
transform of the literal.

A check that compares the names of a program with each other needs their digits.
`unquoteSourceIdentifiers` replaces each name by its digits, with a proof, and
`numbersProof` gives the numbers of a list of names. Both compute them from the
codes of the characters (`Runtime.Lowering.NameDigits`).
-/

@[expose] public section

namespace CertiLean.Tactic.Quote

open Lean Meta Elab Term
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The value of a constructor term of `Clight.Positive`. -/
partial def positiveOf? : Expr → Option Clight.Positive
  | .const ``Clight.Positive.one _ => some .one
  | .app (.const ``Clight.Positive.bit0 _) rest => (positiveOf? rest).map .bit0
  | .app (.const ``Clight.Positive.bit1 _) rest => (positiveOf? rest).map .bit1
  | _ => none

/-- The bits of a positive number below its leading `one`, outermost constructor first. -/
def positiveBits : Clight.Positive → List Bool
  | .one => []
  | .bit0 rest => false :: positiveBits rest
  | .bit1 rest => true :: positiveBits rest

/--
The bytes whose binary digits, the lowest first, are the bits `bits` in blocks of eight, the last byte first, followed
by `bytes`; `none` when the number of bits is not a multiple of eight.
-/
partial def bytesOf (bits : List Bool) (bytes : List UInt8) : Option (List UInt8) :=
  match bits with
  | [] => some bytes
  | _ =>
      if bits.length < 8 then none
      else
        let byte := (bits.take 8).foldr (fun bit byte => 2 * byte + bit.toNat) 0
        bytesOf (bits.drop 8) (byte.toUInt8 :: bytes)

/--
The source name `s` with `LP64ClightContext.sourceIdentifier s = identifier`,
if there is one: the decoding of the bits below the outer `bit0`, kept only
when `sourceIdentifier` maps it back to `identifier`.
-/
def sourceName? (identifier : Clight.Positive) : Option String := do
  let .bit0 rest := identifier | none
  let name ← String.fromUTF8? ⟨(← bytesOf (positiveBits rest) []).toArray⟩
  if LP64ClightContext.sourceIdentifier name == identifier then some name else none

/--
`literal` with each constructor term of `Clight.Positive` that is
`LP64ClightContext.sourceIdentifier s` for a name `s` (`sourceName?`) replaced
by the application `LP64ClightContext.sourceIdentifier "s"`.
-/
def quoteSourceIdentifiers (literal : Expr) : Expr :=
  literal.replace fun term => do
    let name ← sourceName? (← positiveOf? term)
    some (mkApp (mkConst ``LP64ClightContext.sourceIdentifier) (mkStrLit name))

/-- The number `n` as a literal for the kernel. -/
private def literal (n : Nat) : Expr := mkRawNatLit n

/-- The codes of the characters of `name`, as a list of literals. The kernel compares the string literal `name` with
`String.ofList (LP64ClightContext.characters codes)` character by character, without encoding any of them. -/
private def codesOf (name : String) : Expr :=
  name.toList.foldr
    (fun character rest =>
      mkApp3 (Lean.mkConst ``List.cons [.zero]) (Lean.mkConst ``Nat) (literal character.toNat) rest)
    (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``Nat))

/-- `Eq.refl true`. -/
private def trueRefl : Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)

/-- The identifier of the source name `name` by its digits, `.bit0 (.ofDigits count number)`, and a proof that
`LP64ClightContext.sourceIdentifier name` is it (`LP64ClightContext.sourceIdentifier_eq_ofDigits`). -/
@[no_expose] def identifierDigits (name : String) : Expr × Expr :=
  let number := (LP64ClightContext.sourceIdentifier name).toNat / 2
  let count := literal number.log2
  let number := literal number
  (mkApp (Lean.mkConst ``Clight.Positive.bit0) (mkApp2 (Lean.mkConst ``Clight.Positive.ofDigits) count number),
    mkApp4 (Lean.mkConst ``LP64ClightContext.sourceIdentifier_eq_ofDigits) (codesOf name) count number trueRefl)

/-- The list of the numbers `Clight.Positive.number` of `keys`, as literals, and a proof of
`keys.map Clight.Positive.number = numbers`, with each source name in the form of `quoteSourceIdentifiers`. The number
of a source name comes from the codes of its characters (`LP64ClightContext.number_sourceIdentifier`), the number of
any other identifier from its digits. -/
@[no_expose] def numbersProof [ToExpr Clight.Positive] (keys : List Clight.Positive) : Expr × Expr :=
  let identifier := Lean.mkConst ``Clight.Positive
  let number := Lean.mkConst ``Nat
  let nil (type : Expr) := mkApp (Lean.mkConst ``List.nil [.zero]) type
  let cons (type first rest : Expr) := mkApp3 (Lean.mkConst ``List.cons [.zero]) type first rest
  let (_, numbers, proof) := keys.foldr (init := (nil identifier, nil number,
      mkApp2 (Lean.mkConst ``Eq.refl [1]) (mkApp (Lean.mkConst ``List [.zero]) number) (nil number)))
    fun key (keysE, numbersE, rest) =>
      let numberE := literal key.number
      let (keyE, first) := match sourceName? key with
        | some name => (mkApp (Lean.mkConst ``LP64ClightContext.sourceIdentifier) (mkStrLit name),
            mkApp (Lean.mkConst ``LP64ClightContext.number_sourceIdentifier) (codesOf name))
        | none => (toExpr key, mkApp2 (Lean.mkConst ``Eq.refl [1]) number numberE)
      (cons identifier keyE keysE, cons number numberE numbersE,
        mkApp6 (Lean.mkConst ``Clight.Positive.map_number_cons) keyE numberE keysE numbersE first rest)
  (numbers, proof)

/--
For a closed term `term`, the term `F b₁ … bₖ` and a proof of `F a₁ … aₖ = F b₁ … bₖ`, where
`a₁`, …, `aₖ` are the distinct subterms `sourceIdentifier "sᵢ"` of `term`, `F` is `term` with
them abstracted (so `F a₁ … aₖ` reduces to `term`), and `bᵢ` is the identifier by its digits
(`identifierDigits`). The proof is a chain of `congr` over the equations `aᵢ = bᵢ`. A kernel
computation on `F b₁ … bₖ` computes the digits that it compares and encodes no character.
-/
def unquoteSourceIdentifiers (term : Expr) : MetaM (Expr × Expr) := do
  let found ← IO.mkRef (#[] : Array String)
  term.forEach' fun subterm => do
    match subterm with
    | .app (.const ``LP64ClightContext.sourceIdentifier _) (.lit (.strVal name)) =>
        found.modify fun names => if names.contains name then names else names.push name
        return false
    | _ => return true
  let names ← found.get
  let positive := Lean.mkConst ``Clight.Positive
  withLocalDeclsDND (names.map fun _ => (`identifier, positive)) fun identifiers => do
    let body := term.replace fun subterm => match subterm with
      | .app (.const ``LP64ClightContext.sourceIdentifier _) (.lit (.strVal name)) =>
          (names.idxOf? name).map (identifiers[·]!)
      | _ => none
    let function ← mkLambdaFVars identifiers body
    -- Each application drops one nondependent binder. Keep the tails of the
    -- inferred type instead of rebuilding their common suffix for each congruence.
    let mut remaining ← inferType function
    let mut proof := mkApp2 (Lean.mkConst ``Eq.refl [1]) remaining function
    let mut left := function
    let mut right := function
    for name in names do
      let .forallE _ _ codomain _ := remaining | throwError "expected an identifier binder"
      remaining := codomain
      let quoted := mkApp (Lean.mkConst ``LP64ClightContext.sourceIdentifier) (mkStrLit name)
      let (digits, step) := identifierDigits name
      proof := mkAppN (Lean.mkConst ``congr [1, 1])
        #[positive, codomain, left, right, quoted, digits, proof, step]
      left := mkApp left quoted
      right := mkApp right digits
    -- The proof and the rewritten evaluation share the same applications.
    return _root_.ShareCommon.shareCommon' (right, proof)

end CertiLean.Tactic.Quote
