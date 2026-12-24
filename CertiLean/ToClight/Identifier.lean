/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Base.Kernel
import CertiLean.Runtime.Lowering.LP64

/-!
# Quoting Clight identifiers by their source names

`addValueReusing` quotes a computed value as a constructor term and proves the
equation `term = .ok literal` by `Eq.refl`, checked by the kernel. The Clight
identifier of a source name `s` is the `Clight.Positive`
`LP64ClightContext.sourceIdentifier s`, 21 constructors for each character of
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
-/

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
The characters whose 21-bit codes, most significant bit first, are the bits
`bits` in blocks of 21, the last character first, followed by `characters`;
`none` when the number of bits is not a multiple of 21.
-/
partial def charactersOf (bits : List Bool) (characters : List Char) : Option (List Char) :=
  match bits with
  | [] => some characters
  | _ =>
      if bits.length < 21 then none
      else
        let code := (bits.take 21).foldl (fun code bit => 2 * code + bit.toNat) 0
        charactersOf (bits.drop 21) (Char.ofNat code :: characters)

/--
The source name `s` with `LP64ClightContext.sourceIdentifier s = identifier`,
if there is one: the decoding of the bits below the outer `bit0`, kept only
when `sourceIdentifier` maps it back to `identifier`.
-/
def sourceName? (identifier : Clight.Positive) : Option String := do
  let .bit0 rest := identifier | none
  let name := String.ofList (← charactersOf (positiveBits rest) [])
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

/--
The characters of `name` as the list `[Char.ofNat n₁, …, Char.ofNat nₖ]` of their code points:
the argument of `String.ofList` in the kernel's unfolding of the string literal `name`.
-/
def characterList (name : String) : Expr :=
  name.toList.foldr
    (fun character rest => mkApp3 (Lean.mkConst ``List.cons [.zero]) (Lean.mkConst ``Char)
      (mkApp (Lean.mkConst ``Char.ofNat) (mkRawNatLit character.toNat)) rest)
    (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``Char))

/--
For a closed term `term`, the term `F b₁ … bₖ` and a proof of `F a₁ … aₖ = F b₁ … bₖ`, where
`a₁`, …, `aₖ` are the distinct subterms `sourceIdentifier "sᵢ"` of `term`, `F` is `term` with
them abstracted (so `F a₁ … aₖ` reduces to `term`), and `bᵢ` is
`.bit0 (List.foldl appendIdentifierCharacter .one cᵢ)` for the character list `cᵢ` of `sᵢ`
(`characterList`). The proof is a chain of `congr` over the equations `aᵢ = bᵢ`, each
`LP64ClightContext.sourceIdentifier_eq_foldl` at `String.ofList cᵢ` followed by
`String.toList_ofList cᵢ`. The kernel matches `aᵢ` with the left side
`sourceIdentifier (String.ofList cᵢ)` by unfolding the literal `"sᵢ"` to `String.ofList cᵢ` and
comparing the two lists of characters, so it decodes no string. With `String.toList_ofList cᵢ`
alone it compares `aᵢ` with the fold over `(String.ofList cᵢ).toList` by computing both, and
the check of one equation takes about 0.4k kernel heartbeats times the square
of the length of `sᵢ` (1609k at 52 characters, 7683k at 124), in each theorem that uses the proof
(`checks` and `ready` of `certify`). A kernel computation on `F b₁ … bₖ` then folds the
characters directly, which costs far less than decoding the string `sᵢ`.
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
  let characters := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Char)
  let fold := Expr.lam `characters characters (mkApp (Lean.mkConst ``Clight.Positive.bit0)
    (mkApp5 (Lean.mkConst ``List.foldl [.zero, .zero]) positive (Lean.mkConst ``Char)
      (Lean.mkConst ``LP64ClightContext.appendIdentifierCharacter) (Lean.mkConst ``Clight.Positive.one)
      (.bvar 0))) .default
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
      let list := characterList name
      let quoted := mkApp (Lean.mkConst ``LP64ClightContext.sourceIdentifier) (mkStrLit name)
      let bits := fold.beta #[list]
      let string := mkApp (Lean.mkConst ``String.ofList) list
      let decoded := mkApp (Lean.mkConst ``String.toList) string
      let step := mkAppN (Lean.mkConst ``Eq.trans [1]) #[positive,
        mkApp (Lean.mkConst ``LP64ClightContext.sourceIdentifier) string, fold.beta #[decoded],
        bits,
        mkApp (Lean.mkConst ``LP64ClightContext.sourceIdentifier_eq_foldl) string,
        mkAppN (Lean.mkConst ``congrArg [1, 1]) #[characters, positive, decoded, list, fold,
          mkApp (Lean.mkConst ``String.toList_ofList) list]]
      proof := mkAppN (Lean.mkConst ``congr [1, 1])
        #[positive, codomain, left, right, quoted, bits, proof, step]
      left := mkApp left quoted
      right := mkApp right bits
    -- The proof and the rewritten evaluation share the same applications.
    return _root_.ShareCommon.shareCommon' (right, proof)

end CertiLean.Tactic.Quote
