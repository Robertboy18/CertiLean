/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticTripleSource
public import CertiLean.Tactic.Certify.ArithmeticChain

/-!
# Source certificates for three arithmetic operations

Check both releases, all three operands and every header slice against
the same emitted program. No guard is added to the Lean source telescope.
-/

public meta section

namespace CertiLean.Tactic.Certify.TripleCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open CertiLean.Tactic.Header
open ArithmeticChainCall (dischargeFresh selectSigned)

private inductive Operations where
  | nat (k h j : NatArithClight.Kind)
  | int (k h j : IntArithClight.Kind)

private structure Site where
  positions : Array Nat
  reverse : Bool
  operations : Operations

/-- A single intermediate is live at each step boundary. The binary
last call must reuse the first formal operand directly. -/
private def site? (d : Decl .impure) : Option Site := do
  let .code code := d.value | none
  let .let first more := code | none
  let .let second (.dec gone 1 true _ none tail) := more | none
  let .let third (.dec done 1 true _ none (.return out)) := tail | none
  guard (gone == first.fvarId && done == second.fvarId && out == third.fvarId)
  let .fap _ start := first.value | none
  let .fap _ #[.fvar u, .fvar v] := second.value | none
  let .fap _ finish := third.value | none
  let reverse := v == first.fvarId
  guard (reverse != (u == first.fvarId))
  let z := if reverse then u else v
  let positions ← Direct.parameterSlots? d (start.push (.fvar z))
  match start, finish with
  | #[.fvar _], #[.fvar value] => guard (value == second.fvarId)
  | #[.fvar x, .fvar _], #[.fvar value, .fvar y] => guard (value == second.fvarId && y == x)
  | _, _ => none
  if let some (k, _) := Calls.natArithCall? code then
    let (h, _) ← Calls.natArithCall? more
    let (j, _) ← Calls.natArithCall? tail
    guard (start.size == 2 && [k, h, j].all Inline.NatArith.unrestricted)
    return ⟨positions, reverse, .nat k h j⟩
  let (k, _) ← Calls.intArithCall? code
  let (h, _) ← Calls.intArithCall? more
  let (j, _) ← Calls.intArithCall? tail
  guard (k.builds && (h.builds || !reverse) && j.builds)
  return ⟨positions, reverse, .int k h j⟩

private def checks (ns : Name) (recording : Recording) (arity : Nat) (q : Site) :
    TermElabM Expr := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let single ← exprToSyntax (toExpr (q.positions.size == 2))
  let reverse ← exprToSyntax (toExpr q.reverse)
  let size := Syntax.mkNumLit (toString arity)
  let n := Syntax.mkNumLit (toString q.positions.size)
  let args ← exprToSyntax (toExpr q.positions.toList)
  let slots ← `((⟨$size, $args, rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots $n))
  let caller ← `(((ArithmeticChain.Triple.inspect ($input).function $single $reverse).get
    (by decide +kernel)))
  let ((k, fs, one, x), (h, gs, two, y), (j, hs, three, z)) ← match q.operations with
    | .nat k h j => pure (← NaturalCall.select ns recording k, ← NaturalCall.select ns recording h,
        ← NaturalCall.select ns recording j)
    | .int k h j => pure (← selectSigned ns recording k, ← selectSigned ns recording h,
        ← selectSigned ns recording j)
  let first ← WordPathCall.localAt 0
  let second ← WordPathCall.localAt 1
  let third ← WordPathCall.localAt 2
  let release ← `(⟨($input).programCertificate.definitionNamesNodup,
    mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel)), by decide +kernel⟩)
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩,
    ⟨$x, by decide +kernel, $first⟩, ⟨$y, by decide +kernel, $second⟩,
    ⟨$z, by decide +kernel, $third⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, $release, by decide +kernel, by decide +kernel⟩)
  match q.operations with
  | .nat .. =>
    elabClosed name (← `(fun {B : Type} =>
      ArithmeticChain.Triple.naturalWith (i := $input) (q := $caller) (s := $slots)
        (k := $k) (h := $h) (j := $j) (fs := $fs ++ $gs ++ $hs) (B := B)
        $checked $one $two $three rfl rfl rfl))
  | .int .. =>
    let middle ← if q.reverse then `(Or.inl rfl) else `(Or.inr rfl)
    elabClosed name (← `(fun {B : Type} =>
      ArithmeticChain.Triple.signedWith (i := $input) (q := $caller) (s := $slots)
        (single := $single) (k := $k) (h := $h) (j := $j) (fs := $fs ++ $gs ++ $hs) (B := B)
        $checked $one $two $three rfl $middle rfl rfl rfl rfl))

private def add (spec : Name) (arity : Nat) (recording : Recording) (q : Site) :
    TermElabM KernelCost := do
  let lemma ← checks (spec ++ `certified) recording arity q
  let type := mkConst (match q.operations with | .nat .. => ``Nat | .int .. => ``Int)
  Direct.add spec arity q.positions type fun fields result => do
    let (view, inj) ← Direct.resultView type result
    let params := if fields.size == 2 then #[fields[0]!, fields[0]!, fields[1]!] else fields
    let proof := mkAppN lemma (#[← inferType result] ++ params ++ #[view, inj, result])
    match q.operations with
    | .nat .. => Direct.agree (← dischargeFresh (← dischargeFresh (← dischargeFresh proof)))
    | .int .. => Direct.agree proof

/-- Keep the original arguments in declaration order in the diagnostic. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some q := site? d | return result
  let output : TotalRepresentation := match q.operations with
    | .nat .. => .natural
    | .int .. => .integer
  let inputs := Direct.inputScope d.params.size (q.positions.toList.map (·, output))
  withObjectTotal spec result "tripleArithmeticTotal"
    { runtime := .chosenDigits, inputs, output } (add spec d.params.size recording q)

end CertiLean.Tactic.Certify.TripleCall
