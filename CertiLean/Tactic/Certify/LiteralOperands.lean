/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.LiteralResults
public import CertiLean.Tactic.Certify.ArithmeticChain

/-!
# Source certificates for arithmetic with a literal and a release

Check the literal and the helper calls inside the actual worker.
Any outer wrapper must supply both worker arguments in order.
-/

public meta section

namespace CertiLean.Tactic.Certify.LiteralCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open CertiLean.Tactic.Header
open Concrete.Runtime.Contract (NatComparison)
open CertiLean.EmitC.ArithmeticChain
open WordPathCall (localAt)
open ArithmeticChainCall (dischargeFresh)

private structure CallsAt where
  positions : Array Nat
  first : NatArithClight.Kind
  second : NaturalCall.Operation
  literalLeft : Bool
  reverse : Bool
  worker : Option Name := none

/-- A single literal and two calls whose intermediate is released after
its last use. The second call can also reuse the literal. -/
private def direct? (d : Decl .impure) : Option CallsAt := do
  let .code (.let lit start) := d.value | none
  let .lit (.nat _) := lit.value | none
  let .let first tail := start | none
  let .let last (.dec gone 1 true _ none (.return out)) := tail | none
  guard (gone == first.fvarId && out == last.fvarId)
  let .fap _ #[.fvar x, .fvar y] := first.value | none
  let .fap target #[.fvar u, .fvar v] := last.value | none
  let literalLeft := x == lit.fvarId
  let reverse := v == first.fvarId
  guard (literalLeft != (y == lit.fvarId) && reverse != (u == first.fvarId))
  let firstArg := if literalLeft then y else x
  let other := if reverse then u else v
  let positions ← Direct.parameterSlots? d (if other == lit.fvarId then #[.fvar firstArg]
    else #[.fvar firstArg, .fvar other])
  let (k, _) ← Calls.natArithCall? start
  guard (Inline.NatArith.unrestricted k)
  if let some (h, _) := Calls.natArithCall? tail then
    guard (Inline.NatArith.unrestricted h)
    return { positions, first := k, second := .arithmetic h, literalLeft, reverse }
  let c ← NatComparison.ofSource? target
  let .nat := c.domain | none
  return { positions, first := k, second := .comparison c, literalLeft, reverse }

/-- A comparison wrapper may omit indices, proofs or other unused values. -/
private def calls? (d : Decl .impure) (recording : Recording) : Option CallsAt := do
  if let some q := direct? d then return q
  let .fap target args ← Direct.returned? d | none
  guard (args.size == 2)
  let positions ← Direct.parameterSlots? d args
  let inner ← recording.internalized.declarations.find? (·.name == target)
  guard (inner.params.size == 2)
  let q ← direct? inner
  let .comparison _ := q.second | none
  guard (q.positions == #[0, 1])
  return { q with positions, worker := some target }

/-- The wrapper and worker are checked separately against the same program. -/
private def checks (ns : Name) (recording : Recording) (arity : Nat) (q : CallsAt) :
    TermElabM Expr := do
  let name := ns ++ `total
  let actual := q.worker.elim ns (fun f => ns ++ `callee ++ f)
  let input := mkCIdent (actual ++ `input)
  let a := Syntax.mkNumLit (toString arity)
  let positions ← exprToSyntax (Calls.quote q.positions.toList)
  let n := Syntax.mkNumLit (toString q.positions.size)
  let outerSlots ← `((⟨$a, $positions, rfl, by decide +kernel, by decide +kernel⟩ :
    DirectCall.Slots $n))
  let slots ← if q.worker.isNone then pure outerSlots else `(LiteralOperands.both)
  let single ← exprToSyntax (toExpr (q.positions.size == 1))
  let first ← exprToSyntax (toExpr q.literalLeft)
  let second ← exprToSyntax (toExpr q.reverse)
  let caller ← `(((LiteralOperands.inspect ($input).function $first $second).get
    (by decide +kernel)))
  let (k, fs, one, member) ← NaturalCall.select actual recording q.first
  let lit ← localAt 0
  let intermediate ← localAt 1
  let dst ← localAt 2
  let saved ← if q.positions.size == 1 then `(rfl) else `(by decide +kernel)
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩,
    ⟨$lit, by decide +kernel⟩, by decide +kernel, $saved, by decide +kernel,
    ⟨$member, by decide +kernel, $intermediate⟩, by decide +kernel, by decide +kernel⟩)
  let release ← `(⟨($input).programCertificate.definitionNamesNodup,
    mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel)), by decide +kernel⟩)
  match q.second with
  | .arithmetic h =>
    let (op, gs, two, defined) ← NaturalCall.select actual recording h
    elabClosed name (← `(fun {B : Type} =>
      LiteralOperands.arithmetic (i := $input) (q := $caller) (s := $slots) (single := $single)
        (k := $k) (h := $op) (fs := $fs ++ $gs ++ CompareBranch.Literal.helpers) (B := B)
        $checked $one $two rfl rfl ⟨⟨$defined, by decide +kernel, $dst⟩, by decide +kernel,
          $release, rfl⟩))
  | .comparison c =>
    let ([⟨node, proof⟩], gs) ← Comparison.select actual recording [c]
      | throwError "expected one natural comparison"
    let slice ← exprToSyntax proof
    let defined ← exprToSyntax node.member
    let op ← exprToSyntax (Calls.quoteComparison c)
    let ids ← exprToSyntax (Calls.quoteIdentifiers node.ids)
    let test ← `(⟨rfl, ⟨by decide +kernel, $dst, $slice, $defined⟩, $release, rfl⟩)
    if q.worker.isNone then
      return ← elabClosed name (← `(LiteralOperands.comparison (i := $input) (q := $caller)
        (s := $slots) (single := $single) (k := $k) (c := $op) (ids := $ids)
        (fs := $fs ++ $gs ++ CompareBranch.Literal.helpers) $checked $one rfl $test))
    let outer := mkCIdent (ns ++ `input)
    let fn := mkCIdent (ns ++ `function)
    elabClosed name (← `(LiteralOperands.forward (i := $outer) (j := $input) (q := $caller)
      (slots := $outerSlots) (outer := ((DirectCall.inspect $fn).get (by decide +kernel)))
      (k := $k) (c := $op) (ids := $ids) (fs := $fs ++ $gs ++ CompareBranch.Literal.helpers)
      $checked $one rfl $test ⟨rfl, ⟨rfl, by decide +kernel, by decide +kernel,
        by decide +kernel⟩, ⟨rfl, rfl⟩, rfl, rfl, by decide +kernel, by decide +kernel,
        by decide +kernel⟩))

private def add (spec : Name) (arity : Nat) (recording : Recording) (q : CallsAt) :
    TermElabM KernelCost := do
  let lemma ← checks (spec ++ `certified) recording arity q
  Direct.add spec arity q.positions (mkConst ``Nat) fun fields answer => do
    let (a, b) ← match fields with
      | #[a] => pure (a, a)
      | #[a, b] => pure (a, b)
      | _ => throwError "expected one or two numerical parameters"
    let result ← inferType answer
    match q.second with
    | .arithmetic _ =>
      let (view, inj) ← Direct.resultView (mkConst ``Nat) answer
      let applied := mkAppN lemma #[result, a, b, view, inj, answer]
      Direct.agree (← dischargeFresh (← dischargeFresh applied))
    | .comparison _ =>
      let value ← if ← isDefEq result (mkConst ``Bool) then pure answer else do
        let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
          | throwError "expected a Boolean or decision"
        pure (mkApp2 (mkConst ``Decidable.decide) p answer)
      Direct.agree (← dischargeFresh (mkApp3 lemma a b value))

/-- The scope follows the source positions, including unused arguments. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some q := calls? d recording | return result
  let inputs := Direct.inputScope d.params.size (q.positions.toList.map (·, .natural))
  let output : TotalRepresentation := match q.second with
    | .arithmetic _ => .natural
    | .comparison _ => .scalar
  withObjectTotal spec result "literalChainTotal" { runtime := .chosenDigits, inputs, output }
    (add spec d.params.size recording q)

end CertiLean.Tactic.Certify.LiteralCall
