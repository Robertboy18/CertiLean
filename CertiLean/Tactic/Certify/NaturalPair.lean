/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NaturalPair
public import CertiLean.Tactic.Certify.MeasureCaller

/-!
# Natural operations on two separate source parameters

The first parameter is projected or measured. A different parameter
supplies the other word. Check their positions and the order used at the
call before checking the equation against the full source application.
-/

public meta section

namespace CertiLean.Tactic.Certify.NaturalPairCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)
open CertiLean.Tactic.Header
open WordPathCall (localAt)

private structure Site where
  arg : Nat
  fields : List Nat
  measure : Option Name
  other : Nat
  reverse : Bool
  operation : NaturalCall.Operation

/-- Consume exactly one projected number or one collection measurement.
The other operand must be a distinct parameter, even if its value aliases. -/
private def site? (d : Decl .impure) : Option Site := do
  let path ← WordPathCall.inspect? d
  let (measure, arg, value, last) ← match path.body with
    | .let size tail@(.let _ (.return _)) => do
      let .fap name args := size.value | none
      let k := Source.canonical name
      guard (MeasureCall.supported k)
      let some (.fvar obj) := args.back? | none
      pure (some k, ← path.argument? d obj, size.fvarId, tail)
    | _ => do
      let some (_, dst) := path.endpoints | none
      pure (none, ← path.argument? d dst, dst, path.body)
  let .let call (.return out) := last | none
  let .fap target #[.fvar x, .fvar y] := call.value | none
  guard (out == call.fvarId)
  let reverse := y == value
  guard (reverse != (x == value))
  let other ← d.params.findIdx? (·.fvarId == if reverse then x else y)
  guard (arg != other)
  if let some (k, _) := Calls.natArithCall? last then
    guard (Inline.NatArith.unrestricted k)
    return ⟨arg, path.indices, measure, other, reverse, .arithmetic k⟩
  let op ← NatComparison.ofSource? target
  let .nat := op.domain | none
  return ⟨arg, path.indices, measure, other, reverse, .comparison op⟩

/-- Check the slot selection, complete function, and reachable calls.
A count helper is required precisely for a measured input. -/
private def checks (ns : Name) (recording : Recording) (arity : Nat) (q : Site) :
    TermElabM Expr := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let n := Syntax.mkNumLit (toString arity)
  let arg := Syntax.mkNumLit (toString q.arg)
  let other := Syntax.mkNumLit (toString q.other)
  let fields ← exprToSyntax (toExpr q.fields)
  let sized ← exprToSyntax (toExpr q.measure.isSome)
  let reverse ← exprToSyntax (toExpr q.reverse)
  let slots ← `((⟨$n, [$arg, $other], rfl, by decide +kernel, by decide +kernel⟩ :
    DirectCall.Slots 2))
  let caller ← `(((NaturalPair.inspect ($input).function $arg $other $fields
    $sized $reverse).get (by decide +kernel)))
  let getters ← WordPathCall.ready q.fields.length
  let extra ← if q.fields.isEmpty then `([]) else `(NumericField.helpers)
  let (mode, ready, offset) ← match q.measure with
    | none => pure (← `(NaturalPair.Mode.field), ← `(True.intro), q.fields.length)
    | some measure => do
      let k ← MeasureCall.kind measure
      let count ← localAt q.fields.length
      let ready ← `(⟨⟨True.intro, by decide +kernel, $count,
        mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel))⟩,
        by decide +kernel⟩)
      pure (← `(NaturalPair.Mode.count $k), ready, q.fields.length + 1)
  let dst ← localAt offset
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩, $getters,
    by decide +kernel, $ready, by decide +kernel, by decide +kernel⟩)
  match q.operation with
  | .comparison c =>
    let ([⟨node, proof⟩], _) ← Comparison.select ns recording [c]
      | throwError "expected a single comparison"
    let slice ← exprToSyntax proof
    let member ← exprToSyntax node.member
    let ce ← exprToSyntax (Calls.quoteComparison c)
    let ids ← exprToSyntax (Calls.quoteIdentifiers node.ids)
    elabClosed name (← `(NaturalPair.comparison (i := $input) (l := $caller)
      (s := $slots) (q := $mode) (c := $ce) (ids := $ids)
      (fs := [($caller).op.dec, ($ids).compare] ++ $extra) $checked rfl
      ⟨by decide +kernel, $dst, $slice, $member⟩))
  | .arithmetic k =>
    let (operation, helpers, slice, member) ← NaturalCall.select ns recording k
    elabClosed name (← `(fun {B : Type} =>
      NaturalPair.arithmetic (i := $input) (l := $caller) (s := $slots) (q := $mode)
        (k := $operation) (fs := $helpers ++ $extra) (B := B) $checked $slice $member
        (by decide +kernel) $dst rfl))

/-- The agreement proof is either definitional or an equality decision
transported through the actual injective projection of the parameter. -/
def agree (applied arg field : Expr) : TermElabM Expr := do
  let goal := (← whnf (← inferType applied)).bindingDomain!
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a source equation"
  if ← isDefEq lhs rhs then return mkApp applied (← mkEqRefl lhs)
  let (``Decidable.decide, #[p, d]) := rhs.getAppFnArgs
    | throwError "expected a source decision"
  let some (_, x, y) := (← whnf p).eq? | throwError "expected a source equality"
  let inj ← Retain.payloadInjection arg field
  let proof ← mkAppM ``NaturalPair.equal #[inj, x, y, d]
  unless ← isDefEq (← inferType proof) goal do throwError "the payload equality differs"
  return mkApp applied proof

/-- The terminal source field must agree with its compiler slot and the
final operation must implement the entire original Lean application. -/
private def add (spec : Name) (arity : Nat) (recording : Recording) (q : Site) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let lemma ← checks (spec ++ `certified) recording arity q
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let mut obj := xs[q.arg]!
    for k in q.fields do obj ← MeasureCall.projected obj k
    let a ← match q.measure with
      | some measure => MeasureCall.data measure obj
      | none => Direct.payload obj (mkConst ``Nat)
    let b ← Direct.payload xs[q.other]! (mkConst ``Nat)
    let answer := mkAppN source xs
    let applied ← match q.operation with
      | .arithmetic _ => do
        let (view, inj) ← Direct.resultView (mkConst ``Nat) answer
        pure (mkAppN lemma #[result, a, b, view, inj, answer])
      | .comparison _ => do
        if ← isDefEq result (mkConst ``Bool) then pure (mkApp3 lemma a b answer)
        else
          let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
            | throwError "expected a Boolean or decision"
          pure (mkApp3 lemma a b (mkApp2 (mkConst ``Decidable.decide) p answer))
    let proof ← agree applied xs[q.other]! b
    mkLambdaFVars xs (if q.measure.isSome then proof else mkApp proof (mkConst ``True.intro))
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"This call returns {spec} for every represented Nat, subject to any collection size bound."

/-- Maintain the original order of all source positions in the scope. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some q := site? d | return result
  let input := if q.measure.isSome then TotalRepresentation.boxedCount else .naturalField
  let inputs := Direct.inputScope d.params.size [(q.arg, input), (q.other, .natural)]
  let output := match q.operation with
    | .arithmetic _ => TotalRepresentation.natural
    | .comparison _ => .scalar
  withObjectTotal spec result "naturalPairTotal" { runtime := .chosen, inputs, output }
    (add spec d.params.size recording q)

end CertiLean.Tactic.Certify.NaturalPairCall
