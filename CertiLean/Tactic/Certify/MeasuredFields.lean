/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.MeasuredFields
public import CertiLean.Tactic.Certify.MeasureCaller

/-!
# Certifying operations on a measured field and a position

Recover the common parent and object slots from the compiler layout.
The source projections independently have to agree with the entire
Lean application. The generated C code fixes both the argument order
and the resolution of the size and numerical operations.
-/

public meta section

namespace CertiLean.Tactic.Certify.MeasuredFields

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)
open CertiLean.Tactic.Header
open WordPathCall (localAt)

/-- A common parent, two distinct slots and a final operation. -/
private structure Site where
  arg : Nat
  outer : Option Nat
  collection : Nat
  position : Nat
  measure : Name
  reverse : Bool
  operation : NaturalCall.Operation

/-- Check each use of a getter's result. In particular, the two readings
must have the same base and come from different slots of that base. -/
private def site? (d : Decl .impure) : Option Site := do
  let .code (.let first (.let second rest)) := d.value | none
  let .oproj i source := first.value | none
  let .oproj j parent := second.value | none
  let (outer, collection, position, obj, pos, tail) ←
    if parent == source then
      pure (none, i, j, first.fvarId, second.fvarId, rest)
    else do
      guard (parent == first.fvarId)
      let .let third tail := rest | none
      let .oproj k other := third.value | none
      guard (other == parent)
      pure (some i, j, k, second.fvarId, third.fvarId, tail)
  guard (collection != position)
  let arg ← d.params.findIdx? (·.fvarId == source)
  let .let size last := tail | none
  let .fap name args := size.value | none
  let some (.fvar input) := args.back? | none
  guard (input == obj)
  let measure := Source.canonical name
  guard (MeasureCall.supported measure)
  let .let call (.return result) := last | none
  let .fap target #[.fvar x, .fvar y] := call.value | none
  guard (result == call.fvarId)
  let reverse := x == pos
  guard (if reverse then y == size.fvarId else x == size.fvarId && y == pos)
  if let some (k, _) := Calls.natArithCall? last then
    guard (Inline.NatArith.unrestricted k)
    return ⟨arg, outer, collection, position, measure, reverse, .arithmetic k⟩
  let test ← NatComparison.ofSource? target
  let .nat := test.domain | none
  return ⟨arg, outer, collection, position, measure, reverse, .comparison test⟩

/-- Reconstruct the entire function with its exact locals, getter calls,
measure contract and comparison or arithmetic slice. -/
private def checks (ns : Name) (recording : Recording) (q : Site) : TermElabM Expr := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let arg := Syntax.mkNumLit (toString q.arg)
  let outer ← exprToSyntax (toExpr q.outer)
  let buffer := Syntax.mkNumLit (toString q.collection)
  let pos := Syntax.mkNumLit (toString q.position)
  let reverse ← exprToSyntax (toExpr q.reverse)
  let k ← MeasureCall.kind q.measure
  let caller ← `(((ObjectMeasure.Fields.inspect ($input).function $arg $outer
    $buffer $pos $reverse).get (by decide +kernel)))
  let path ← if q.outer.isSome then
      `(⟨rfl, by decide +kernel, List.mem_append_right _ (.head _)⟩)
    else `(True.intro)
  let offset := if q.outer.isSome then 1 else 0
  let collection ← localAt offset
  let position ← localAt (offset + 1)
  let count ← localAt (offset + 2)
  let dst ← localAt (offset + 3)
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel, $path,
    ⟨⟨rfl, by decide +kernel, $collection⟩, by decide +kernel, $count,
      mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel))⟩,
    $position, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩)
  match q.operation with
  | .comparison c =>
    let ([⟨node, proof⟩], _) ← Comparison.select ns recording [c]
      | throwError "expected one comparison"
    let slice ← exprToSyntax proof
    let member ← exprToSyntax node.member
    let ce ← exprToSyntax (Calls.quoteComparison c)
    let ids ← exprToSyntax (Calls.quoteIdentifiers node.ids)
    elabClosed name (← `(ObjectMeasure.Fields.comparison (i := $input) (l := $caller)
      (k := $k) (c := $ce) (ids := $ids) $checked rfl
      ⟨by decide +kernel, $dst, $slice, $member⟩))
  | .arithmetic op =>
    let (operation, helpers, slice, member) ← NaturalCall.select ns recording op
    elabClosed name (← `(fun {B : Type} =>
      ObjectMeasure.Fields.arithmetic (i := $input) (l := $caller) (k := $k) (op := $operation)
        (fs := $helpers) (B := B) $checked $slice $member (by decide +kernel) $dst rfl))

/-- An independent source equation rules out reversed or unrelated fields. -/
private def add (spec : Name) (arity : Nat) (recording : Recording) (q : Site) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let lemma ← checks (spec ++ `certified) recording q
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let x := xs[q.arg]!
    let parent ← q.outer.elim (pure x) fun i => MeasureCall.projected x i
    let a ← MeasureCall.data q.measure (← MeasureCall.projected parent q.collection)
    let answer := mkAppN source xs
    let b ← NumericFieldCall.field parent q.position (mkConst ``Nat) answer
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
    mkLambdaFVars xs (← NumericFieldCall.agree applied x)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The measured call returns {spec} under the LP64 collection bounds, for every Nat field."

/-- Operate on a collection count and an unrestricted natural field. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some q := site? d | return result
  let output := match q.operation with
    | .arithmetic _ => TotalRepresentation.natural
    | .comparison _ => .scalar
  withObjectTotal spec result "measuredFieldsTotal"
    { runtime := .chosen, inputs := Direct.inputScope d.params.size [(q.arg, .measuredFields)],
      output }
    (add spec d.params.size recording q)

end CertiLean.Tactic.Certify.MeasuredFields
