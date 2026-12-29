/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.SelectNumber
public import CertiLean.Tactic.Certify.Comparison

/-!
# Source proofs for returning a compared operand

Recover the two argument positions from the impure comparison or its
forwarding caller. The kernel checks the generated comparison, both
retains and both returns, including the polarity of the branch.
-/

public meta section

namespace CertiLean.Tactic.Certify.Selection

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)

/-- Only the two compared parameters may be retained. -/
private def test? (d : Decl .impure) : Option NatComparison := do
  let .code (.let val (.cases branch)) := d.value | none
  let .fap target #[.fvar x, .fvar y] := val.value | none
  guard (branch.discr == val.fvarId && branch.alts.size == 2 && d.params.size ≥ 2)
  guard (d.params[d.params.size - 2]!.fvarId == x && d.params.back!.fvarId == y)
  let retained ← branch.alts.mapM fun alt => do
    let .inc v 1 true false (.return out) := alt.getCode | none
    guard (v == out && (v == x || v == y))
    return v
  let #[left, right] := retained | none
  guard (left != right)
  NatComparison.ofSource? target

/-- A worker of arity two receives exactly the selected caller arguments. -/
private def candidate? (d : Decl .impure) (recording : Recording) :
    Option (NatComparison × Option Name × Array Nat) := do
  if let some c := test? d then return (c, none, #[d.params.size - 2, d.params.size - 1])
  let .fap target _ ← Direct.returned? d | none
  let some #[x, y] := Direct.positions? d | none
  let worker ← recording.internalized.declarations.find? (·.name == target)
  guard (worker.params.size == 2)
  return (← test? worker, some target, #[x, y])

/-- The two signedness choices determine the interpretation of both
operands and of the retained result. -/
private def checks (ns : Name) (recording : Recording) (c : NatComparison)
    (worker : Option Name) (arity : Nat) (positions : Array Nat) : TermElabM Expr := do
  let name := ns ++ `total
  let target := worker.elim ns fun f => ns ++ `callee ++ f
  let input := mkCIdent (target ++ `input)
  let ([⟨n, proof⟩], fs) ← Comparison.select target recording [c]
    | throwError "expected one comparison"
  let slice ← exprToSyntax proof
  let member ← exprToSyntax n.member
  let ce ← exprToSyntax (Calls.quoteComparison c)
  let ids ← exprToSyntax (Calls.quoteIdentifiers n.ids)
  let (kind, lift, read) ← match c.domain with
    | .nat => pure (← `(NumericField.Kind.natural), ← `(Int.ofNat), ← `(fun _ _ => rfl))
    | .int => pure (← `(NumericField.Kind.integer), ← `(@id Int),
        ← `(fun m v => congrFun Option.map_id.symm (Concrete.Runtime.MpzGhost.intOf
          Concrete.Runtime.MpzGhost.ofExtent m v)))
  let ok ← elabClosed name (← `((⟨⟨rfl, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, List.mem_append_right _ (.head _), $slice, $member⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, $read⟩ :
    SelectNumber.TestOn $input
      ((SelectNumber.inspect ($input).function).get (by decide +kernel)) $ce $ids $fs $kind $lift)))
  let ready ← exprToSyntax ok
  if worker.isNone then
    return ← elabClosed name (← `(fun {B : Type} => SelectNumber.total (B := B) $ready))
  let root := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let a := Syntax.mkNumLit (toString arity)
  let ps ← exprToSyntax (Calls.quote positions.toList)
  elabClosed name (← `(fun {B : Type} =>
    SelectNumber.forward (B := B) (root := $root)
      (outer := ((DirectCall.inspect $fn).get (by decide +kernel)))
      (s := ⟨$a, $ps, rfl, by decide +kernel, by decide +kernel⟩)
      $ready rfl rfl ⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
        ⟨rfl, rfl⟩, mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel)),
        rfl, by decide +kernel, by decide +kernel⟩))

/-- The source equation refers to the full application. A wrapper's
projection must be injective on the entire source result type. -/
private def add (spec : Name) (arity : Nat) (recording : Recording) (c : NatComparison)
    (worker : Option Name) (positions : Array Nat) : TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let type := mkConst (match c.domain with | .int => ``Int | .nat => ``Nat)
  let lemma ← checks (spec ++ `certified) recording c worker arity positions
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let a ← Direct.payload xs[positions[0]!]! type
    let b ← Direct.payload xs[positions[1]!]! type
    let answer := mkAppN source xs
    let (view, inj) ← Direct.resultView type answer
    let applied := mkAppN lemma #[result, a, b, view, inj, answer]
    let goal := (← whnf (← inferType applied)).bindingDomain!
    let some (_, lhs, _) := goal.eq? | throwError "expected a selection equation"
    let layout ← exprToSyntax lhs.getAppArgs[0]!
    let x ← exprToSyntax a
    let y ← exprToSyntax b
    let relation ← match c with
      | .eq | .intEq => `($x = $y)
      | .lt | .intLt => `($x < $y)
      | .le | .intLe => `($x ≤ $y)
    let pick ← `(SelectNumber.pick_decide $layout $relation $x $y)
    let witness ← match c.domain with
      | .int => pure pick
      | .nat => do
        let ce ← exprToSyntax (Calls.quoteComparison c)
        `(Eq.trans (congrArg (fun t => SelectNumber.Layout.pick $layout t $x $y)
          (Tactic.Header.NatCompare.natTest_eq_test $ce $x $y).symm) $pick)
    let eqn ← Term.withoutErrToSorry <| Term.withSynthesize do
      let proof ← Term.elabTerm witness none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    unless ← isDefEq (← inferType eqn) goal do
      throwError "the source does not select the retained operand"
    mkLambdaFVars xs (mkApp applied eqn)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The generated comparison returns the represented Lean result of {spec}."

/-- Return a compared operand, preserving the complete source telescope. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some (c, worker, positions) := candidate? d recording | return result
  let rep := match c.domain with
    | .int => TotalRepresentation.integer
    | .nat => .natural
  let inputs := Direct.inputScope d.params.size (positions.toList.map (·, rep))
  withObjectTotal spec result "selectNumberTotal"
    { runtime := .chosen, inputs, output := rep }
    (add spec d.params.size recording c worker positions)

end CertiLean.Tactic.Certify.Selection
