/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareField
public import CertiLean.Tactic.Certify.Comparison
public import CertiLean.Tactic.Certify.NumericField
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-!
# Numeric predicates on projected constructor fields

Recover the field from the compiler's object slot number. The source
equation checks both the comparison and the complete wrapper operation.
-/

public meta section

namespace CertiLean.Tactic.Certify.Comparison

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)

/-- Position of the source argument, its projected word, and the comparison. -/
private structure Projection where
  arg : Nat
  index : Nat
  comparison : NatComparison
  left : Bool

/-- Check the use of a field in the only comparison, with a literal
on either side. The Clight statement is checked independently. -/
private def projection? (d : Decl .impure) : Option Projection := do
  let .code (.let proj (.let lit (.let test (.return out)))) := d.value | none
  let .oproj index x := proj.value | none
  let arg ← d.params.findIdx? (·.fvarId == x)
  let .lit (.nat _) := lit.value | none
  let .fap target #[.fvar a, .fvar b] := test.value | none
  guard (out == test.fvarId)
  let left := a == lit.fvarId
  guard (if left then b == proj.fvarId else a == proj.fvarId && b == lit.fvarId)
  let c ← NatComparison.ofSource? target
  let .nat := c.domain | none
  return ⟨arg, index, c, left⟩

/-- Resolve the helper slice and recheck the exact position, literal and
order of the arguments in the generated function. -/
private def fieldCertificate (ns : Name) (recording : Recording) (q : Projection) :
    TermElabM Expr := do
  let ([⟨n, proof⟩], _) ← select ns recording [q.comparison] | throwError "expected one comparison"
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let slice ← exprToSyntax proof
  let member ← exprToSyntax n.member
  let ce ← exprToSyntax (Calls.quoteComparison q.comparison)
  let ids ← exprToSyntax (Calls.quoteIdentifiers n.ids)
  let slot := Syntax.mkNumLit (toString q.arg)
  let index := Syntax.mkNumLit (toString q.index)
  let left ← exprToSyntax (toExpr q.left)
  elabClosed (ns ++ `total) (← `((⟨rfl, by decide +kernel, by decide +kernel, rfl, by decide +kernel,
    ⟨rfl, by decide +kernel, List.mem_append_right _ (.tail _ (.head _)), by decide +kernel,
      ⟨by decide +kernel, List.mem_append_right _ (.tail _ (.tail _ (.head _))), $slice, $member⟩⟩,
    by decide +kernel, by decide +kernel⟩ :
    CompareField.Checked $input
      ((CompareField.inspect $fn $slot $index $left).get (by decide +kernel)) $ce $ids)))

/-- The number read by the C getter must agree with the payload of the
constructor selected by the actual source argument. -/
private def addField (spec : Name) (arity : Nat) (recording : Recording)
    (q : Projection) : TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let checked ← fieldCertificate (spec ++ `certified) recording q
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    unless ← isDefEq result (mkConst ``Bool) do throwError "expected a Boolean predicate"
    let answer := mkAppN source xs
    let arg := xs[q.arg]!
    let prove (v out : Expr) := do
      let n ← NumericFieldCall.field v q.index (mkConst ``Nat) out
      let applied ← mkAppM ``CompareField.total #[checked, n, out]
      return (n, ← Direct.agree applied)
    if let some rep ← representatives? (← inferType arg) then
      let pred ← mkLambdaFVars #[arg] answer
      let (project, calls) ← withLocalDeclD `b rep.type fun b => do
        let (n, call) ← prove b (mkApp pred (mkApp rep.pack b))
        return (← mkLambdaFVars #[b] n, ← mkLambdaFVars #[b] call)
      let all ← mkAppM ``CompareField.covers #[rep.pack, rep.onto, project, pred, arg, calls]
      mkLambdaFVars xs all
    else
      mkLambdaFVars xs (← prove arg answer).2
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled field comparison returns the Lean result of {spec}."

/-- The field may hold a tagged word or an MPZ pointer. -/
def field (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some q := projection? d | return result
  withObjectTotal spec result "comparisonFieldTotal"
    { runtime := .chosen, inputs := Direct.inputScope d.params.size [(q.arg, .naturalField)],
      output := .scalar }
    (addField spec d.params.size recording q)

end CertiLean.Tactic.Certify.Comparison
