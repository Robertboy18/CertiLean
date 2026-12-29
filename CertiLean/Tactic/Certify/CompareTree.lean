/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareTree
public import CertiLean.Tactic.Certify.Comparison

/-!
# Source results of natural decision trees

The first test suggests a comparison. Checking the complete caller rules
out different tests or operands elsewhere in the tree. A separate equation
compares the emitted leaves with the original definition's result bytes.
-/

public meta section

namespace CertiLean.Tactic.Certify.Comparison

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)

/-- Check the actual caller and its numerical wrapper in one program. -/
private def treeCertificate (ns : Name) (recording : Recording) (c : NatComparison) :
    TermElabM Expr := do
  let ([⟨n, proof⟩], _) ← select ns recording [c] | throwError "expected one comparison"
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let slice ← exprToSyntax proof
  let member ← exprToSyntax n.member
  let ce ← exprToSyntax (Calls.quoteComparison c)
  let ids ← exprToSyntax (Calls.quoteIdentifiers n.ids)
  elabClosed (ns ++ `total) (← `((⟨rfl, by decide +kernel,
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, $slice, $member⟩,
    by decide +kernel, by decide +kernel⟩ :
    CompareTree.Checked $input ((CompareTree.inspect $fn).get (by decide +kernel)) $ce $ids)))

/-- Push the byte encoding through the source conditionals. Only these two
functions distribute over a conditional, so nested tests retain their order. -/
private def treeAgreement (spec type : Name) (goal : Expr) : TermElabM Expr := do
  let f := mkCIdent spec
  let index := mkCIdent (type.str "ctorIdx")
  Term.withoutErrToSorry <| Term.elabTermAndSynthesize (← `(by
    simp only [$f:term, Bool.apply_cond $index, Bool.apply_cond Nat.toUInt8]
    rfl)) goal

/-- The source type supplies the inverse check for the result bytes.
The caller supplies the literal thresholds, branches and return values. -/
private def addTree (spec : Name) (recording : Recording) (c : NatComparison) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    let #[x] := xs | throwError "expected one source operand"
    let some e@(.enum type _) ← LeanScalar.ofType? result
      | throwError "expected a byte enumeration"
    let n ← Direct.payload x (mkConst ``Nat)
    let index ← withLocalDeclD `y result fun y => mkLambdaFVars #[y] (enumByte type y)
    let checked ← treeCertificate (spec ++ `certified) recording c
    let lemma ← mkAppM ``CompareTree.total #[checked, n, index, ← e.injective, mkApp source x]
    let eqn ← treeAgreement spec type (← whnf (← inferType lemma)).bindingDomain!
    mkLambdaFVars xs (mkApp lemma eqn)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The checked natural-number comparisons return the Lean result of {spec}."

/-- A literal followed by a comparison and a branch can begin a tree. -/
def tree (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let .code (.let lit (.let test (.cases _))) := d.value | return result
  unless d.params.size == 1 do return result
  let .lit (.nat _) := lit.value | return result
  let .fap target #[.fvar x, .fvar y] := test.value | return result
  unless d.params[0]!.fvarId == x && y == lit.fvarId do return result
  let some c := NatComparison.ofSource? target | return result
  let .nat := c.domain | return result
  withObjectTotal spec result "comparisonTreeTotal"
    { runtime := .chosen, inputs := [.natural], output := .scalar }
    (addTree spec recording c)

end CertiLean.Tactic.Certify.Comparison
