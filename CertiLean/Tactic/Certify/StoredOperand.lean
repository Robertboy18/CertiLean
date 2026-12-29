/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.StoredOperand
public import CertiLean.Tactic.Certify.Arithmetic.Stored
public import CertiLean.Tactic.Certify.MeasureCaller

/-!
# Certifying a signed operation with an initialized constant

Read the constant from the actual initializer certificate. The object
path, original parameter position and operand order must agree both
with the lowered function and with the source application.
-/

public meta section

namespace CertiLean.Tactic.Certify.StoredOperandCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)
open CertiLean.Tactic.Header
open WordPathCall (localAt)

private inductive Operation
  | arithmetic (kind : IntArithClight.Kind)
  | comparison (op : NatComparison)

private structure Site where
  arg : Nat
  indices : List Nat
  reverse : Bool
  operation : Operation

/-- Track each getter's input and the return value of the final call.
Allow the empty path for wrappers with unused arguments. -/
private def site? (d : Decl .impure) : Option Site := do
  let path ← WordPathCall.inspect? d
  let .let read tail := path.body | none
  let .fap _ #[] := read.value | none
  let .let call (.return out) := tail | none
  let .fap target #[.fvar x, .fvar y] := call.value | none
  guard (out == call.fvarId)
  let reverse := x == read.fvarId
  guard (reverse != (y == read.fvarId))
  let position ← path.argument? d (if reverse then y else x)
  if let some (k, _) := Calls.intArithCall? tail then
    return ⟨position, path.indices, reverse, .arithmetic k⟩
  let op ← NatComparison.ofSource? target
  let .int := op.domain | none
  return ⟨position, path.indices, reverse, .comparison op⟩

/-- Check the initializer, all actual getter calls, cell addresses,
helper bodies, return type and the order of the two arguments. -/
private def checks (ns root : Name) (recording : Recording) (q : Site) : TermElabM Expr := do
  let name := ns ++ `total
  let inline ← Direct.inlineHelpers ns
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "cannot lower the stored operand call"
  let some target := e.definitions.find? (·.declaration.name == root) | throwError "missing root"
  let .code code := target.declaration.value | throwError "expected a body"
  let mut body := code
  for _ in q.indices do
    let .let _ next := body | throwError "missing field read"
    body := next
  let some read := Once.onceRead? e.functions body | throwError "expected an initialized operand"
  let id := LP64ClightContext.sourceIdentifier target.definition.name
  let _ :: fs := Calls.reachedFunctions (Calls.dispatcherDefinitions e) id
    | throwError "missing root in the reachable call graph"
  let helpers ← exprToSyntax (toExpr fs)
  let i := mkConst (ns ++ `input)
  let input := mkCIdent (ns ++ `input)
  let arg := Syntax.mkNumLit (toString q.arg)
  let indices ← exprToSyntax (toExpr q.indices)
  let reverse ← exprToSyntax (toExpr q.reverse)
  let slot ← exprToSyntax (Once.identifierE read.cName)
  let cell ← exprToSyntax (Once.identifierE (read.cName ++ "_once"))
  let init ← exprToSyntax (Once.identifierE read.initName)
  let caller ← `(((StoredOperand.inspect ($input).function $arg $indices $reverse
    $slot $cell $init).get (by decide +kernel)))
  let site ← elabClosed name (← `(StoredOperand.Layout.site $caller))
  let (value, initialized) ← Stored.operand site read.name (mkConst (ns ++ `refines_initial_closed))
  let c ← exprToSyntax value
  let small ← exprToSyntax (← mkDecideProof (mkApp (mkConst ``Source.Model.IntSmall) value))
  let proof ← exprToSyntax initialized
  let ids ← exprToSyntax (mkApp2 (mkConst ``lp64OnceIds) (toExpr read.once) (toExpr read.onceCold))
  let some (_, defined) ← Calls.dispatcherMember? e i (LP64ClightContext.sourceIdentifier read.once)
    | throwError "missing once helper"
  let once ← exprToSyntax defined
  let path ← WordPathCall.ready q.indices.length
  let saved ← localAt q.indices.length
  let dst ← localAt (q.indices.length + 1)
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel,
    $path, by decide +kernel, $saved,
    by decide +kernel, by decide +kernel, rfl, $once, by decide +kernel,
    by decide +kernel, by decide +kernel⟩)
  match q.operation with
  | .comparison op =>
    let ([⟨node, slice⟩], _) ← Comparison.select ns recording [op]
      | throwError "expected a single comparison"
    let test ← exprToSyntax slice
    let member ← exprToSyntax node.member
    let ce ← exprToSyntax (Calls.quoteComparison op)
    let names ← exprToSyntax (Calls.quoteIdentifiers node.ids)
    elabClosed name (← `(StoredOperand.comparison (i := $input) (l := $caller)
      (ids := $ids) (fs := $helpers) (op := $ce) (names := $names) $checked rfl
      ⟨by decide +kernel, $dst, $test, $member⟩ $c $small $proof))
  | .arithmetic k =>
    let some node ← Calls.intArithNode? e i (← Calls.namesNodup i) inline k
      | throwError "missing signed arithmetic slice"
    let slice ← exprToSyntax (← if k.builds then
        mkAppM ``IntArithRun.Slice.toSliceCore #[node.slice] else pure node.slice)
    let member ← exprToSyntax node.member
    let kind ← exprToSyntax (Calls.quoteIntKind k)
    elabClosed name (← `(fun {B : Type} =>
      StoredOperand.arithmetic (i := $input) (l := $caller) (ids := $ids)
        (fs := $helpers) (k := $kind) (B := B) $checked $slice $member (by decide +kernel)
        $dst rfl $c $small $proof))

/-- Verify the source equation on the whole telescope, including any
parameters ignored by the implementation. -/
private def add (spec root : Name) (arity : Nat) (recording : Recording) (q : Site) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let lemma ← checks (spec ++ `certified) root recording q
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let arg := xs[q.arg]!
    let mut obj := arg
    for k in q.indices do obj ← MeasureCall.projected obj k
    let x ← Direct.payload obj (mkConst ``Int)
    let answer := mkAppN source xs
    let applied ← match q.operation with
      | .arithmetic _ => do
        let (view, inj) ← Direct.resultView (mkConst ``Int) answer
        pure (mkAppN lemma #[result, x, view, inj, answer])
      | .comparison _ => do
        if ← isDefEq result (mkConst ``Bool) then pure (mkApp2 lemma x answer)
        else
          let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
            | throwError "expected a Boolean or decision"
          pure (mkApp2 lemma x (mkApp2 (mkConst ``Decidable.decide) p answer))
    mkLambdaFVars xs (← NumericFieldCall.agree applied arg)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"This call returns {spec} for every represented Int, given the initialized tagged constant."

/-- Follow a checked field path to an unrestricted integer, with a second
operand supplied by a tagged once-cell initialization certificate. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  unless (← getEnv).contains (spec ++ `certified.refines_initial_closed) do return result
  let some q := site? d | return result
  let input := if q.indices.isEmpty then TotalRepresentation.storedInteger else .storedIntegerField
  let output := match q.operation with
    | .arithmetic _ => TotalRepresentation.integer
    | .comparison _ => .scalar
  withObjectTotal spec result "storedOperandTotal"
    { runtime := .chosen, inputs := Direct.inputScope d.params.size [(q.arg, input)], output }
    (add spec d.name d.params.size recording q)

end CertiLean.Tactic.Certify.StoredOperandCall
