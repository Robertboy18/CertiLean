/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.MeasureReturn
public import CertiLean.Tactic.Certify.MeasureCaller

/-!
# Source theorems for direct and projected counts

Read the measured object from the actual argument position. A checked
worker may perform the measurement after the caller drops unused arguments.
In either case the generated proof compares the source result to the
count in the full original telescope.
-/

public meta section

namespace CertiLean.Tactic.Certify.MeasureReturn

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)

/-- The parameter and successive fields that supply the measure call. -/
private structure Site where
  arg : Nat
  fields : List Nat
  measure : Name

/-- Follow a chain of projections directly into the return call.
The complete Clight signature, body and callee are checked separately. -/
private def site? (d : Decl .impure) : Option Site := do
  let path ← WordPathCall.inspect? d
  let .let call (.return out) := path.body | none
  guard (out == call.fvarId)
  let .fap name args := call.value | none
  let measure := Source.canonical name
  guard (MeasureCall.supported measure)
  let some (.fvar obj) := args.back? | none
  return ⟨← path.argument? d obj, path.indices, measure⟩

/-- Instantiate the checked body layout at the actual compiler names. -/
private def checks (outer : Name) (arity : Nat) (q : Site) (wrapper : Option NaturalCall.Forward) :
    TermElabM Expr := do
  let name := outer ++ `total
  let ns := wrapper.elim outer fun w => outer ++ `callee ++ w.worker
  let input := mkCIdent (ns ++ `input)
  let n := Syntax.mkNumLit (toString arity)
  let arg := Syntax.mkNumLit (toString q.arg)
  let fields ← exprToSyntax (toExpr q.fields)
  let k ← MeasureCall.kind q.measure
  let caller ← `(((ObjectMeasure.Returned.inspect ($input).function $arg $fields).get
    (by decide +kernel)))
  let path ← WordPathCall.ready q.fields.length
  let dst ← WordPathCall.localAt q.fields.length
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩, $path,
    ⟨True.intro, by decide +kernel, $dst,
      mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel))⟩,
    by decide +kernel, by decide +kernel⟩)
  if let some w := wrapper then
    let (root, layout, slots, ok) ← w.checks outer
    return ← elabClosed name (← `(fun {B : Type} =>
      ObjectMeasure.Returned.forward (i := $root) (j := $input) (outer := $layout)
        (s := $slots) (l := $caller) (k := $k) (B := B) $checked $ok))
  elabClosed name (← `(fun {B : Type} =>
    ObjectMeasure.Returned.total (i := $input) (l := $caller)
      (s := ⟨$n, [$arg], rfl, by decide +kernel, by decide +kernel⟩) (k := $k) (B := B) $checked))

/-- Follow source fields in compiler slot order. The last object always
supplies the input to the measure, independently of the source equation. -/
private def fieldData (x : Expr) (fields : List Nat) (measure : Name) : MetaM Expr := do
  let mut obj := x
  for i in fields do obj ← MeasureCall.projected obj i
  MeasureCall.data measure obj

/-- In a subtype the predicate can exclude constructors that lack the
selected field. Build the observation by elimination on the actual value.
A branch without a measurement must itself yield a proof of falsehood. -/
private def subtypeData (q : Site) (x dataType : Expr) : MetaM Expr := do
  let (``Subtype, #[carrier, pred]) := (← whnf (← inferType x)).getAppFnArgs
    | throwError "expected a subtype"
  let i :: rest := q.fields | throwError "expected a field"
  let type ← whnf carrier
  let .const n levels := type.getAppFn | throwError "expected an inductive carrier"
  let info ← getConstInfoInduct n
  guard (info.numIndices == 0)
  let motive ← withLocalDeclD `v type fun v => do
    mkLambdaFVars #[v] (← mkArrow (mkApp pred v) dataType)
  let raw ← mkAppM ``Subtype.val #[x]
  let cases := mkConst (mkCasesOnName n) (.succ .zero :: levels)
  let mut term := mkAppN cases (type.getAppArgs ++ #[motive, raw])
  let mut live := false
  for ctor in info.ctors do
    let mk := mkAppN (mkConst ctor levels) type.getAppArgs
    let (found, branch) ← forallTelescopeReducing (← inferType mk) fun xs _ =>
      withLocalDeclD `valid (mkApp pred (mkAppN mk xs)) fun h => do
        let args := xs.push h
        if let some contra ← observing? do
          let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
          unless (← goal.mvarId!.cases h.fvarId!).isEmpty do failure
          instantiateMVars goal
        then
          let absurd ← mkAppOptM ``False.elim #[some dataType, some contra]
          return (false, ← mkLambdaFVars args absurd)
        let pos ← NumericFieldCall.sourceField ctor i
        let some child := xs[pos]? | throwError "missing object field"
        return (true, ← mkLambdaFVars args (← fieldData child rest q.measure))
    live := live || found
    term := mkApp term branch
  unless live do throwError "no reachable constructor"
  return mkApp term (← mkAppM ``Subtype.property #[x])

/-- Split the subtype witness only when the source equation needs the
index of its proof to expose a constructor. -/
private def subtypeAgreement (applied x : Expr) : MetaM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar (← whnf (← inferType applied)).bindingDomain!
  for branch in ← goal.mvarId!.cases x.fvarId! do
    let #[_, valid] := branch.fields | throwError "expected the subtype predicate"
    for leaf in ← branch.mvarId.cases valid.fvarId! do leaf.mvarId.refl
  return mkApp applied (← instantiateMVars goal)

/-- A successful equation identifies the complete source result by
an injective natural-number view. -/
def total (spec : Name) (d : Decl .impure) (result : Certified)
    (wrapper : Option NaturalCall.Forward := none) : DecisionM Certified := do
  let some q := site? d | return result
  let (arity, arg) := wrapper.elim (d.params.size, q.arg) fun w => (w.arity, w.index)
  withObjectTotal spec result "measureReturnTotal"
      { runtime := .chosen, inputs := Direct.inputScope arity [(arg, .boxedCount)],
        output := .taggedNat } do
    let name := spec ++ `certified.total
    let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
    let lemma ← checks (spec ++ `certified) arity q wrapper
    let proof ← forallTelescopeReducing (← inferType source) fun xs type => do
      unless xs.size == arity do throwError "parameter lists differ"
      let x := xs[arg]!
      let answer := mkAppN source xs
      let (view, inj) ← Direct.resultView (mkConst ``Nat) answer
      let apply (data : Expr) := mkAppN lemma #[type, data, view, inj, answer]
      if let some data ← observing? (fieldData x q.fields q.measure) then
        return ← mkLambdaFVars xs (← NumericFieldCall.agree (apply data) x)
      let dataType := (← whnf (← inferType (mkApp lemma type))).bindingDomain!
      let data ← subtypeData q x dataType
      mkLambdaFVars xs (← subtypeAgreement (apply data) x)
    if proof.hasMVar then throwError "unresolved metavariables in {name}"
    addTheorem name (← inferType proof) proof
      s!"The compiled count returns the Lean result of {spec} on represented inputs."

end CertiLean.Tactic.Certify.MeasureReturn
