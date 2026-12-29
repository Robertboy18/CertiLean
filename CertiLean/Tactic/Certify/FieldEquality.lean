/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.EqualityCaller
public import CertiLean.Tactic.Certify.Comparison
public import CertiLean.Tactic.Certify.NumericField

/-!
# Source proofs for numerical field comparisons

Two sequences of getters supply the fields from each argument. Check the
compiler positions against the source constructor layout, the generated
comparison chain against Clight, and the result against the original
Boolean function or decision procedure.
-/

public meta section

namespace CertiLean.Tactic.Certify.EqualityCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)

/-- A projection in the optimized caller. -/
private structure Read where
  arg : FVarId
  index : Nat
  result : FVarId

/-- One corresponding pair of fields, with its own numerical encoding. -/
private structure Field where
  index : Nat
  signed : Bool

private def reads : Code .impure → List Read × Code .impure
  | code@(.let v more) =>
    match v.value with
    | .oproj j x =>
      let (fs, tail) := reads more
      (⟨x, j, v.fvarId⟩ :: fs, tail)
    | _ => ([], code)
  | code => ([], code)

/-- Only a matching pair of operand variables can suggest a column.
The independent Clight check verifies which branch returns early. -/
private def comparisons (xs ys : List Read) (code : Code .impure) : Option (List Field) := do
  let x :: left := xs | none
  let y :: right := ys | none
  guard (x.index == y.index && x.index < 255)
  let .let v rest := code | none
  let .fap target #[.fvar a, .fvar b] := v.value | none
  guard (a == x.result && b == y.result)
  let c ← NatComparison.ofSource? target
  let signed ← match c with
    | .eq => pure false
    | .intEq => pure true
    | _ => none
  let field : Field := ⟨x.index, signed⟩
  if left.isEmpty then
    let .return r := rest | none
    guard (right.isEmpty && r == v.fvarId)
    return [field]
  let .cases branch := rest | none
  guard (branch.discr == v.fvarId && branch.alts.size == 2)
  let alt ← branch.alts.find? fun arm => arm.getCode matches .let ..
  return field :: (← comparisons left right alt.getCode)

/-- The two groups must use distinct formal arguments in order. -/
private def fields? (d : Decl .impure) : Option (List Field) := do
  let #[x, y] := d.params | none
  let .code body := d.value | none
  let (fs, tail) := reads body
  let n := fs.length / 2
  guard (n > 0 && fs.length == 2 * n)
  let first := fs.take n
  let second := fs.drop n
  guard (first.all (·.arg == x.fvarId) && second.all (·.arg == y.fvarId))
  guard (first.map Read.index).Nodup
  comparisons first second tail

/-- Each test has its own destination after the two lists of projected locals. -/
private def checks (ns : Name) (recording : Recording) (fields : List Field) :
    TermElabM (Expr × Array Expr) := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let fn ← `(($input).function)
  let operations := fields.map fun f => if f.signed then NatComparison.intEq else .eq
  let (selected, helpers) ← Comparison.select ns recording operations
  let n := Syntax.mkNumLit (toString fields.length)
  let mut columns := #[]
  let mut witnesses := #[]
  for f in fields, found in selected, j in [:fields.length] do
    let target ← exprToSyntax (Calls.quote found.node.dec)
    let ids ← exprToSyntax (Calls.quoteIdentifiers found.node.ids)
    let kind ← if f.signed then `(NumericField.Kind.integer) else `(NumericField.Kind.natural)
    let slot := Syntax.mkNumLit (toString f.index)
    let pos := Syntax.mkNumLit (toString j)
    let column ← elabClosed name (← `(((FieldEquality.column $fn $n $pos $slot $kind $target $ids).get
      (by decide +kernel))))
    columns := columns.push column
    let slice ← exprToSyntax found.slice
    let member ← exprToSyntax found.node.member
    let mut localVar ← `((.head _))
    for _ in [:2 * fields.length + j] do localVar ← `((.tail _ $localVar))
    witnesses := witnesses.push (← `(⟨by decide +kernel, List.mem_append_right _ $localVar,
      $slice, $member⟩))
  let mut all ← `(True.intro)
  for proof in witnesses.reverse do all ← `(⟨$proof, $all⟩)
  let cols ← exprToSyntax (← mkListLit (mkConst ``FieldEquality.Column) columns.toList)
  let checked ← elabClosed name (← `((⟨rfl, by decide +kernel, rfl, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, FieldEquality.Layout.firstLocal _⟩,
    ⟨by decide +kernel, by decide +kernel, FieldEquality.Layout.secondLocal _⟩,
    by decide +kernel, by decide +kernel, rfl, $all, by decide +kernel, by decide +kernel⟩ :
    FieldEquality.Checked $input ((FieldEquality.inspect $fn $cols).get (by decide +kernel))
      $helpers)))
  return (checked, columns)

/-- Reduce the decision to equality of the complete source objects. For
Boolean definitions, instead unfold the actual Boolean tests. Every
nontrivial numerical view must reflect equality of the source fields. -/
private def agree (x y goal : Expr) (rule : Name) (types : Array Expr) : TermElabM Expr := do
  let a ← exprToSyntax x
  let b ← exprToSyntax y
  let eq := mkCIdent rule
  let proof ← mkFreshExprSyntheticOpaqueMVar goal
  let pending ← Lean.Elab.Tactic.run proof.mvarId! <| Lean.Elab.Tactic.withoutRecover do
    Lean.Elab.Tactic.evalTactic (← `(tactic| apply Bool.eq_iff_iff.mpr))
    Lean.Elab.Tactic.evalTactic (← `(tactic| cases ($a)))
    Lean.Elab.Tactic.evalTactic (← `(tactic| cases ($b)))
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true,
        FieldEquality.Item.same_iff, decide_eq_true_eq, $eq:term, beq_iff_eq]))
    -- Consume earlier field equalities before checking a dependent field.
    -- This changes both field types, so build the injection in this context.
    for ty in types, j in [:types.size] do
      if (← Lean.Elab.Tactic.getUnsolvedGoals).isEmpty then break
      let more := j + 1 < types.size
      if more then
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          refine (and_congr_left' ?_).trans (and_congr_right ?_)))
      Lean.Elab.Tactic.withMainContext do
        let goal ← instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)
        let (``Iff, #[lhs, rhs]) := goal.getAppFnArgs | throwError "expected a comparison"
        if ← isDefEq lhs rhs then
          Lean.Elab.Tactic.evalTactic (← `(tactic| exact Iff.rfl))
        else
          let some (_, field, _) := rhs.eq? | throwError "expected comparable fields in {goal}"
          let (_, inj) ← Direct.resultView ty field
          let inj ← exprToSyntax inj
          Lean.Elab.Tactic.evalTactic (← `(tactic| exact Function.Injective.eq_iff $inj))
      if more then
        Lean.Elab.Tactic.evalTactic (← `(tactic| intro h; try cases h))
        Lean.Elab.Tactic.evalTactic (← `(tactic| try simp only [heq_eq_eq]))
  unless pending.isEmpty do throwError "unproved comparison of projected fields"
  instantiateMVars proof

/-- Check the payload selected by each compiler field number in the
source telescope. No comparison or field identity is postulated. -/
private def add (spec : Name) (worker : Option Name) (recording : Recording) (fields : List Field) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let ns := spec ++ `certified
  let target := worker.elim ns (fun f => ns ++ `callee ++ f)
  let (checked, columns) ← checks target recording fields
  let lemma ← match worker with
    | none => mkAppM ``FieldEquality.total #[checked]
    | some _ => do
      let input := mkCIdent (ns ++ `input)
      let fn := mkCIdent (ns ++ `function)
      let valid ← exprToSyntax checked
      elabClosed name (← `(FieldEquality.forward (i := $input)
        (outer := ((DirectCall.inspect $fn).get (by decide +kernel))) $valid
        ⟨rfl, ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
          ⟨rfl, rfl⟩, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩))
  let info ← mkListLit (mkConst ``FieldEquality.Column) columns.toList
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    let #[x, y] := xs | throwError "expected two source arguments"
    let type ← whnf (← inferType x)
    unless ← isDefEq type (← inferType y) do throwError "different argument types"
    let some inductiveName := type.getAppFn.constName? | throwError "expected constructor data"
    let ind ← getConstInfoInduct inductiveName
    let [ctor] := ind.ctors | throwError "expected a single constructor"
    unless ind.numIndices == 0 do throwError "indexed constructors are unsupported"
    let mut items := #[]
    let mut types := #[]
    for field in fields, col in columns do
      let index ← NumericFieldCall.sourceField ctor field.index
      let ty := mkConst (if field.signed then ``Int else ``Nat)
      let arg := Expr.proj inductiveName index x
      let a ← Direct.payload arg ty
      let b ← Direct.payload (.proj inductiveName index y) ty
      types := types.push ty
      items := items.push (mkApp3 (mkConst ``FieldEquality.Item.mk) col a b)
    let data ← mkListLit (mkConst ``FieldEquality.Item) items.toList
    let answer := mkAppN source xs
    let (answer, rule) ← if ← isDefEq result (mkConst ``Bool) then pure (answer, spec) else do
      let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
        | throwError "expected a Boolean or decision"
      pure (mkApp2 (mkConst ``Decidable.decide) p answer, ctor ++ `injEq)
    let applied := mkApp3 lemma data (← mkEqRefl info) answer
    let eqn ← agree x y (← whnf (← inferType applied)).bindingDomain! rule types
    mkLambdaFVars xs (mkApp applied eqn)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled field comparisons return the complete Lean answer of {spec}."

/-- Recognize a forwarding call only if it preserves both argument
positions and returns the worker's sole result. -/
private def candidate? (d : Decl .impure) (recording : Recording) :
    Option (Option Name × List Field) := do
  if let some fs := fields? d then return (none, fs)
  let #[x, y] := d.params | none
  let .code (.let val (.return out)) := d.value | none
  let .fap target #[.fvar a, .fvar b] := val.value | none
  guard (out == val.fvarId && x.fvarId == a && y.fvarId == b)
  let worker ← recording.internalized.declarations.find? (·.name == target)
  return (some target, ← fields? worker)

/-- A sequence of field comparisons on two arguments. Both parents can
share arbitrary subobjects, including the same MPZ number. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some (worker, fs) := candidate? d recording | return result
  let rep := if fs.all (·.signed) then TotalRepresentation.integerField
    else if fs.any (·.signed) then .numericFields else .naturalField
  withObjectTotal spec result "fieldEqualityTotal"
    { runtime := .chosen, inputs := [rep, rep], output := .scalar }
    (add spec worker recording fs)

end CertiLean.Tactic.Certify.EqualityCall
