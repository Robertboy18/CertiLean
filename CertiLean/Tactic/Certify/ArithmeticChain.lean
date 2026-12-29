/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticPairSource
public import CertiLean.Tactic.Certify.NaturalOperation
public import CertiLean.Tactic.Certify.WordPath

/-!
# Two arithmetic headers and a release

Check the input positions, the order of both calls, the exact
decrement and each operation's actual header slice. Every source
side condition is discharged inside the original telescope.
-/

public meta section

namespace CertiLean.Tactic.Certify.ArithmeticChainCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open CertiLean.Tactic.Header

private inductive Pair
  | nat (first second : NatArithClight.Kind)
  | int (first second : IntArithClight.Kind)

private structure CallsAt where
  positions : Array Nat
  reverse : Bool
  ops : Pair
  single : Bool
  useLeft : Bool

/-- Fit two calls and a release. Record a repeated operand once, and
only when the very same impure variable is reused in the second call. -/
private def calls? (d : Decl .impure) : Option CallsAt := do
  let .code code := d.value | none
  let .let first tail := code | none
  let .let second (.dec gone 1 true _ none (.return out)) := tail | none
  guard (gone == first.fvarId && out == second.fvarId)
  let .fap _ args := first.value | none
  let .fap _ #[.fvar u, .fvar v] := second.value | none
  let reverse := v == first.fvarId
  guard (reverse != (u == first.fvarId))
  let z := if reverse then u else v
  let (positions, single, useLeft) ← match args with
    | #[x] => pure (← Direct.parameterSlots? d #[x, .fvar z], true, false)
    | #[.fvar x, .fvar y] =>
      let used := if x == z || y == z then args else args.push (.fvar z)
      pure (← Direct.parameterSlots? d used, false, x == z)
    | _ => none
  if let some (k, _) := Calls.natArithCall? code then
    let (h, _) ← Calls.natArithCall? tail
    guard (!single && Inline.NatArith.unrestricted k && Inline.NatArith.unrestricted h)
    return ⟨positions, reverse, .nat k h, single, useLeft⟩
  let (k, _) ← Calls.intArithCall? code
  let (h, _) ← Calls.intArithCall? tail
  guard (k.builds && h.builds)
  return ⟨positions, reverse, .int k h, single, useLeft⟩

/-- Select the core signed header slice. Each caller separately checks
whether its operation must build a result or may retain an operand. -/
def selectSigned (ns : Name) (recording : Recording) (k : IntArithClight.Kind) :
    TermElabM (Term × Term × Term × Term) := do
  let inline ← Direct.inlineHelpers ns
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "could not lower the arithmetic calls"
  let i := mkConst (ns ++ `input)
  let input := mkCIdent (ns ++ `input)
  let nd ← elabClosed (ns ++ `total) (← `(($input).programCertificate.definitionNamesNodup))
  let some node ← Calls.intArithNode? e i nd inline k
    | throwError "missing signed arithmetic slice"
  let slice ← exprToSyntax (← if k.builds then
    mkAppM ``IntArithRun.Slice.toSliceCore #[node.slice] else pure node.slice)
  let unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  let ids := (Inline.IntArith.code k).internal.filter fun id => inline || id != unbox
  return (← exprToSyntax (Calls.quoteIntKind k), ← exprToSyntax (Calls.quote ids),
    slice, ← exprToSyntax node.member)

/-- The inspected layout and both header witnesses are checked against
the same Clight program. -/
private def checks (ns : Name) (recording : Recording) (arity : Nat) (q : CallsAt) :
    TermElabM Expr := do
  let input := mkCIdent (ns ++ `input)
  let arity := Syntax.mkNumLit (toString arity)
  let positions ← exprToSyntax (Calls.quote q.positions.toList)
  let count := Syntax.mkNumLit (toString q.positions.size)
  let slots ← `((⟨$arity, $positions, rfl, by decide +kernel, by decide +kernel⟩ :
    DirectCall.Slots $count))
  let reverse ← exprToSyntax (toExpr q.reverse)
  let ((k, fs, one, m), (h, gs, two, n)) ← match q.ops with
    | .nat k h => pure (← NaturalCall.select ns recording k, ← NaturalCall.select ns recording h)
    | .int k h => pure (← selectSigned ns recording k, ← selectSigned ns recording h)
  let first ← WordPathCall.localAt 0
  let second ← WordPathCall.localAt 1
  let release ← `(⟨($input).programCertificate.definitionNamesNodup,
    mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel)), by decide +kernel⟩)
  let site₁ ← `(⟨$m, by decide +kernel, $first⟩)
  let site₂ ← `(⟨$n, by decide +kernel, $second⟩)
  let name := ns ++ `total
  if q.positions.size == 2 then
    let single ← exprToSyntax (toExpr q.single)
    let left ← exprToSyntax (toExpr q.useLeft)
    let caller ← `(((ArithmeticChain.Pair.inspect ($input).function $single $reverse).get
      (by decide +kernel)))
    let ok ← `(⟨rfl, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩, $site₁,
      ⟨$site₂, by decide +kernel, $release, rfl⟩, by decide +kernel, rfl,
      by decide +kernel, by decide +kernel⟩)
    match q.ops with
    | .nat .. =>
      return ← elabClosed name (← `(fun {B : Type} =>
        ArithmeticChain.Pair.natural (i := $input) (l := $caller) (s := $slots)
          (useLeft := $left) (k := $k) (h := $h) (fs := $fs ++ $gs) (B := B)
          $ok $one $two rfl rfl))
    | .int .. =>
      return ← elabClosed name (← `(fun {B : Type} =>
        ArithmeticChain.Pair.signed (i := $input) (l := $caller) (s := $slots)
          (single := $single) (useLeft := $left) (k := $k) (h := $h) (fs := $fs ++ $gs)
          (B := B) $ok $one $two rfl rfl rfl rfl))
  let caller ← `(((ArithmeticChain.inspect ($input).function $reverse).get (by decide +kernel)))
  let ok ← `(⟨rfl, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩, $site₁, $site₂,
    by decide +kernel, by decide +kernel, $release, by decide +kernel, by decide +kernel⟩)
  match q.ops with
  | .nat .. =>
    elabClosed name (← `(fun {B : Type} =>
      ArithmeticChain.natural (i := $input) (l := $caller) (s := $slots)
        (k := $k) (h := $h) (fs := $fs ++ $gs) (B := B) $ok $one $two rfl rfl))
  | .int .. =>
    elabClosed name (← `(fun {B : Type} =>
      ArithmeticChain.signed (i := $input) (l := $caller) (s := $slots)
        (k := $k) (h := $h) (fs := $fs ++ $gs) (B := B) $ok $one $two rfl rfl rfl rfl))

/-- A finite parameter witnesses that its modulus is nonzero. Other
denominators must have a proof from the actual source context as well. -/
def dischargeFresh (applied : Expr) : TermElabM Expr := do
  let goal := (← whnf (← inferType applied)).bindingDomain!
  if ← isDefEq goal (mkConst ``True) then return mkApp applied (mkConst ``True.intro)
  for d in ← getLCtx do
    if d.type.isAppOf ``Fin then
      let nz ← mkAppM ``Nat.ne_of_gt #[← mkAppM ``Fin.pos #[d.toExpr]]
      if ← isDefEq (← inferType nz) goal then return mkApp applied nz
  let nz ← Comparison.proveEquation goal (← `(tactic| first | assumption | exact Nat.succ_ne_zero _ | decide))
  return mkApp applied nz

private def add (spec : Name) (arity : Nat) (recording : Recording) (q : CallsAt) :
    TermElabM KernelCost := do
  let lemma ← checks (spec ++ `certified) recording arity q
  let type := mkConst (match q.ops with | .nat .. => ``Nat | .int .. => ``Int)
  Direct.add spec arity q.positions type fun fields result => do
    let (view, inj) ← Direct.resultView type result
    let proof := mkAppN lemma (#[← inferType result] ++ fields ++ #[view, inj, result])
    match q.ops with
    | .nat .. => Direct.agree (← dischargeFresh (← dischargeFresh proof))
    | .int .. => Direct.agree proof

/-- Only accepted when all proof obligations can be discharged without
restricting the original source telescope. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some q := calls? d | return result
  let output : TotalRepresentation := match q.ops with
    | .nat .. => .natural
    | .int .. => .integer
  let inputs := Direct.inputScope d.params.size (q.positions.toList.map (·, output))
  withObjectTotal spec result "arithmeticChainTotal"
    { runtime := .chosenDigits, inputs, output } (add spec d.params.size recording q)

end CertiLean.Tactic.Certify.ArithmeticChainCall
