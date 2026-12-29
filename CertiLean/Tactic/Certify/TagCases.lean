/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.TagRun
public import CertiLean.Tactic.Certify.ScalarPath
import all CertiLean.Tactic.Certify.ScalarPath

/-! # Reconstruct nested constructor tests

A decision tree need only inspect some fields of some constructors.
Split the selected field inside the constructor telescope, leaving
later arguments, including proofs about that field, in its branch.
-/

public meta section
namespace CertiLean.Tactic.Certify.TagCases
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

/-- Restrict the attempt to nested tag tests and literal returns. -/
private partial def candidate (x : FVarId) (c : Cases .impure) : Bool :=
  c.discr == x && c.alts.all fun alt =>
    match alt.getCode with
    | .let l (.return y) => y == l.fvarId && (l.value matches .lit _)
    | .let l (.cases next) => (l.value matches .oproj ..) && candidate l.fvarId next
    | _ => false

/-- Prefer the emitted metadata, including for constructors covered by
the default branch. Check the suffix against the source field table. -/
private def layout (c : Cases .impure) (ctor : Name) (tag : Nat) : MetaM CtorLayout := do
  let actual := c.alts.findSome? fun alt => match alt with
    | .ctorAlt info _ _ => if info.cidx == tag then some info else none
    | _ => none
  if actual.isNone && (← getEnv).contains (ctor ++ `_impl) then
    return ← ScalarPath.fieldLayout ctor (some (← getCtorLayout (ctor ++ `_impl)).ctorInfo)
  ScalarPath.fieldLayout ctor actual

/-- Each trace corresponds to a complete source constructor pattern.
Its continuation is applied to the actual argument and that trace.
Return, literal and call leaves pass the whole constructor. The continuation
checks the selected result, including any global named by a call. -/
def alternatives (dom : Expr) (c : Cases .impure) (leaf : Expr → Expr)
    (descend : Expr → Nat → Expr → Code .impure →
      (Expr → Expr → TermElabM Expr) → TermElabM Expr)
    (k : Expr → Expr → TermElabM Expr)
    (stored? : Option (Expr → Nat → Expr → (Expr → Expr → TermElabM Expr) → TermElabM Expr) :=
      none) : TermElabM Expr := do
  let t ← whnf dom
  let .const n levels := t.getAppFn | throwError "expected an inductive type"
  let ty ← getConstInfoInduct n
  unless ty.numIndices == 0 && !ty.isUnsafe do throwError "expected an unindexed type"
  let mut all? := none
  for ctor in ty.ctors.reverse do
    let head := mkAppN (mkConst ctor levels) t.getAppArgs
    let tag := (← getConstInfoCtor ctor).cidx
    let data ← layout c ctor tag
    let ci := data.ctorInfo
    let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr ci.name)
      (mkRawNatLit ci.cidx) (mkRawNatLit ci.size) (mkRawNatLit ci.usize) (mkRawNatLit ci.ssize)
    let some body := selectAlt? tag c.alts.toList | throwError "missing arm"
    let focus (pick : CtorFieldInfo → Bool)
        (split : Expr → (Expr → Expr → TermElabM Expr) → TermElabM Expr) : TermElabM Expr := do
      let some j := data.fieldInfo.findIdx? pick | throwError "missing source field"
      forallBoundedTelescope (← inferType head) (some j) fun before tail => do
        let .forallE _ inner _ _ := tail | throwError "missing constructor field"
        mkLambdaFVars before (← split inner fun field trail => do
          let partialApp := mkApp (mkAppN head before) field
          forallTelescope (← inferType partialApp) fun after _ => do
            mkLambdaFVars after (← k (mkAppN partialApp after) trail))
    let whole : TermElabM Expr := do
      forallTelescope (← inferType head) fun fields _ => do
        mkLambdaFVars fields (← k (mkAppN head fields) (leaf info))
    let arm ← match body with
      | .return _ => whole
      | .let l next =>
        match l.value with
        | .lit _ | .fap _ _ => whole
        | .oproj slot _ =>
          focus (fun field => match field with
            | .object i _ => slot == i
            | _ => false) (fun inner => descend info slot inner next)
        | .sproj _ off _ => do
          let some stored := stored? | throwError "unexpected byte load"
          focus (fun field => match field with
            | .scalar 1 i _ => off == i
            | _ => false) (stored info off)
        | _ => throwError "expected a projection or a leaf"
      | _ => throwError "expected a result or a nested test"
    all? ← match all? with
      | none => pure (some arm)
      | some rest => some <$> mkAppM ``And.intro #[arm, rest]
  let some result := all? | throwError "empty inductive type"
  return result

private partial def patterns (dom : Expr) (c : Cases .impure)
    (k : Expr → Expr → TermElabM Expr) : TermElabM Expr :=
  alternatives dom c (mkApp (mkConst ``TagImage.Path.last)) (fun info slot inner next done => do
    let .cases child := next | throwError "expected another switch"
    patterns inner child fun field path =>
      done field (mkApp3 (mkConst ``TagImage.Path.child) info (mkRawNatLit slot) path)) k

private def generate (spec : Name) (c : Cases .impure) : TermElabM Expr := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let id := mkCIdent (ns ++ `input)
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let runs := mkConst (ns ++ `refines)
  let (``CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesEntryRefines,
      #[_, _, _, p, members, _, _, cost]) := (← inferType runs).getAppFnArgs
    | throwError "expected the covered entry theorem"
  let room ← mkDecideProof (← mkAppM ``LT.lt #[
    ← mkAppM ``Nat.add #[mkRawNatLit 1, ← mkAppM ``Nat.add #[mkRawNatLit 0, cost]],
    mkRawNatLit (2^31)])
  let member ← elabClosed name
    (← `(show ($id).declaration ∈ [($id).declaration] from List.mem_cons_self))
  let body ← mkEqRefl (← mkAppM ``DeclValue.code #[mkConst (ns ++ `code)])
  let lit ← mkEqRefl (mkApp (mkConst ``CertiLean.Runtime.LiteralEvaluation)
    (mkConst ``RuntimeLimits.lean64))
  let param ← elabClosed name (← `(($id).declaration.params[0]!))
  let params ← mkEqRefl (← mkListLit (← inferType param) [param])
  let source ← mkEqRefl (← mkAppM ``CertiLean.EmitC.Direct.ofImpureType
    #[← mkAppM ``Param.type #[param]])
  let target ← mkEqRefl (← elabClosed name
    (← `([CertiLean.EmitC.InitializationHeaderClight.objectPointerType
      CertiLean.EmitC.LP64ClightContext.context])))
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let .forallE _ dom b _ ← inferType f | throwError "missing object parameter"
  let yes ← mkEqRefl (mkConst ``Bool.true)
  patterns dom c fun x path => do
    let type := b.instantiate1 x
    let scalar ← ScalarPath.resultScalar type
    let enc ← withLocalDeclD `r type fun r => mkLambdaFVars #[r] (scalar.encode r)
    let result := mkApp f x
    let value ← mkEqRefl (← mkAppM ``Option.some #[scalar.encode result])
    return mkAppN (mkConst ``TagImage.total)
      #[input, graph, mkConst (ns ++ `inline_closure), p, members, cost, runs, room, member,
        body, lit, param, params, source, target, type, enc, ← scalar.injective,
        result, path, yes, yes, value]

/-- Source-to-C correctness of unary nested matches on covered images. -/
def total (spec : Name) (d : Decl .impure) (result : Certified) : DecisionM Certified := do
  if result.total?.isSome || result.fragment != "covered" then return result
  let #[param] := d.params | return result
  let .code (.cases c) := d.value | return result
  unless candidate param.fvarId c do return result
  withObjectTotal spec result "tagImageTotal"
    { runtime := .headerDispatcher, inputs := [.tagImage], output := .scalar } do
    let proof ← generate spec c
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The constructor matches terminate with the scalar result of {spec}."

end CertiLean.Tactic.Certify.TagCases
