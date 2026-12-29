/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.WordPair
public meta import CertiLean.Tactic.Certify.Route.WordPair
public import CertiLean.Tactic.Certify.PatternTests
import all CertiLean.Tactic.Certify.PatternTests
import all CertiLean.Tactic.Certify.TagCases
import all CertiLean.Tactic.Certify.SiblingTests
import all CertiLean.Tactic.Certify.ScalarPath

/-! # Decisions on unboxed fields of two constructor arguments

Check every pair of source constructors. Constant arms need only the
tag observations used for ordinary decision tables. A primitive arm
must also select two real scalar fields at the recorded byte offsets.
-/

public meta section
namespace CertiLean.Tactic.Certify.WordPairs
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

private structure Operation where
  left : Nat
  right : Nat
  name : Name
  swap : Bool

private def operation? (x y : FVarId) (body : Code .impure) : Option Operation := do
  let .let l (.let r (.let call (.return z))) := body | none
  let .sproj _ i p := l.value | none
  let .sproj _ j q := r.value | none
  let .fap name #[.fvar u, .fvar v] := call.value | none
  guard (x == p && y == q && z == call.fvarId)
  let swap := u == r.fvarId && v == l.fvarId
  guard (swap || (u == l.fvarId && v == r.fvarId))
  return ⟨i, j, name, swap⟩

/-- Align the impure byte offset with a source field, including any
extra header fields in the physical constructor. -/
private def slot (ctor : CtorLayout) (fields : Array Expr) (offset : Nat) :
    TermElabM (Expr × Expr) := do
  let some j := ctor.fieldInfo.findIdx? (fun
    | .scalar _ off _ => offset == off
    | _ => false)
    | throwError "missing source field"
  let some field := fields[j]? | throwError "missing field in constructor telescope"
  let some scalar ← LeanScalar.ofType? (← inferType field) | throwError "expected a scalar"
  let value := scalar.encode field
  let stored ← whnf (← mkAppM ``CertiLean.Runtime.Scalar.storedBytesLE? #[value])
  let (``Option.some, #[_, bytes]) := stored.getAppFnArgs | throwError "unknown byte width"
  let c := ctor.ctorInfo
  let layout := mkApp4 (mkConst ``CertiLean.Simulation.Concrete.Heap.ConstructorLayout.mk)
    (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
  return (mkApp4 (mkConst ``WordPair.Slot.mk) layout (mkRawNatLit offset) value bytes, field)

private def frame (input ctx x y a b : Expr) : MetaM Expr := do
  let ctor := mkAppN (mkConst ``WordPair.Frame.mk) #[input, ctx, x, y, a, b]
  forallTelescope (← inferType ctor) fun fields _ => do
    let proofs ← fields.mapM fun field => do
      let goal ← inferType field
      if let (``WordPair.Slot.Ready, #[s]) := goal.getAppFnArgs then
        return ← checkedRecord (mkApp (mkConst ``WordPair.Slot.Ready.mk) s)
          (·.isAppOf ``CtorReady)
      dischargeChecks goal
    return mkAppN ctor proofs

private def fact (layout : CtorLayout) : Expr :=
  mkApp (mkConst ``EndToEnd.Pattern.Fact.root)
    (mkApp (mkConst ``ProjectTest.Path.last) (SiblingTests.infoExpr layout.ctorInfo))

private def resultEquation (result encoded x y : Expr) (ctor : Name) :
    TermElabM (Expr × Expr) := do
  let (``Decidable, #[q]) := (← whnf (← inferType result)).getAppFnArgs
    | return (encoded, ← mkEqRefl encoded)
  let p ← mkEq x y
  let dec ← synthInstance (mkApp (mkConst ``Decidable) p)
  let inj := mkCIdent (ctor ++ `injEq)
  let eqv ← Term.withoutErrToSorry <| Term.elabTermAndSynthesize (← `(by
    simp only [$inj:term])) (mkApp2 (mkConst ``Iff) p q)
  let proof := mkApp5 (mkConst ``WordPair.agree) p q dec result eqv
  let some (_, output, _) := (← inferType proof).eq? | throwError "expected an output equation"
  return (output, proof)

private def generate (signature : ScalarPath.CheckSignature) (spec : Name) (d : Decl .impure)
    (outer inner : Cases .impure) : TermElabM Expr := do
  let ns := spec ++ `certified
  let id := mkCIdent (ns ++ `input)
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let inline := mkConst (ns ++ `inline_closure)
  let runs := mkConst (ns ++ `refines)
  let (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines,
      #[_, _, _, _, ctx, _, _, _, _, _]) := (← inferType runs).getAppFnArgs
    | throwError "expected a shaped scalar refinement"
  let (mode, evidence) ← PatternTests.evidence input inline runs
  let x ← elabClosed (ns ++ `total) (← `(($id).declaration.params[0]!))
  let y ← elabClosed (ns ++ `total) (← `(($id).declaration.params[1]!))
  let sourceX ← mkAppM ``Param.fvarId #[x]
  let sourceY ← mkAppM ``Param.fvarId #[y]
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let code := mkConst (ns ++ `code)
  let fuel := mkRawNatLit ((Code.cases outer).size + 1)
  let .forallE _ dom rest _ ← whnf (← inferType f) | throwError "expected two arguments"
  SiblingTests.constructors dom fun left a head => do
    let layout ← TagCases.layout outer left a
    let some first := selectAlt? a outer.alts.toList | throwError "missing first arm"
    forallTelescope (← inferType head) fun xs _ => do
      let u := mkAppN head xs
      let .forallE _ other _ _ ← whnf (rest.instantiate1 u) | throwError "missing second argument"
      mkLambdaFVars xs (← SiblingTests.constructors other fun right b next => do
        let second := match first with | .cases c => c | _ => inner
        let shape ← TagCases.layout second right b
        let some branch := (match first with
          | .cases c => selectAlt? b c.alts.toList
          | _ => some first) | throwError "missing second arm"
        forallTelescope (← inferType next) fun ys _ => do
          let args := #[u, mkAppN next ys]
          let (_, sig) ← signature ns d.params args
          let result := mkAppN f args
          let type ← inferType result
          let scalar ← ScalarPath.resultScalar type
          let enc ← withLocalDeclD `r type fun r => mkLambdaFVars #[r] (scalar.encode r)
          let encoded := scalar.encode result
          let some op := operation? outer.discr inner.discr branch | do
            let fs ← mkListLit (mkConst ``EndToEnd.Pattern.Fact) [fact layout, fact shape]
            let valid ← checkedRecord (mkApp2 (mkConst ``EndToEnd.Pattern.Frame.mk) input fs)
            let locals := mkApp2 (mkConst ``EndToEnd.Pattern.locals) input fs
            let goal := mkApp4 (mkConst ``EndToEnd.Pattern.check) encoded fuel locals code
            let proof ← dischargeChecks goal (fun g =>
              g.isAppOf ``EndToEnd.Pattern.check || g.isAppOf ``EndToEnd.Pattern.typed)
            return ← mkLambdaFVars ys (mkAppN (mkConst ``EndToEnd.Pattern.total)
              #[input, graph, mode, evidence, fs, valid, sig, ← mkEqRefl (mkConst ``Bool.true),
                type, enc, ← scalar.injective, result, fuel, proof])
          let (sx, v) ← slot layout xs op.left
          let (sy, w) ← slot shape ys op.right
          let valid ← frame input ctx x y sx sy
          let (output, eq) ← resultEquation result encoded v w left
          let name := toExpr op.name
          let swap := toExpr op.swap
          let endpoint := mkApp5 (mkConst ``WordPair.branch?) sourceX sourceY sx sy code
          let body := mkApp3 (mkConst ``Option.get [.zero]) (← inferType code) endpoint
            (← mkEqRefl (mkConst ``Bool.true))
          let sel ← mkEqRefl (← mkAppM ``Option.some #[body])
          let goal := mkAppN (mkConst ``WordPair.access) #[sourceX, sourceY, sx, sy, name, swap, body]
          let ok ← dischargeChecks goal (·.isAppOf ``WordPair.access)
          let row ← mkEqRefl (← mkAppM ``Option.some #[mkApp (mkConst ``Runtime.Value.scalar) output])
          mkLambdaFVars ys (mkAppN (mkConst ``WordPair.total)
            #[input, graph, ctx, inline, runs, x, y, sx, sy, valid, sig, type, enc,
              ← scalar.injective, result, output, eq, name, swap, body, sel, ok, row]))

/-- A pair of selections, at least one of which compares unboxed fields. -/
def total (signature : ScalarPath.CheckSignature) (spec : Name) (d : Decl .impure)
    (result : Certified) : DecisionM Certified := do
  if result.total?.isSome || result.fragment != "shaped" then return result
  let #[p, q] := d.params | return result
  let .code (.cases outer) := d.value | return result
  unless outer.discr == p.fvarId && d.params.all (fun r =>
      EmitC.Direct.isObjectType r.type && !r.type.isVoid) do return result
  let some inner := outer.alts.findSome? (fun arm => do
    let .cases c := arm.getCode | none
    guard (c.discr == q.fvarId &&
      c.alts.any (fun a => (operation? outer.discr c.discr a.getCode).isSome))
    return c) | return result
  withObjectTotal spec result "wordPairTotal"
      { runtime := .headerDispatcher, inputs := [.shapedTests, .shapedTests], output := .scalar } do
    let proof ← generate signature spec d outer inner
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The selected tags and scalar fields determine the source result of {spec}."

end CertiLean.Tactic.Certify.WordPairs
