/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ShapedTest
public import CertiLean.Tactic.Certify.TagCases
public import CertiLean.Tactic.Certify.FieldSwitch
import all CertiLean.Tactic.Certify.ScalarPath

/-! # Reconstruct tests of optional and boxed fields

Follow the checked worker through any projection prefix, specializing
its source telescope at each switch. Enumerations stored in object
slots are immediate values. A byte in the scalar area is read at
its exact offset. A worker must occur in the actual module of the
certified wrapper.
-/

public meta section
namespace CertiLean.Tactic.Certify.Projected
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

private def answers (c : Cases .impure) : Bool :=
  c.alts.all fun alt => match alt.getCode with
    | .return _ => true
    | .let l (.return _) => (l.value matches .lit _)
    | _ => false

/-- A fast filter before building any source patterns. -/
private partial def candidate : Code .impure → Bool
  | .let l tail =>
    match l.value with
    | .oproj .. => candidate tail
    | .unbox .. | .sproj .. => match tail with
      | .return .. => true
      | .cases c => answers c
      | _ => false
    | _ => false
  | .cases c => c.alts.all fun alt => match alt.getCode with
    | .let l tail => match l.value with
      | .lit _ => (tail matches .return _)
      | .oproj .. | .sproj .. => candidate alt.getCode
      | _ => false
    | _ => false
  | _ => false

private partial def loadsByte : Code .impure → Bool
  | .let l tail => (l.value matches .sproj ..) || loadsByte tail
  | .cases c => c.alts.any fun alt => loadsByte alt.getCode
  | _ => false

private def project (tested : Bool) (info : Expr) (slot : Nat) (tail : Expr) : Expr :=
  mkApp4 (mkConst ``ProjectTest.Path.project) (toExpr tested) info (mkRawNatLit slot) tail

private def stored (tested : Bool) (info : Expr) (off : Nat) (b : Expr) : Expr :=
  mkApp4 (mkConst ``ProjectTest.Path.stored) (toExpr tested) info (mkRawNatLit off) b

/-- Enumerate a byte-valued source field in its original telescope. -/
private def enumPatterns (dom : Expr) (make : Expr → Expr)
    (k : Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let t ← whnf dom
  let .const n levels := t.getAppFn | throwError "expected an enumeration"
  let ty ← getConstInfoInduct n
  unless ty.numIndices == 0 && !ty.isUnsafe && ty.ctors.length ≤ 256 do
    throwError "expected a byte enumeration"
  let mut all? := none
  for name in ty.ctors.reverse do
    let ctor ← getConstInfoCtor name
    unless ctor.numFields == 0 do throwError "expected a nullary constructor"
    let x := mkAppN (mkConst name levels) t.getAppArgs
    let leaf ← k x (make (toExpr ctor.cidx.toUInt8))
    all? ← match all? with
      | none => pure (some leaf)
      | some rest => some <$> mkAppM ``And.intro #[leaf, rest]
  let some proof := all? | throwError "empty enumeration"
  return proof

private partial def patterns (dom : Expr) (code : Code .impure)
    (k : Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  match code with
  | .cases c =>
    TagCases.alternatives dom c (mkApp (mkConst ``ProjectTest.Path.last))
      (fun info slot inner next done =>
        patterns inner next fun field path => done field (project true info slot path)) k
      (some fun info off inner => enumPatterns inner (stored true info off))
  | .let l tail =>
    match l.value with
    | .oproj slot _ =>
      let choose : CtorFieldInfo → Bool
        | .object i _ => i == slot
        | _ => false
      ScalarPath.withField dom choose (fun c inner done => do
        let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name)
          (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
        patterns inner tail fun x path => done x (project false info slot path)) k
    | .sproj _ off _ =>
      let choose : CtorFieldInfo → Bool
        | .scalar 1 i _ => i == off
        | _ => false
      ScalarPath.withField dom choose (fun c inner done => do
        let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name)
          (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
        enumPatterns inner (stored false info off) done) k
    | .unbox _ => enumPatterns dom (mkApp (mkConst ``ProjectTest.Path.byte)) k
    | _ => throwError "expected a projection"
  | _ => throwError "expected a local test"

/-- Recover membership in the actual closed declaration list. -/
private partial def member (worker members : Expr) : MetaM Expr := do
  let (``List.cons, #[type, head, rest]) := (← whnf members).getAppFnArgs
    | throwError "worker is absent from the module"
  if ← isDefEq head worker then
    return mkApp3 (mkConst ``List.mem_cons_self [.zero]) type worker rest
  mkAppM ``List.mem_cons_of_mem #[head, ← member worker rest]

private def entry (ns : Name) (worker : Option Name) (members path scalar x : Expr) :
    TermElabM Expr := do
  let code := mkConst (ns ++ `code)
  let check (site body : Expr) := do
    let goal ← mkAppM ``ProjectTest.check #[scalar, path, site, body]
    dischargeChecks goal fun t => t.isAppOf ``ProjectTest.check || t.isAppOf ``ProjectTest.answer ||
      t.isAppOf ``ProjectTest.load || t.isAppOf ``ProjectTest.byteArm
  let args := #[members, path, scalar, x, code]
  let some name := worker
    | return mkAppN (mkConst ``ProjectTest.Entry.direct) (args.push (← check x code))
  let input := ns ++ `callee ++ name ++ `input
  let id := mkCIdent input
  let d := mkApp (mkConst ``Closing.Input.declaration) (mkConst input)
  let body := mkApp (mkConst ``Closing.Input.code) (mkConst input)
  let param ← elabClosed (ns ++ `total) (← `(($id).declaration.params[0]!))
  let params ← mkEqRefl (← mkListLit (← inferType param) [param])
  let definition ← mkEqRefl (← mkAppM ``DeclValue.code #[body])
  let forward ← mkAppM ``ProjectTest.forwards #[toExpr name, x, code]
  let link ← dischargeChecks forward fun e => e.isAppOf ``ProjectTest.forwards
  return mkAppN (mkConst ``ProjectTest.Entry.forward) (args ++ #[d, param, body,
    ← member d members, params, definition, link,
    ← check (← mkAppM ``Param.fvarId #[param]) body])

open CertiLean.CompCert.V318.Concrete.Runtime in
private def asScalar (input inline claim : Expr) : TermElabM Expr := do
  match (← inferType claim).getAppFnArgs with
  | (``ShapedCallRefines, #[_, _, _, _, ctx, _, _, _]) =>
    return mkApp4 (mkConst ``Field.withScalars) input ctx inline claim
  | (``ShapedModuleCallRefines, #[_, _, _, _, ctx, members, _, _, _]) =>
    return mkApp5 (mkConst ``ProjectTest.withModule) input ctx inline members claim
  | (``FieldShapedCallRefines, #[_, _, _, _, ctx, fields, _, _, _]) =>
    return mkApp5 (mkConst ``ProjectTest.withFields) input ctx fields inline claim
  | _ => return claim

private def generate (signature : ScalarPath.CheckSignature) (spec : Name) (d : Decl .impure)
    (worker : Option Name) (code : Code .impure) : TermElabM Expr := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let id := mkCIdent (ns ++ `input)
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let claim := mkConst (ns ++ `refines)
  let inline := mkConst (ns ++ `inline_closure)
  let preceding ← elabClosed name (← `(($id).declaration.params.toList.dropLast))
  let last ← elabClosed name (← `(($id).declaration.params.back!))
  let x ← mkAppM ``Param.fvarId #[last]
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  forallBoundedTelescope (← inferType f) (some (d.params.size - 1)) fun before type => do
    let .forallE _ dom b _ := type | throwError "missing source argument"
    let (mask, sig) ← signature ns d.params before
    let slots ← mkAppM ``List.dropLast #[mask]
    let params ← elabClosed name (← `(($id).declaration.params.toList))
    let (members, theoremApp) ← match (← inferType claim).getAppFnArgs with
      | (``HeaderRouteModuleCallRefines, #[config, _, members, _, _, _, _, small, _]) => do
        let need := mkApp
          (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.RouteConfig.toRouteNeeds) config
        let frame := mkAppN (mkConst ``ProjectTest.Frame.mk)
          #[input, preceding, last, slots, ← mkEqRefl params, ← mkEqRefl (mkRawNatLit before.size), sig]
        pure (members, mkAppN (mkConst ``ProjectTest.total)
          #[input, graph, need, members, small, claim, preceding, last, slots, frame])
      | _ => do
        let runs ← asScalar input inline claim
        let (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines,
            #[_, _, _, _, ctx, fields, members, _, _, _]) := (← inferType runs).getAppFnArgs
          | throwError "expected a shaped refinement"
        let idle ← mkAppM ``Field.Ignored #[ctx, fields, preceding]
        let frame := mkAppN (mkConst ``Field.Frame.mk)
          #[input, ctx, fields, preceding, last, slots, ← mkEqRefl params,
            ← mkEqRefl (mkRawNatLit before.size), ← mkEqRefl (mkConst ``Bool.false),
            sig, ← dischargeChecks idle (·.isAppOf ``Field.Ignored)]
        pure (members, mkAppN (mkConst ``ProjectTest.shapedTotal)
          #[input, graph, ctx, fields, inline, members, runs, preceding, last, slots, frame])
    mkLambdaFVars before (← patterns dom code fun v path => do
      let type := b.instantiate1 v
      let scalar ← ScalarPath.resultScalar type
      let enc ← withLocalDeclD `r type fun r => mkLambdaFVars #[r] (scalar.encode r)
      let result := mkAppN f (before.push v)
      let run ← entry ns worker members path (scalar.encode result) x
      return mkAppN theoremApp
        #[type, enc, ← scalar.injective, result, path, ← mkEqRefl (mkConst ``Bool.true), run])

/-- Direct tests and wrappers that forward exactly the last object. -/
def total (signature : ScalarPath.CheckSignature) (spec : Name) (d : Decl .impure)
    (recording : Recording) (result : Certified) : DecisionM Certified := do
  if result.total?.isSome || !(result.fragment == "contract" || result.fragment == "shaped") then
    return result
  let some last := d.params.back? | return result
  unless EmitC.Direct.isObjectType last.type && !last.type.isVoid do return result
  let .code body := d.value | return result
  let target : Option (Option Name × Code .impure) := do
    if candidate body then return (none, body)
    let .let l (.return y) := body | none
    let .fap name #[.fvar x] := l.value | none
    guard (x == last.fvarId && y == l.fvarId)
    let worker ← recording.internalized.declarations.find? (·.name == name)
    let .code code := worker.value | none
    guard (worker.params.size == 1 && candidate code)
    return (some name, code)
  let some (worker, code) := target | return result
  let pre := d.params.toList.dropLast.filterMap fun p =>
    if p.type.isConstOf ``lcErased then none else some TotalRepresentation.ignored
  let scope : TotalRepresentation :=
    if result.fragment == "shaped" then .shapedTests
    else if loadsByte code then .fieldSwitch
    else .projectedTags
  withObjectTotal spec result "projectedTagTotal"
    { runtime := .headerDispatcher, inputs := pre ++ [scope], output := .scalar } do
    let proof ← generate signature spec d worker code
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"Each projected constructor test terminates with the scalar result of {spec}."

end CertiLean.Tactic.Certify.Projected
