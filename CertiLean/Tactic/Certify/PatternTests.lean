/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.PatternCalls
public meta import CertiLean.Tactic.Certify.Route.PatternCalls
public import CertiLean.Tactic.Certify.SiblingTests
public import CertiLean.Tactic.Certify.FieldSwitch
import all CertiLean.Tactic.Certify.TagCases
import all CertiLean.Tactic.Certify.SiblingTests
import all CertiLean.Tactic.Certify.ScalarPath

/-! # Source cases for tables over several object arguments

Split the constructor telescope of each tested argument. A field
projection asks for an additional split on the value at the exact
runtime slot in that telescope. At a leaf, check the recorded code
using the observations in argument order, independently of the order
in which the worker tests them.
-/

public meta section
namespace CertiLean.Tactic.Certify.PatternTests
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

private partial def simple : Code .impure → Bool
  | .cases c => c.alts.all (fun a => simple a.getCode)
  | .let l tail =>
    (l.value matches .oproj .. | .sproj .. | .unbox .. | .lit _) && simple tail
  | .return _ => true
  | _ => false

private partial def split? (x : FVarId) : Code .impure → Option (Cases .impure)
  | .cases c =>
    if c.discr == x then some c else c.alts.findSome? (fun a => split? x a.getCode)
  | .let _ tail => split? x tail
  | _ => none

private inductive FieldRead where
  | boxed (slot : Nat)
  | stored (off : Nat)

/-- Restrict a search to the selected arm of this argument. The checker
will reject any other observation that cannot be justified from it. -/
private partial def projected? (x : FVarId) (tag : Nat) : Code .impure → Option FieldRead
  | .cases c =>
    if c.discr == x then (selectAlt? tag c.alts.toList).bind (projected? x tag)
    else c.alts.findSome? (fun a => projected? x tag a.getCode)
  | .let l tail =>
    match l.value with
    | .oproj i y => if x == y then some (.boxed i) else projected? x tag tail
    | .sproj _ off y => if x == y then some (.stored off) else projected? x tag tail
    | _ => projected? x tag tail
  | _ => none

private def FieldRead.matchesSlot : FieldRead → CtorFieldInfo → Bool
  | .boxed slot, .object i _ => slot == i
  | .stored off, .scalar 1 i _ => off == i
  | _, _ => false

private def FieldRead.path (read : FieldRead) (info byte : Expr) : Expr :=
  match read with
  | .boxed slot =>
    mkApp4 (mkConst ``ProjectTest.Path.project) (toExpr true) info (mkRawNatLit slot)
      (mkApp (mkConst ``ProjectTest.Path.byte) byte)
  | .stored off =>
    mkApp4 (mkConst ``ProjectTest.Path.stored) (toExpr true) info (mkRawNatLit off) byte

private def enumPatterns (dom : Expr) (k : Expr → Expr → TermElabM Expr) : TermElabM Expr :=
  SiblingTests.constructors dom fun ctor tag value => do
    unless (← getConstInfoCtor ctor).numFields == 0 && tag < 256 do
      throwError "expected an enumeration represented by a byte"
    k value (toExpr tag.toUInt8)

private def objects (dom : Expr) (x : FVarId) (body : Code .impure)
    (k : Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let some c := split? x body | throwError "missing object test"
  SiblingTests.constructors dom fun ctor tag head => do
    let layout ← TagCases.layout c ctor tag
    let info := SiblingTests.infoExpr layout.ctorInfo
    let finish (term path : Expr) := do
      forallTelescope (← inferType term) fun fields _ => do
        let fact := mkApp (mkConst ``EndToEnd.Pattern.Fact.root) path
        mkLambdaFVars fields (← k (mkAppN term fields) fact)
    let some read := projected? x tag body
      | return ← finish head (mkApp (mkConst ``ProjectTest.Path.last) info)
    let some j := layout.fieldInfo.findIdx? read.matchesSlot | throwError "missing source field"
    forallBoundedTelescope (← inferType head) (some j) fun before tail => do
      let .forallE _ inner _ _ := tail | throwError "missing constructor field"
      mkLambdaFVars before (← enumPatterns inner fun field byte =>
        finish (mkApp (mkAppN head before) field) (read.path info byte))

private partial def patterns (ps : List (Param .impure)) (body : Code .impure) (f : Expr)
    (xs facts : Array Expr) (k : Array Expr → Array Expr → TermElabM Expr) :
    TermElabM Expr := do
  let p :: ps := ps | return ← k xs facts
  let .forallE _ dom _ _ ← inferType (mkAppN f xs) | throwError "missing source argument"
  let next (v fact : Expr) := patterns ps body f (xs.push v) (facts.push fact) k
  if EmitC.Direct.isObjectType p.type then return ← objects dom p.fvarId body next
  enumPatterns dom fun v _ => do
    let some scalar ← LeanScalar.ofType? dom | throwError "unknown scalar argument"
    next v (mkApp (mkConst ``EndToEnd.Pattern.Fact.scalar) (scalar.encode v))

open CertiLean.CompCert.V318.Concrete.Runtime in
private def evidence (input inline runs : Expr) : TermElabM (Expr × Expr) := do
  match (← inferType runs).getAppFnArgs with
  | (``ScalarShapedCallRefines, #[_, _, _, _, ctx, fields, members, _, _, _]) =>
    return (mkApp2 (mkConst ``EndToEnd.Pattern.Mode.shaped) ctx fields,
      mkAppN (mkConst ``EndToEnd.Pattern.Evidence.shaped) #[input, ctx, fields, inline, members, runs])
  | (``HeaderRouteModuleCallRefines, #[config, _, members, _, _, _, _, small, _]) =>
    let need := mkApp (mkConst ``RouteConfig.toRouteNeeds) config
    return (mkApp (mkConst ``EndToEnd.Pattern.Mode.route) need,
      mkApp5 (mkConst ``EndToEnd.Pattern.Evidence.route) input need members small runs)
  | (``TaggedArgumentsCountedRefines, #[_, _, _, p, _, _, _, _, final]) =>
    let lit ← mkEqRefl (mkApp (mkConst ``CertiLean.Runtime.LiteralEvaluation)
      (mkConst ``RuntimeLimits.lean64))
    let unbox ← mkEqRefl (mkApp (mkConst ``CertiLean.Runtime.UnboxEvaluation)
      (mkConst ``CertiLean.Runtime.ByteOrder.little))
    return (mkConst ``EndToEnd.Pattern.Mode.counted,
      mkAppN (mkConst ``EndToEnd.Pattern.Evidence.counted) #[input, inline, p, final, lit, unbox, runs])
  | _ => throwError "expected an object call refinement"

private def generate (signature : ScalarPath.CheckSignature)
    (normalize : Expr → Expr → Expr → TermElabM Expr)
    (spec : Name) (d : Decl .impure) (body : Code .impure) : TermElabM Expr := do
  let ns := spec ++ `certified
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let inline := mkConst (ns ++ `inline_closure)
  let runs ← normalize input inline (mkConst (ns ++ `refines))
  let (mode, evidence) ← evidence input inline runs
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let fuel := mkRawNatLit (body.size + 1)
  patterns d.params.toList body f #[] #[] fun xs facts => do
    let fs ← mkListLit (mkConst ``EndToEnd.Pattern.Fact) facts.toList
    let frame ← checkedRecord (mkApp2 (mkConst ``EndToEnd.Pattern.Frame.mk) input fs)
    let (_, sig) ← signature ns d.params xs
    let result := mkAppN f xs
    let type ← inferType result
    let scalar ← ScalarPath.resultScalar type
    let enc ← withLocalDeclD `r type fun r => mkLambdaFVars #[r] (scalar.encode r)
    let ctx := mkApp2 (mkConst ``EndToEnd.Pattern.locals) input fs
    let goal := mkApp4 (mkConst ``EndToEnd.Pattern.check) (scalar.encode result)
      fuel ctx (mkConst (ns ++ `code))
    let proof ← dischargeChecks goal (fun g =>
      g.isAppOf ``EndToEnd.Pattern.check || g.isAppOf ``EndToEnd.Pattern.typed)
    return mkAppN (mkConst ``EndToEnd.Pattern.total)
      #[input, graph, mode, evidence, fs, frame, sig, ← mkEqRefl (mkConst ``Bool.true),
        type, enc, ← scalar.injective, result, fuel, proof]

/-- Attempt direct switches on at least two independent object arguments. -/
def total (signature : ScalarPath.CheckSignature)
    (normalize : Expr → Expr → Expr → TermElabM Expr) (spec : Name) (d : Decl .impure)
    (result : Certified) : DecisionM Certified := do
  if result.total?.isSome || !["contract", "shaped", "counted"].contains result.fragment then
    return result
  let .code body := d.value | return result
  let roots := d.params.filter (fun p => EmitC.Direct.isObjectType p.type)
  unless roots.size ≥ 2 && !d.params.any (·.type.isVoid) && simple body &&
      roots.all (fun p => (split? p.fvarId body).isSome) do return result
  let inputs : List TotalRepresentation := d.params.toList.map fun p =>
    if !EmitC.Direct.isObjectType p.type then .scalar
    else if result.fragment == "shaped" then .shapedTests
    else if result.fragment == "contract" then .projectedTags
    else .discriminant
  withObjectTotal spec result "patternTableTotal"
      { runtime := .headerDispatcher, inputs, output := .scalar } do
    let proof ← generate signature normalize spec d body
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The tested arguments of {spec} select its source result."

end CertiLean.Tactic.Certify.PatternTests
