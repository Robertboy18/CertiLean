/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ScalarPath
public import CertiLean.Tactic.Certify.Discharge
public import CertiLean.Tactic.Certify.Fresh

/-! # Reconstruct a source field path for a scalar accessor -/

public meta section
namespace CertiLean.Tactic.Certify.ScalarPath
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

/-- Collect only an uninterrupted projection chain ending in a scalar return. -/
private def path? (x : FVarId) : Code .impure → Option (List Nat × Nat)
  | .let l next => do
    match l.value with
    | .oproj slot y =>
      guard (x == y)
      let (slots, offset) ← path? l.fvarId next
      return (slot :: slots, offset)
    | .sproj _ offset y =>
      let .return r := next | none
      guard (x == y && r == l.fvarId)
      return ([], offset)
    | _ => none
  | _ => none

/-- A path, its layout certificate, and the source value at the leaf. -/
private structure Witness where
  path : Expr
  fits : Expr
  value : Expr
  width : Nat

/-- Match source fields to their actual object slots and scalar offsets.
A wrapper with one runtime field adds no projection to the path. -/
private partial def witness (x : Expr) (slots : List Nat) (offset : Nat) : MetaM Witness := do
  let .const name _ := (← whnf (← inferType x)).getAppFn | throwError "expected an object"
  let ind ← getConstInfoInduct name
  let (ctor, project) ← match ind.ctors with
    | [ctor] => pure (ctor, fun j => mkProj name j x)
    | _ => do
      let some ctor := x.getAppFn.constName? | throwError "missing constructor"
      unless ctor ∈ ind.ctors do throwError "expected an exposed constructor"
      pure (ctor, fun j => x.getAppArgs[ind.numParams + j]!)
  if let some trivial := (← hasTrivialStructure? name) <|> (← hasTrivialImpureStructure? name) then
    return ← witness (mkProj name trivial.fieldIdx x) slots offset
  let layout ← getCtorLayout ctor
  let c := layout.ctorInfo
  let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name)
    (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
  let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
  let ok ← mkDecideProof (← unfoldDefinition ready)
  for field in layout.fieldInfo, j in [:layout.fieldInfo.size] do
    match slots, field with
    | i :: tail, .object slot _ =>
      unless i == slot do continue
      let w ← witness (project j) tail offset
      let arg := mkRawNatLit i
      let bound ← mkDecideProof (← mkAppM ``LT.lt #[arg, mkRawNatLit c.size])
      return { w with
        path := mkApp3 (mkConst ``Field.Path.step) info arg w.path
        fits := mkAppN (mkConst ``Field.Fits.step)
          #[mkRawNatLit w.width, info, arg, w.path, ok, bound, w.fits] }
    | [], .scalar width start _ =>
      unless start == offset do continue
      let arg := mkRawNatLit offset
      let bound ← mkDecideProof (← mkAppM ``LE.le #[mkRawNatLit (offset + width), mkRawNatLit c.ssize])
      return ⟨mkApp2 (mkConst ``Field.Path.load) info arg,
        mkAppN (mkConst ``Field.Fits.load) #[mkRawNatLit width, info, arg, ok, bound],
        project j, width⟩
    | _, _ => continue
  throwError "no matching field in {ctor}"

/-- The constructor telescope shared with the object result route. -/
abbrev Branches := Expr → (Name → Array Expr → Expr → TermElabM Expr) → TermElabM Expr

private def generate (branches : Branches) (spec : Name) (slots : List Nat) (offset : Nat)
    (owned test : Bool) : TermElabM Expr := do
  let ns := spec ++ `certified
  let id := mkCIdent (ns ++ `input)
  let name := ns ++ `total
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let sig ← elabClosed name (← `((show Mixed.signature $id [none] from
    Mixed.Matches.pointer rfl rfl .nil)))
  let param ← elabClosed name (← `(($id).declaration.params[0]!))
  let params ← mkEqRefl (← mkListLit (← inferType param) [param])
  let live ← mkEqRefl (mkConst ``Bool.false)
  let fn := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let .forallE binder dom body bi ← inferType fn | throwError "expected an accessor"
  let check (x : Expr) (ctor? : Option Name) : TermElabM Expr := do
    let type := body.instantiate1 x
    let some scalar ← LeanScalar.ofType? type | throwError "expected an unboxed result"
    let enc ← withLocalDeclD `v type fun v => mkLambdaFVars #[v] (scalar.encode v)
    -- Keep the logical ordinal even when the runtime adds hidden fields.
    -- The kernel checks the selected branch against the source equation.
    if let some ctor := ctor? then
      let tag := mkRawNatLit (← getConstInfoCtor ctor).cidx
      let arg ← mkAppM ``Param.fvarId #[param]
      let ctx := mkConst (ns ++ `shapes)
      let layout ← mkAppM ``Field.shapeAt #[ctx, arg, tag]
      let info ← mkAppM ``Field.layoutInfo #[layout]
      let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
      let ok ← mkDecideProof (← unfoldDefinition ready)
      let path := mkApp (mkConst ``Field.Path.tag) layout
      let bytes ← mkListLit (mkConst ``UInt8) []
      let fits := mkApp3 (mkConst ``Field.Fits.tag) (mkRawNatLit 0) layout ok
      let result := mkApp fn x
      let value := scalar.encode result
      let answer ← mkEqRefl (← mkAppM ``Option.some #[value])
      let getter := mkAppN (mkConst ``Field.Getter.test)
        #[input, param, value, bytes, layout, ctx, mkConst (ns ++ `inline_closure),
          mkConst (ns ++ `refines), ← mkEqRefl (mkConst ``Bool.true), answer]
      return mkAppN (mkConst ``Field.getterTotal)
        #[input, graph, param, params, live, sig, type, enc, ← scalar.injective,
          result, result, ← mkEqRefl result, path, bytes, fits, mkConst ``Bool.false, getter]
    let w ← witness x slots offset
    let value := scalar.encode w.value
    let data ← whnf (← mkAppM ``CertiLean.Runtime.Scalar.storedBytesLE? #[value])
    let (``Option.some, #[_, bytes]) := data.getAppFnArgs | throwError "expected scalar bytes"
    let arg ← mkAppM ``Param.fvarId #[param]
    let code := mkConst (ns ++ `code)
    let proof (goal : Expr) := dischargeChecks goal fun t =>
      t.isAppOf ``Field.Access || t.isAppOf ``Field.Drops
    if owned then
      let (``Field.Path.load, #[info, off]) := w.path.getAppFnArgs
        | throwError "expected a direct load before a release"
      let program := mkApp (mkConst ``Closing.Input.program) input
      let runtime := mkApp (mkConst ``Field.runtime) program
      let base := (← inferType runtime).getAppArgs[1]!
      let codes ← elabClosed name (← `(fun _ : Lean.Name => CertiLean.CompCert.V318.Concrete.Value.undefined))
      let reached := mkApp3 (mkConst (ns ++ `refines_reached)) base runtime codes
      let p := (← inferType reached).getAppArgs[4]!
      let drop ← mkAppM ``Field.Drops #[value, info, off, arg, code]
      let getter := mkAppN (mkConst ``Field.Getter.take)
        #[input, param, value, bytes, p, info, off, reached, ← mkEqRefl data,
          ← mkEqRefl (mkConst ``CertiLean.Runtime.ReferenceDecrement), ← proof drop]
      return mkAppN (mkConst ``Field.getterTotal)
        #[input, graph, param, params, live, sig, type, enc, ← scalar.injective,
          w.value, mkApp fn x, ← mkEqRefl w.value, w.path, bytes, w.fits, mkConst ``Bool.true, getter]
    let refines := mkConst (ns ++ `refines)
    let args := (← inferType refines).getAppArgs
    let runs := mkAppN (mkConst ``Field.header)
      #[input, mkConst (ns ++ `inline_closure), args[3]!, args[6]!, refines]
    let path ← mkAppM ``Field.Access #[value, w.path, arg, code]
    return mkAppN (mkConst ``Field.total)
      #[input, graph, args[3]!, args[6]!, runs, param, params, live, sig, type,
        enc, ← scalar.injective, w.value, mkApp fn x, ← mkEqRefl w.value,
        w.path, bytes, ← mkEqRefl data, w.fits, ← proof path]
  if test then return ← branches dom fun ctor _ arg => check arg (some ctor)
  if let some name := (← whnf dom).getAppFn.constName? then
    if let some (.inductInfo ty) := (← getEnv).find? name then
      if ty.ctors.length > 1 then return ← branches dom fun _ _ arg => check arg none
  withLocalDecl binder bi dom fun x => do
    mkLambdaFVars #[x] (← check x none)

/-- Recognize unary scalar getters without changing any other refinement.
The exact constructor path and the equality to the Lean definition are
both required for publication. -/
def total (branches : Branches) (spec : Name) (d : Decl .impure) (result : Certified) :
    DecisionM Certified := do
  let #[param] := d.params | return result
  let .code code := d.value | return result
  let ns := spec ++ `certified
  let env ← getEnv
  let owned? : Option (List Nat × Nat × Bool) := do
    let .let l (.dec _ 1 _ false none (.return y)) := code | none
    let .sproj _ offset x := l.value | none
    guard (env.contains (ns ++ `refines_reached) && param.fvarId == x && l.fvarId == y)
    return ([], offset, true)
  let borrowed? : Option (List Nat × Nat × Bool) := do
    guard (result.fragment == "shaped" && env.contains (ns ++ `inline_closure))
    let (slots, offset) ← path? param.fvarId code
    return (slots, offset, false)
  let test := match code with
    | .cases c => result.fragment == "shaped" && env.contains (ns ++ `inline_closure) &&
        env.contains (ns ++ `shapes) && c.discr == param.fvarId && c.alts.all fun alt =>
          match alt.getCode with
          | .let l (.return _) => (l.value matches .lit (.uint8 _))
          | _ => false
    | _ => false
  let some (slots, offset, owned) := (if test then some ([], 0, false) else owned? <|> borrowed?)
    | return result
  withObjectTotal spec result "scalarPathTotal"
    { runtime := .headerDispatcher, output := .scalar
      inputs := [if test then .discriminant else .scalarField] } do
    let proof ← generate branches spec slots offset owned test
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"Every represented input terminates with the scalar result of {spec}."

end CertiLean.Tactic.Certify.ScalarPath
