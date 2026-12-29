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

/-- Some constructors receive a prefix of runtime metadata. Use the emitted
constructor name and its field table, aligning its suffix with the source
fields. Check that the scalar widths match before choosing an offset. -/
private def fieldLayout (ctor : Name) (runtime? : Option CtorInfo) : MetaM CtorLayout := do
  let source ← getCtorLayout ctor
  let some actual := runtime? | return source
  if actual.name == ctor then return source
  unless actual.name == ctor ++ `_impl && actual.cidx == source.ctorInfo.cidx do
    throwError "unexpected constructor layout"
  let compiled ← getCtorLayout actual.name
  let count := source.fieldInfo.size
  unless compiled.fieldInfo.size ≥ count do throwError "missing constructor fields"
  let fields := compiled.fieldInfo.extract (compiled.fieldInfo.size - count) compiled.fieldInfo.size
  for logical in source.fieldInfo, emitted in fields do
    match logical, emitted with
    | .scalar a .., .scalar b .. => unless a == b do throwError "scalar width mismatch"
    | .scalar .., _ | _, .scalar .. => throwError "scalar slot mismatch"
    | _, _ => pure ()
  return { compiled with fieldInfo := fields }

/-- Match source fields to their actual object slots and scalar offsets.
A wrapper with one runtime field adds no projection to the path. -/
private partial def witness (x : Expr) (slots : List Nat) (offset : Nat)
    (runtime? : Option CtorInfo := none) : MetaM Witness := do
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
  let layout ← fieldLayout ctor runtime?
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

/-- Bind every field in its original telescope. The selected one is split
into cases, so dependent fields occur inside the appropriate branch. -/
private partial def withField {α : Type} (dom : Expr) (pick : CtorFieldInfo → Bool)
    (split : CtorInfo → Expr → (Expr → α → TermElabM Expr) → TermElabM Expr)
    (k : Expr → α → TermElabM Expr) : TermElabM Expr := do
  let type ← whnf dom
  let .const name levels := type.getAppFn | throwError "expected an inductive input"
  let ind ← getConstInfoInduct name
  let [ctor] := ind.ctors | throwError "expected a structure"
  let head := mkAppN (mkConst ctor levels) type.getAppArgs
  if let some trivial := (← hasTrivialStructure? name) <|> (← hasTrivialImpureStructure? name) then
    let .forallE _ inner _ _ ← inferType head | throwError "missing wrapper field"
    unless trivial.fieldIdx == 0 do throwError "expected wrapper data first"
    return ← withField inner pick split fun x payload => do
      let app := mkApp head x
      forallTelescope (← inferType app) fun erased _ => do
        unless ← erased.allM (fun f => do isProp (← inferType f)) do
          throwError "wrapper has additional data"
        mkLambdaFVars erased (← k (mkAppN app erased) payload)
  let layout ← getCtorLayout ctor
  let some slot := layout.fieldInfo.findIdx? pick | throwError "unknown field"
  forallBoundedTelescope (← inferType head) (some slot) fun before tail => do
    let .forallE _ ty _ _ := tail | throwError "missing field"
    mkLambdaFVars before (← split layout.ctorInfo ty fun v payload => do
      let partialApp := mkApp (mkAppN head before) v
      forallTelescope (← inferType partialApp) fun after _ => do
        mkLambdaFVars after (← k (mkAppN partialApp after) payload))

/-- Enumerate every value of a one-byte enumeration field. -/
private def fieldCases (branches : Branches) (dom : Expr) (offset : Nat)
    (k : Expr → TermElabM Expr) : TermElabM Expr :=
  withField dom (fun field => match field with
    | .scalar 1 off _ => off == offset
    | _ => false) (fun _ ty done => branches ty fun _ _ v => done v ()) fun x _ => k x

/-- Decision results are encoded by their truth value. Proof irrelevance
gives injectivity at each fixed source proposition. -/
private def resultScalar (type : Expr) : MetaM LeanScalar := do
  if let (``Decidable, #[p]) := (← whnf type).getAppFnArgs then return .decision p
  let some scalar ← LeanScalar.ofType? type | throwError "expected an unboxed result"
  return scalar

private def generate (branches : Branches) (spec : Name) (slots : List Nat) (offset : Nat)
    (owned word : Bool) (switch? : Option (Cases .impure)) : TermElabM Expr := do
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
    let scalar ← resultScalar type
    let enc ← withLocalDeclD `v type fun v => mkLambdaFVars #[v] (scalar.encode v)
    let arg ← mkAppM ``Param.fvarId #[param]
    let code := mkConst (ns ++ `code)
    let proof (goal : Expr) := dischargeChecks goal fun t =>
      t.isAppOf ``Field.Access || t.isAppOf ``Field.Drops ||
      t.isAppOf ``Field.CheckedDrop || t.isAppOf ``Field.classify
    let stored (value : Expr) : TermElabM (Expr × Expr) := do
      let data ← whnf (← mkAppM ``CertiLean.Runtime.Scalar.storedBytesLE? #[value])
      let (``Option.some, #[_, bytes]) := data.getAppFnArgs | throwError "expected scalar bytes"
      return (bytes, ← mkEqRefl data)
    let reachedRun : TermElabM (Expr × Expr) := do
      let program := mkApp (mkConst ``Closing.Input.program) input
      let runtime := mkApp (mkConst ``Field.runtime) program
      let base := (← inferType runtime).getAppArgs[1]!
      let codes ← elabClosed name
        (← `(fun _ : Lean.Name => CertiLean.CompCert.V318.Concrete.Value.undefined))
      let reached := mkApp3 (mkConst (ns ++ `refines_reached)) base runtime codes
      return ((← inferType reached).getAppArgs[4]!, reached)
    -- Keep the logical ordinal even when the runtime adds hidden fields.
    -- The kernel checks the selected branch against the source equation.
    if let some ctor := ctor? then
      let some c := switch? | throwError "expected a switch"
      let index := (← getConstInfoCtor ctor).cidx
      let some selected := selectAlt? index c.alts.toList | throwError "missing scalar branch"
      let .let l _ := (match selected with | .dec _ 1 _ false none t => t | _ => selected)
        | throwError "expected a scalar field or literal"
      let tag := mkRawNatLit index
      let ctx := mkConst (ns ++ `shapes)
      let actual := c.alts.findSome? fun alt => match alt with
        | .ctorAlt info _ _ => if info.cidx == index then some info else none
        | _ => none
      let layout ← if owned then do
        let data ← fieldLayout ctor actual
        let ci := data.ctorInfo
        pure (mkApp4 (mkConst ``CertiLean.Simulation.Concrete.Heap.ConstructorLayout.mk)
          tag (mkRawNatLit ci.size) (mkRawNatLit ci.usize) (mkRawNatLit ci.ssize))
      else mkAppM ``Field.shapeAt #[ctx, arg, tag]
      let info ← mkAppM ``Field.layoutInfo #[layout]
      let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
      let ok ← mkDecideProof (← unfoldDefinition ready)
      let chosen ← mkAppM ``Field.selected? #[arg, tag, code]
      let arm ← mkAppM ``Option.getD #[chosen, code]
      let result := mkApp fn x
      let finish (value path bytes fits check : Expr) := do
        let chosen ← mkEqRefl (← mkAppM ``Option.some #[arm])
        let getter ← if owned then do
          let (p, reached) ← reachedRun
          let small ← mkDecideProof (← mkAppM ``LT.lt #[tag, mkRawNatLit (2 ^ 32)])
          let lit := mkApp (mkConst ``CertiLean.Runtime.LiteralEvaluation) (mkConst ``RuntimeLimits.lean64)
          pure (mkAppN (mkConst ``Field.Getter.consume)
            #[input, param, scalar.encode value, bytes, p, layout, path, arm, reached,
              ← mkEqRefl lit, ← mkEqRefl (mkConst ``CertiLean.Runtime.ReferenceDecrement),
              ← mkEqRefl (mkConst ``CertiLean.Runtime.ByteOrder.little), small, chosen, check])
        else do
          let inline := mkConst (ns ++ `inline_closure)
          let refines := mkConst (ns ++ `refines)
          let plain := (← inferType refines).isAppOf
            ``CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines
          let runs := if plain then mkApp4 (mkConst ``Field.withScalars) input ctx inline refines else refines
          pure (mkAppN (mkConst ``Field.Getter.test)
            #[input, param, scalar.encode value, bytes, layout, path, arm, ctx, inline, runs,
              ← mkEqRefl (mkConst ``Bool.true), chosen, check])
        return mkAppN (mkConst ``Field.getterTotal)
          #[input, graph, param, params, live, sig, type, enc, ← scalar.injective,
            value, result, ← mkEqRefl value, path, bytes, fits, toExpr owned, getter]
      if let .sproj _ start _ := l.value then
        let w ← witness x [] start actual
        let value := scalar.encode w.value
        let (bytes, data) ← stored value
        let off := mkRawNatLit start
        let path := mkApp2 (mkConst ``Field.Path.branch) layout off
        let (``Field.Fits.load, #[width, _, _, _, bound]) := w.fits.getAppFnArgs
          | throwError "expected a scalar load"
        let fits := mkApp5 (mkConst ``Field.Fits.branch) width layout off ok bound
        let access ← if owned then
            mkAppM ``Field.CheckedDrop #[toExpr true, value, info, off, arg, arm]
          else mkAppM ``Field.Access #[value, mkApp2 (mkConst ``Field.Path.load) info off, arg, arm]
        let check := mkAppN (mkConst (if owned then ``Field.OwnedArm.load else ``Field.Arm.load))
          #[arg, layout, value, bytes, arm, off, data, ← proof access]
        return ← finish w.value path bytes fits check
      let path := mkApp (mkConst ``Field.Path.tag) layout
      let bytes ← mkListLit (mkConst ``UInt8) []
      let fits := mkApp3 (mkConst ``Field.Fits.tag) (mkRawNatLit 0) layout ok
      let value := scalar.encode result
      let check := mkAppN (mkConst (if owned then ``Field.OwnedArm.literal else ``Field.Arm.literal))
        #[arg, layout, value, bytes, arm, ← mkEqRefl (← mkAppM ``Option.some #[value])]
      return ← finish result path bytes fits check
    let w ← witness x slots offset
    let leaf ← if word then do
      let some leaf ← LeanScalar.ofType? (← inferType w.value) | throwError "expected an enumeration"
      pure leaf
    else pure scalar
    let value := leaf.encode w.value
    let (bytes, eq) ← stored value
    if owned then
      let (``Field.Path.load, #[info, off]) := w.path.getAppFnArgs
        | throwError "expected a direct load before a release"
      let (p, reached) ← reachedRun
      let drop ← mkAppM ``Field.Drops #[value, info, off, arg, code]
      let getter := mkAppN (mkConst ``Field.Getter.take)
        #[input, param, value, bytes, p, info, off, reached, eq,
          ← mkEqRefl (mkConst ``CertiLean.Runtime.ReferenceDecrement), ← proof drop]
      return mkAppN (mkConst ``Field.getterTotal)
        #[input, graph, param, params, live, sig, type, enc, ← scalar.injective,
          w.value, mkApp fn x, ← mkEqRefl w.value, w.path, bytes, w.fits, mkConst ``Bool.true, getter]
    let refines := mkConst (ns ++ `refines)
    let args := (← inferType refines).getAppArgs
    let runs := mkAppN (mkConst ``Field.header)
      #[input, mkConst (ns ++ `inline_closure), args[3]!, args[6]!, refines]
    if word then
      let (``Field.Path.load, #[info, off]) := w.path.getAppFnArgs | throwError "expected a load"
      let (``CertiLean.Runtime.Scalar.uint8, #[byte]) := (← whnf value).getAppFnArgs
        | throwError "expected a byte"
      let result := mkApp fn x
      let answer := scalar.encode result
      let goal ← mkAppM ``Field.classify #[arg, info, off, byte, answer, code]
      let d := mkApp (mkConst ``Closing.Input.declaration) input
      let p ← mkAppM ``CertiLean.Runtime.Primitives.closeCalls #[args[6]!, args[3]!]
      let observed := mkAppN (mkConst ``Field.Observe.test)
        #[p, answer, bytes, arg, code, info, off, d, ← mkEqRefl p, byte, eq, ← proof goal]
      let getter := mkAppN (mkConst ``Field.Getter.borrow)
        #[input, param, answer, bytes, args[3]!, args[6]!, w.path, runs, observed]
      return mkAppN (mkConst ``Field.getterTotal)
        #[input, graph, param, params, live, sig, type, enc, ← scalar.injective,
          result, result, ← mkEqRefl result, w.path, bytes, w.fits, mkConst ``Bool.false, getter]
    let path ← mkAppM ``Field.Access #[value, w.path, arg, code]
    return mkAppN (mkConst ``Field.total)
      #[input, graph, args[3]!, args[6]!, runs, param, params, live, sig, type,
        enc, ← scalar.injective, w.value, mkApp fn x, ← mkEqRefl w.value,
        w.path, bytes, eq, w.fits, ← proof path]
  if word then return ← fieldCases branches dom offset fun x => check x none
  if switch?.isSome then return ← branches dom fun ctor _ arg => check arg (some ctor)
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
  let word? : Option (List Nat × Nat × Bool) := do
    guard (result.fragment == "shaped" && env.contains (ns ++ `inline_closure))
    let .let l (.cases c) := code | none
    let .sproj _ offset x := l.value | none
    guard (x == param.fvarId && l.fvarId == c.discr)
    guard <| c.alts.all fun alt =>
      match alt.getCode with
      | .let arm (.return _) => (arm.value matches .lit _)
      | _ => false
    return ([], offset, false)
  let borrowed? : Option (List Nat × Nat × Bool) := do
    guard (result.fragment == "shaped" && env.contains (ns ++ `inline_closure))
    let (slots, offset) ← path? param.fvarId code
    return (slots, offset, false)
  let switch? : Option (Cases .impure) := do
    let .cases c := code | none
    guard (result.fragment == "shaped" && env.contains (ns ++ `inline_closure) &&
      env.contains (ns ++ `shapes) && c.discr == param.fvarId)
    guard <| c.alts.all fun alt =>
      match alt.getCode with
      | .let l (.return _) => (l.value matches .lit _ | .sproj ..)
      | _ => false
    return c
  let consume? : Option (Cases .impure) := do
    let .cases c := code | none
    guard (result.fragment == "contract" && env.contains (ns ++ `refines_reached) &&
      c.discr == param.fvarId)
    guard <| c.alts.all fun alt => match alt.getCode with
      | .let l (.dec _ 1 _ false _ (.return _)) => (l.value matches .sproj ..)
      | .let l (.return _) | .dec _ 1 _ false none (.let l (.return _)) => (l.value matches .lit _)
      | _ => false
    return c
  let switch? := switch? <|> consume?
  let tagOnly := switch?.any fun c => c.alts.all fun alt =>
    match alt.getCode with
    | .let l _ => (l.value matches .lit _)
    | _ => false
  let some (slots, offset, owned) :=
      (if switch?.isSome then some ([], 0, consume?.isSome) else owned? <|> borrowed? <|> word?)
    | return result
  withObjectTotal spec result "scalarPathTotal"
    { runtime := .headerDispatcher, output := .scalar
      inputs := [if consume?.isSome then .ownedSwitch else if tagOnly then .discriminant
        else if switch?.isSome then .fieldSwitch
        else .scalarField] } do
    let proof ← generate branches spec slots offset owned word?.isSome switch?
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"Every represented input terminates with the scalar result of {spec}."

end CertiLean.Tactic.Certify.ScalarPath
