/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.StaticTag
public import CertiLean.Tactic.Certify.TagCases
public import CertiLean.Tactic.Certify.Ground
public import CertiLean.Tactic.Certify.ObjectIndexRoute
public import CertiLean.Tactic.Certify.Discharge
public meta import CertiLean.EndToEnd.Closing.Ground.Run

/-! # Static tables indexed by source constructor tags

Recover a candidate global from the recorded branch. The checked Clight
body must read that very symbol. Decode the reachable global definitions
and check the result against the source application for every constructor.
-/

public meta section
namespace CertiLean.Tactic.Certify.GroundBranches
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open Lean.Elab.Term (TermElabM exprToSyntax)

/-- Decode the global selected by this arm, and check agreement with
the source application. The caller proves how this exact global is read. -/
private def staticResult (evaluation : Evaluation) (key : Name) (result : Expr)
    (build : String → TermElabM Expr) : TermElabM Expr := do
  let .ok name := groundCName evaluation key | throwError "expected a static pointer"
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let indices := groundIndices items name
  let fuel := groundFuel evaluation
  let some graph := ToClight.pointerGroundValue? (indices.filterMap (items[·]?)) fuel name
    | throwError "the selected static is not a ground object"
  let type ← inferType result
  let some decode ← typeDecoder? type | throwError "no reader for the result type"
  let rule ← build name
  let data ← groundValueExpr graph
  let read ← mkEqRefl (← mkAppM ``Option.some #[data])
  let agree ← mkEqRefl (← mkAppM ``Option.some #[result])
  return mkAppN rule
    #[toExpr indices, mkRawNatLit fuel, data, read, type, decode, result, agree]

/-- One branch, including the table lookup in the actual emitted program. -/
private def branch (ns : Name) (evaluation : Evaluation) (key : Name)
    (bytes : List UInt8) (depth : Nat) (result : Expr) : TermElabM Expr :=
  staticResult evaluation key result fun name => do
    let input := mkCIdent (ns ++ `input)
    let tags ← exprToSyntax (toExpr bytes)
    let steps ← exprToSyntax (toExpr depth)
    let layout ← elabClosed (ns ++ `total)
      (← `((GroundSwitch.inspect ($input).function $tags $steps).get (by decide +kernel)))
    let args := #[mkConst (ns ++ `input), layout, toExpr bytes, toExpr name]
    let checked ← checkedRecord (mkAppN (mkConst ``GroundSwitch.Checked.mk) args)
    let lemma := mkAppN (mkConst ``GroundSwitch.Checked.computes) (args.push checked)
    let .forallE _ required _ _ ← inferType lemma | throwError "missing branch requirement"
    let follows ← forallTelescope required fun ms path => do
      mkLambdaFVars ms (← dischargeChecks path (·.isAppOf ``GroundSwitch.Path.Agrees))
    return mkApp lemma follows

/-- For a general inductive, keep all fields bound in the source equation.
Only the tag needs to be observed by the generated program. -/
private def objectTable (ns : Name) (evaluation : Evaluation) (c : Cases .impure)
    (f : Expr) : TermElabM Expr := do
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let .forallE _ dom _ _ ← inferType f | throwError "expected an inductive parameter"
  TagCases.alternatives dom c id (fun _ _ _ _ _ => throwError "expected a static read")
    fun x info => do
      let some ctor := x.getAppFn.constName? | throwError "expected a constructor"
      let tag := (← getConstInfoCtor ctor).cidx
      unless tag < 256 do throwError "the tag is too large"
      let some arm := selectAlt? tag c.alts.toList | throwError "missing constructor"
      let some key := readReturn? arm | throwError "expected a static read"
      staticResult evaluation key (mkApp f x) fun name => do
        let byte := toExpr tag.toUInt8
        let b ← exprToSyntax byte
        let id := mkCIdent (ns ++ `input)
        let layout ← elabClosed (ns ++ `total)
          (← `((StaticTag.inspect ($id).function $b).get (by decide +kernel)))
        let args := #[input, layout, byte, toExpr name]
        let checked ← checkedRecord (mkAppN (mkConst ``StaticTag.Checked.mk) args)
        return mkAppN (mkConst ``StaticTag.Checked.computes)
          (args ++ #[checked, graph, info, ← mkEqRefl (mkConst ``Bool.true),
            ← mkEqRefl (mkRawNatLit tag)])

/-- Follow the recorded tests at the corresponding argument positions.
An outer zero-argument join may serve several leaves. The result proposes
a global name and an inspection bound only. -/
private partial def selected? (params : Array (Param .impure)) (bytes : Array UInt8)
    (body : Code .impure) (join? : Option (FunDecl .impure) := none) :
    Option (Name × Nat) := do
  match body with
  | .cases c =>
    let slot ← params.findIdx? (·.fvarId == c.discr)
    let b ← bytes[slot]?
    let arm ← selectAlt? b.toNat c.alts.toList
    let (key, depth) ← selected? params bytes arm join?
    return (key, depth + 1)
  | .jp d rest =>
    guard d.params.isEmpty
    selected? params bytes rest (some d)
  | _ =>
    let key ← match join? with
      | none => readReturn? body
      | some d => readReturnWithJoin? d body
    return (key, 1)

/-- Form the full product of source patterns. Every tested byte is
an actual constructor ordinal, and every result equation uses the
application to the corresponding source constructors in argument order. -/
private partial def patterns (ns : Name) (evaluation : Evaluation) (d : Decl .impure)
    (body : Code .impure) (f : Expr) (bytes : Array UInt8) : TermElabM Expr := do
  if bytes.size == d.params.size then
    let some (key, fuel) := selected? d.params bytes body
      | throwError "expected a static read on this path"
    return ← branch ns evaluation key bytes.toList fuel f
  let .forallE _ dom _ _ ← inferType f | throwError "expected an enumeration parameter"
  let t ← whnf dom
  let .const n levels := t.getAppFn | throwError "expected an inductive type"
  let ind ← getConstInfoInduct n
  unless ind.numIndices == 0 && !ind.isUnsafe && ind.ctors.length ≤ 256 do
    throwError "expected a byte enumeration"
  let mut all? := none
  for ctor in ind.ctors.reverse do
    let ci ← getConstInfoCtor ctor
    unless ci.numFields == 0 do throwError "expected a nullary constructor"
    let x := mkAppN (mkConst ctor levels) t.getAppArgs
    let arm ← patterns ns evaluation d body (mkApp f x) (bytes.push ci.cidx.toUInt8)
    all? ← match all? with
      | none => pure (some arm)
      | some rest => some <$> mkAppM ``And.intro #[arm, rest]
  let some proof := all? | throwError "empty enumeration"
  return proof

/-- An exhaustive table of decoded static data. Keep the original refinement
if any arm or source equation is unsupported. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording)
    (result : Certified) : DecisionM Certified := do
  if result.total?.isSome then return result
  if let #[p] := d.params then
    if let .code (.cases c) := d.value then
      if Direct.isObjectType p.type && c.discr == p.fvarId &&
          c.alts.all (fun a => (readReturn? a.getCode).isSome) &&
          (← getEnv).contains (spec ++ `certified.inline_closure) then
        return ← withObjectTotal spec result "staticTagTotal"
            { runtime := .headerDispatcher, inputs := [.staticTag], output := .groundData } do
          let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
          let .ok evaluation := evaluate Config.lp64InlineClosure recording
            | throwError "cannot read the static data"
          let proof ← objectTable (spec ++ `certified) evaluation c f
          addTheorem (spec ++ `certified.total) (← inferType proof) proof
            s!"The tag selects the static result of {spec} for every constructor."
  unless result.fragment == "ground" || result.fragment == "joinCalls" do return result
  if d.params.isEmpty || !(d.params.all (·.type.isConstOf ``UInt8)) then return result
  let .code body := d.value | return result
  unless body matches .cases .. | .jp .. do return result
  unless (selected? d.params (Array.replicate d.params.size 0) body).isSome do return result
  withObjectTotal spec result "groundSwitchTotal"
    { runtime := .preserved, inputs := List.replicate d.params.size .scalar, output := .groundData } do
    let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
    let .ok evaluation := evaluate Config.lp64InlineClosure recording
      | throwError "cannot read the static data"
    let proof ← patterns (spec ++ `certified) evaluation d body f #[]
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The static table returns the result of {spec} for every tuple of source constructors."

end CertiLean.Tactic.Certify.GroundBranches
