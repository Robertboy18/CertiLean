/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.EndToEnd.Closing.RetainedRoute
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Route.Total

/-!
# The total of a body that returns a retained argument

`retainedTotal?` builds the statement and proof of `f.certified.total`, which
`Tactic.Certify.Verdict` and the counted route (`CountedRoute.addTotal`) add for a counted root. It needs
`ns.refines_reached`.

The impure body must be one of two shapes. It either increments and returns its one parameter
that is not erased (`inc x; return x`), or projects field 0 of that parameter and increments and
returns the field. The other parameters are erased, and the leading ones must match erased
parameters of the Lean function.

* For a direct return, the Lean function after these parameters has type `α → α` with `α : Type`,
  and no parameter follows.
* For a projection, the argument has an inductive type with several constructors and no index.
  `projection?` selects the first constructor with one field of a type in `Type` for which two
  things hold. The trailing parameters of the function must be equations that hold by `isDefEq`.
  The function applied to the constructor must then reduce to its field.

The proof applies `Closing.Input.retainedUnary` (through `Closing.Input.retainedHeader` for a
projection), for every `Encoding` of the field type. The result is `TotalCorrect` on the tree
inputs of the program, at its generated runtime with the empty interface. The call graph, the
external calls, the signature and the equation of the computed result are premises checked by
kernel reduction. The runs of the counted route are at the contracts of its tables, which have the
same calls of the two increments (`headerRouteBaseAt_includedOn_retained`).

It returns `none` when the body or the Lean function does not have this shape or
`ns.refines_reached` is missing. It throws an error when the type of `ns.refines_reached` or of
the applied `retainedUnary` does not have the expected form (`routeProof`).
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Lean.Compiler.LCNF Meta Elab EndToEnd Source.Claim

/-- Form each proof by reflexivity on the small side. The kernel checks against
the actual recording, including the function lookup and the computed source equation. With `route` the
claim `reached` is that of the counted route, at the runtime with the contracts that it asks for, else that of the
older counted decision. -/
private def routeProof (route : Bool) (input : Expr) (reached : Name) (before after : Nat) (tag : Option Nat)
    (dom enc fn : Expr) : MetaM Expr := do
  let (ty, reached) ← if route then Answers.atLeast reached else
    pure (← inferType (mkConst reached), mkConst reached)
  let some runtimes := ty.getAppArgs[1]? | throwError "missing counted runtimes"
  let some primitives := ty.getAppArgs[3]? | throwError "missing counted primitives"
  let some ids := ty.getAppArgs[2]? | throwError "missing counted identifiers"
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let reached := if tag.isSome && !route then
      mkAppN (mkConst ``Closing.Input.retainedHeader) #[input, yes, primitives, reached]
    else reached
  let included ← if route then lambdaTelescope runtimes fun worlds runtime => do
      let_expr headerRouteBaseAt asked _ _ ghost := runtime | throwError "counted runtime"
      mkLambdaFVars worlds (mkApp4 (mkConst ``headerRouteBaseAt_includedOn_retained) asked yes
        (mkApp (mkConst ``Closing.Input.program) input) ghost)
    else do
      let world := mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation
      let heap := mkConst ``CertiLean.Runtime.Heap
      let runtime ← mkAppM ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime
        #[mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.Interface.empty,
          mkApp (mkConst ``Closing.Input.program) input, ids]
      let external := mkConst ``CertiLean.CompCert.V318.Clight.ExternalFunction
      let retained ← withLocalDeclD `external external fun e => do
        mkLambdaFVars #[e] (← mkAppM ``Membership.mem #[mkConst ``Closing.Input.retainedExternals, e])
      pure (.lam `world world (.lam `heap heap (mkApp2
        (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.Interface.IncludedOn.refl) retained runtime)
          .default) .default)
  let base := mkAppN (mkConst ``Closing.Input.retainedUnary)
    #[input, ids, primitives, runtimes, reached, included, yes]
  let .forallE _ lookup _ _ ← inferType base | throwError "entry"
  let some (_, _, rhs) := lookup.eq? | throwError "entry type"
  let val := mkAppN base #[← mkEqRefl rhs, toExpr tag, yes, yes, toExpr before,
    toExpr after, ← mkEqRefl (toExpr (before + (after + 1))),
    dom, dom, enc, enc, fn]
  let .forallE _ claim _ _ ← inferType val | throwError "missing computed"
  let eq ← forallBoundedTelescope claim (some 1) fun xs body => do
    let some (_, _, rhs) := body.eq? | throwError "not equality"
    mkLambdaFVars xs (← mkEqRefl rhs)
  return mkApp val eq

/-- Specialize universe-polymorphic type arguments to Type, the domain of Encoding.
A binder over Sort u requires u = 1. A binder over Type u requires u = 0. -/
private def retainedLevels (info : ConstantInfo) : List Level :=
  let rec sortParameter (name : Name) : Expr → Bool
    | .forallE _ (.sort (.param u)) body _ => name == u || sortParameter name body
    | .forallE _ _ body _ => sortParameter name body
    | _ => false
  info.levelParams.map fun u => if sortParameter u info.type then .one else .zero

/-- Solve erased equality arguments by reduction on the selected constructor.
A constructor whose domain check fails is skipped. -/
private def applyProofs? (fn : Expr) (count : Nat) : MetaM (Option Expr) := do
  let mut app := fn
  for _ in [:count] do
    let .forallE _ dom _ _ ← inferType app | return none
    let some (_, lhs, rhs) := dom.eq? | return none
    unless ← isDefEq lhs rhs do return none
    app := mkApp app (← mkEqRefl rhs)
  return some app

/-- For an inductive operand, select a unary constructor by checking its erased
domain proofs and reducing the original function on its payload. -/
private def projection? (fn dom : Expr) (after : Nat) : MetaM (Option (Nat × Expr × Expr)) := do
  let .const name levels := dom.getAppFn | return none
  let .inductInfo ind ← getConstInfo name | return none
  unless ind.numIndices == 0 && ind.ctors.length > 1 do return none
  for ctor in ind.ctors do
    let .ctorInfo ci ← getConstInfo ctor | continue
    unless ci.numFields == 1 do continue
    let mk := mkAppN (mkConst ctor levels) dom.getAppArgs
    let .forallE _ field _ _ ← inferType mk | continue
    unless ← isDefEq (← inferType field) (mkSort .one) do continue
    let projected? ← withLocalDeclD `x field fun x => do
      let some value ← applyProofs? (mkApp fn (mkApp mk x)) after | return none
      unless ← isDefEq (← inferType value) field do return none
      unless ← isDefEq value x do return none
      return some (← mkLambdaFVars #[x] value)
    if let some projected := projected? then return some (ci.cidx, field, projected)
  return none

/-- A transparent unary return or a projection selected by erased domain proofs.
The Lean function and the selected constructor stay in the total statement. With `route`,
`ns.refines_reached` is the claim of the counted route, whose program has the inline header. -/
def retainedTotal? (f ns : Name) (params : List (Param .impure)) (code : Code .impure)
    (route : Bool := false) : MetaM (Option TotalStatement) := do
  let projecting ← match code with
    | .inc _ _ true _ (.return _) => pure false
    | .let decl (.inc _ _ true _ (.return _)) =>
      let .oproj 0 _ := decl.value | return none
      pure true
    | _ => return none
  let before := (params.takeWhile (·.type.isErased)).length
  let _ :: tail := params.drop before | return none
  unless tail.all (·.type.isErased) do return none
  let reached := ns ++ `refines_reached
  unless (← getEnv).contains reached do return none
  let source := specName (← getEnv) f
  let info ← getConstInfo source
  let fn := mkConst source (retainedLevels info)
  forallBoundedTelescope (← inferType fn) (some before) fun erased ty => do
    unless erased.size == before do return none
    for arg in erased do
      unless ← erasedParameter (← inferType arg) do return none
    let .forallE _ dom cod _ := ty | return none
    let applied := mkAppN fn erased
    let (tag, field, spec) ← if projecting then do
        let some (t, field, proj) ← projection? applied dom tail.length | return none
        pure (some t, field, proj)
      else do
        if cod.hasLooseBVars || !tail.isEmpty then return none
        unless ← isDefEq (← inferType dom) (mkSort .one) do return none
        unless ← isDefEq dom cod do return none
        pure (none, dom, applied)
    withLocalDeclD `encoding (mkApp (mkConst ``Encoding) field) fun enc => do
      let term ← routeProof route (mkConst (ns ++ `input)) reached before tail.length tag
        field enc spec
      let value ← mkLambdaFVars (erased.push enc) term
      let runtime : TotalRuntime := if projecting || route then .headerDispatcher else .dispatcher
      return some { type := ← inferType value, value, scope := ⟨runtime, [.retainedTree], .retainedTree⟩ }

end CertiLean.Tactic.Certify
