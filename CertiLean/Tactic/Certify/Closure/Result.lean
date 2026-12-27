/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Closure.Accumulator

/-!
# Branching on the result of the forwarded call

`caseProof` proves the case of the forwarding route in which the wrapper binds one scalar
constructor, calls its helper and branches on the result (`Closing.Input.LineCalleeReady.caseWrapper`).
The code after the call must make no further direct call (`NoFurtherCalls`: returns, increments,
releases, projections and branches); the locals other than the call result that it projects,
increments or releases without binding them itself are the external roots of the caller frame,
each listed once. The call is checked by the ordinary call validator and the branches by the
counted tails proof (`Counted.tailsReady`) without the premise that closure applications return
constructors; the result goes to `proveAccumulator`.
-/

public meta section

namespace CertiLean.Tactic.Certify.Forward

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Prove the continuation makes no further direct calls. Collect the external
roots needed by projections, increments and releases. A projected local is
introduced in the suffix itself and needs no reference in the caller frame. -/
private partial def continuation (code : Expr) (bound : NameSet) :
    MetaM (Expr × Array Expr) := do
  let add (x : Expr) (xs : Array Expr) : MetaM (Array Expr) := do
    if bound.contains (← Counted.tailsName x) then return xs
    return xs.push x
  match (← Body.kernelWhnf code).getAppFnArgs with
  | (``Code.return, #[_, x]) => return (mkApp (mkConst ``NoFurtherCalls.ret) x, #[])
  | (``Code.inc, #[_, x, n, c, p, k, _]) =>
    let (tail, roots) ← continuation k bound
    return (mkAppN (mkConst ``NoFurtherCalls.inc) #[x, n, c, p, k, tail], ← add x roots)
  | (``Code.dec, #[_, x, n, c, p, o, k, _]) =>
    let (tail, roots) ← continuation k bound
    return (mkAppN (mkConst ``NoFurtherCalls.dec) #[x, n, c, p, o, k, tail], ← add x roots)
  | (``Code.let, #[_, d, k]) =>
    let imp := mkConst ``Purity.impure
    let v := mkApp2 (mkConst ``LetDecl.value) imp d
    let (``LetValue.oproj, #[_, i, x, _]) := (← Body.kernelWhnf v).getAppFnArgs
      | throwError "expected a projection in the continuation"
    let y ← Counted.tailsName (mkApp2 (mkConst ``LetDecl.fvarId) imp d)
    let (tail, roots) ← continuation k (bound.insert y)
    return (mkAppN (mkConst ``NoFurtherCalls.project) #[d, i, x, ← mkEqRefl v, k, tail],
      ← add x roots)
  | (``Code.cases, #[_, cs]) =>
    let rule := mkApp (mkConst ``NoFurtherCalls.branch) cs
    let type := (← inferType rule).bindingDomain!
    let #[_, _, _, _, arms] := (← Body.kernelWhnf cs).getAppArgs
      | throwError "expected alternatives"
    let mut roots := #[]
    let mut proofs := #[]
    for arm in ← Body.listElements (← mkAppM ``Array.toList #[arms]) do
      let (proof, used) ← continuation (← mkAppM ``Alt.getCode #[arm]) bound
      roots := roots ++ used
      proofs := proofs.push (arm, proof)
    return (mkApp rule (← Module.forallMem type.bindingDomain! (← Module.memPredicate type)
      proofs.toList), roots)
  | _ => throwError "unsupported step after the loop"

/-- Instantiate the call-and-cases rule. Reuse the loop's certified runtime,
the ordinary call validator and the ownership checker for the branch bodies.
Each external root occurs once, even if several branches use it. -/
def caseProof (common : Array Expr) (profile table init d args k shape target sameBase pointers
    built : Expr) (xs : Array Expr) : TermElabM Expr := do
  let #[_, _, callees, reads, results, keeps, unreached, shapes, _] := xs
    | throwError "expected the closure loop premises"
  let #[scalarDecl, info, fields, value, scalar, _] := init.getAppArgs
    | throwError "expected a scalar initializer"
  let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) d
  let (free, roots) ← continuation k (({} : NameSet).insert (← Counted.tailsName result))
  let mut seen : NameSet := {}
  let mut frame := #[]
  for root in roots do
    let name ← Counted.tailsName root
    unless seen.contains name do
      seen := seen.insert name
      frame := frame.push root
  let applications ← mkAppM ``countedApplicationsRefine #[callees, reads]
  let objects ← mkAppM ``MatchedApplyClosure.isObject #[results]
  let box ← Term.elabTerm (← `(CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build
    _ _ _ $(← Term.exprToSyntax built))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut proof := mkAppN (mkConst ``Closing.Input.LineCalleeReady.caseWrapper)
    (common ++ #[applications, objects, ← instantiateMVars box, profile, table, scalarDecl, info,
      fields, value, scalar])
  for prove in #[mkDecideProof, mkDecideProof, Counted.reflOfEquation] do
    let type := (← inferType proof).bindingDomain!
    proof := mkApp proof (← prove type)
  proof := mkAppN proof #[d, args, k, ← mkListLit (mkConst ``FVarId) frame.toList, free, shape,
    target]
  for prove in #[Counted.kernelTrueEq "checkCall", Counted.kernelTrueEq "ordinaryCall", mkDecideProof] do
    let type := (← inferType proof).bindingDomain!
    proof := mkApp proof (← prove type)
  let type := (← inferType proof).bindingDomain!
  unless type.isAppOfArity ``ClosureCasesReadyOn 28 do throwError "expected closure cases"
  let a := type.getAppArgs
  -- The continuation grammar excludes closure applications, so checking
  -- the suffix must not introduce a constructor-result premise.
  let onlyForApplications := mkApp (mkConst ``ApplicationsReturnConstructors)
    (mkApp (mkConst ``MatchedApplyClosure) xs[0]!)
  withLocalDeclD `returnsConstructors onlyForApplications fun returnsConstructors => do
  let tail ← Counted.tailsReady
    { parameters := a.extract 0 21 ++ #[a[27]!, a[26]!], self := .anonymous,
      program := a[8]!, certificate := a[7]!, built, spines := a[19]!,
      layer := ← Counted.objectTagLayer a[8]! a[9]! a[7]! built,
      keeps, keepsUnreached := unreached, keepsShapes := shapes, returnsConstructors }
    a[21]! a[22]! k
  if tail.containsFVar returnsConstructors.fvarId! then
    throwError "unexpected closure application after the loop"
  proveAccumulator (mkAppN proof #[tail, sameBase, pointers]) common[3]! applications xs

end CertiLean.Tactic.Certify.Forward
