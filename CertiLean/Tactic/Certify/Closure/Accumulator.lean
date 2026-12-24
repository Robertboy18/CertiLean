/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Paths.Tails
import CertiLean.EndToEnd.Closing.Closure.Accumulator

/-!
# The accumulator proof of the forwarding route

When a wrapper branches on the result of its helper (`caseProof`), the helper is a loop whose
accumulator parameter the wrapper initializes with a scalar constructor. `proveAccumulator`
discharges the source return condition of the case-wrapper theorem by
`CaseWrapperRefines.accumulator`: it finds the loop parameter that receives the scalar
(`accumulator`), takes as entry room the largest sum of the literal increments on a path of one
iteration of the helper body (`pathIncrements`), adds the premises `ApplicationsKeepCounts` for the
closure applications and `Closing.SelfTailCallsFrom` for self tail calls from heaps whose counts fit
that room, and checks the helper body as a `ReturnLoop.Path` (`returnPath`): only a constructor
binding changes the tracked result, a return must return it and a restart must pass it back at the
accumulator position, with ownership tracked through releases, increments, projections, unboxing
and closure applications. `accumulatorRoots?` gives the roots form of the resulting theorem
(`AccumulatorWrapperRefines.roots`) at its literal room.
-/

namespace CertiLean.Tactic.Certify.Forward
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open Counted

/-- Check source ownership alongside the existing loop certificate. Only a
constructor assignment changes the tracked root. A return must use that root
and a restart must pass it back in the accumulator position. -/
private partial def returnPath (loop owned borrowed tag : Expr) (code : Expr) :
    TermElabM Expr := do
  let nil ← mkListLit (mkConst ``FVarId) []
  let start := #[loop, owned, borrowed]
  let basic := start.push tag
  let imp := mkConst ``Purity.impure
  let give (p : Expr) : Expr → MetaM Expr := fun _ => pure p
  let mem (x : Expr) : Expr → MetaM Expr := fun _ => do
    let some h ← memberProof x owned | throwError "return path uses an unowned local"
    return h
  let endPath (ctor : Name) (args : Array Expr) (proofs : Array (Expr → MetaM Expr)) := do
    let mut proof := mkAppN (mkConst ctor) args
    for close in proofs do
      proof := mkApp proof (← close (← inferType proof).bindingDomain!)
    return proof
  let head ← Body.kernelWhnf code
  if let some (.decrement x c objects k, _) ← releaseStep? head then
    let next ← returnPath loop (← mkAppM ``List.erase #[owned, x]) nil tag k
    return ← letReady ``ReturnLoop.Path.drop start #[x, tag, k, c, objects]
      #[] #[mem x] next
  match head.getAppFnArgs with
  | (``Code.return, #[_, x]) =>
    unless (← tailsName x) == (← tailsName tag) do throwError "untracked loop return"
    endPath ``ReturnLoop.Path.ret basic #[mem tag]
  | (``Code.cases, #[_, cs]) =>
    let rule := mkAppN (mkConst ``ReturnLoop.Path.branch) (basic.push cs)
    let type := (← inferType rule).bindingDomain!
    let #[_, _, _, _, arms] := (← Body.kernelWhnf cs).getAppArgs | throwError "expected cases"
    let proofs ← (← Body.listElements (← mkAppM ``Array.toList #[arms])).toList.mapM fun arm => do
      return (arm, ← returnPath loop owned borrowed tag (← mkAppM ``Alt.getCode #[arm]))
    return mkApp rule (← Module.forallMem type.bindingDomain! (← Module.memPredicate type) proofs)
  | (``Code.inc, #[_, x, n, c, _, k, _]) =>
    let more ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.replicate #[n, x], owned]
    let next ← returnPath loop more borrowed tag k
    letReady ``ReturnLoop.Path.inc start #[x, tag, k, n, c]
      #[] #[sourceProof x owned borrowed, mkDecideProof] next
  | (``Code.let, #[_, d, k]) =>
    let x := mkApp2 (mkConst ``LetDecl.fvarId) imp d
    let v := mkApp2 (mkConst ``LetDecl.value) imp d
    let bind (y : Expr) := start ++ #[y, tag, d, k]
    match (← Body.kernelWhnf v).getAppFnArgs with
    | (``LetValue.oproj, #[_, i, y, _]) =>
      let next ← returnPath loop owned (← mkAppM ``List.cons #[x, borrowed]) tag k
      letReady ``ReturnLoop.Path.project (bind y) #[i] #[]
        #[reflOfEquation, sourceProof y owned borrowed, mkDecideProof] next
    | (``LetValue.unbox, #[_, y, _]) =>
      letReady ``ReturnLoop.Path.unbox (bind y) #[] #[] #[reflOfEquation, mkDecideProof]
        (← returnPath loop owned borrowed tag k)
    | (``LetValue.ctor, #[_, info, args, _]) =>
      let fields ← argumentLocals args
      let (rest, perm) ← ownedErase owned fields
      let next ← returnPath loop (← mkAppM ``List.cons #[x, rest]) borrowed x k
      letReady ``ReturnLoop.Path.pack basic
        #[d, k, info, args, ← mkListLit (mkConst ``FVarId) fields, rest] #[]
        #[reflOfEquation, mkDecideProof, reflOfEquation, give perm, mkDecideProof] next
    | (``LetValue.fvar, #[_, y, args]) =>
      let fields ← argumentLocals args
      let (rest, perm) ← ownedErase owned (y :: fields)
      let next ← returnPath loop (← mkAppM ``List.cons #[x, rest]) nil tag k
      letReady ``ReturnLoop.Path.applyClosure (bind y)
        #[args, ← mkListLit (mkConst ``FVarId) fields, rest] #[]
        #[reflOfEquation, reflOfEquation, give perm, mkDecideProof, mkDecideProof] next
    | (``LetValue.fap, #[_, _, args, _]) =>
      endPath ``ReturnLoop.Path.restart (basic ++ #[d, args])
        #[reflOfEquation, mem tag, kernelTrueEq "spinesPassed", kernelTrueEq "movedArguments"]
    | _ => throwError "unsupported binding on the accumulator path"
  | _ => throwError "unsupported accumulator path"

/-- Find the loop parameter initialized by the scalar write. The source
certificate checks the same position at every restart. -/
private def accumulator (member init args : Expr) : MetaM Expr := do
  let decl ← mkAppM ``Closing.Input.declaration #[member]
  let params ← Body.listElements (← mkAppM ``Array.toList
    #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[decl]]])
  let locals ← argumentLocals args
  let name ← tailsName (mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) init)
  for (p, x) in params.zip locals.toArray do
    if (← tailsName x) == name then return ← mkAppM ``Param.fvarId #[p]
  throwError "no accumulator initialized by the caller"

/-- Replace the source postcondition with the checked loop derivation and joint ownership at
entry. The loop adds no premise to the wrapper's (`xs`): its certificate tracks ownership only,
under every count law of the closure applications. -/
def proveAccumulator (wrapper memberReady applications : Expr) (xs : Array Expr) : TermElabM Expr := do
  let type ← inferType wrapper
  let #[init, _, _, _, _, _, _, member, args, _, _, _, _, _, _, _, _] :=
      type.getAppArgs | throwError "expected case wrapper"
  let acc ← accumulator member init.getAppArgs[0]! args
  let body ← mkAppM ``Closing.Input.code #[member]
  let mut proof ← mkAppM ``CaseWrapperRefines.accumulator
    #[wrapper, memberReady, applications, xs[5]!, xs[7]!, acc]
  for prove in #[mkDecideProof, mkDecideProof, kernelTrueEq "initial accumulator"] do
    proof := mkApp proof (← prove (← inferType proof).bindingDomain!)
  let #[loop, owned, borrowed, tag, _] := (← inferType proof).bindingDomain!.getAppArgs
    | throwError "expected an accumulator path"
  let path ← returnPath loop owned borrowed tag body
  mkLambdaFVars xs (mkApp proof path)

/-- Reuse the checked wrapper theorem at the room of its entry claim, a literal, which is reduced
to decide the count bound. -/
def accumulatorRoots? (wrapper : Expr) : MetaM (Option Expr) := do
  forallTelescope (← inferType wrapper) fun xs claim => do
    unless claim.isAppOfArity ``AccumulatorWrapperRefines 13 do return none
    let .lit (.natVal room) ← Body.kernelWhnf claim.getAppArgs[11]! | return none
    let some fits := roomFits? (some (mkNatLit room)) | return none
    let roots ← mkAppM ``AccumulatorWrapperRefines.roots #[mkAppN wrapper xs, fits]
    return some (← mkLambdaFVars xs roots)

end CertiLean.Tactic.Certify.Forward
