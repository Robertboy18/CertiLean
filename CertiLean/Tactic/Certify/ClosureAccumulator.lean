/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.PathsTails
import CertiLean.EndToEnd.Closing.ClosureAccumulator

namespace CertiLean.Tactic.Certify.Forward
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open Counted

/-- Check source ownership alongside the existing loop certificate. Only a
constructor assignment changes the tracked root. A return must use that root
and a restart must pass it back in the accumulator position. -/
private partial def returnPath (loop owned borrowed tag : Expr) (room : Nat) (code : Expr) :
    TermElabM Expr := do
  let nil ← mkListLit (mkConst ``FVarId) []
  let start := #[loop, owned, borrowed]
  let basic := start ++ #[tag, mkNatLit room]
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
    let next ← returnPath loop (← mkAppM ``List.erase #[owned, x]) nil tag room k
    return ← letReady ``ReturnLoop.Path.drop start #[x, tag, mkNatLit room, k, c, objects]
      #[] #[mem x] next
  match head.getAppFnArgs with
  | (``Code.return, #[_, x]) =>
    unless (← tailsName x) == (← tailsName tag) do throwError "untracked loop return"
    endPath ``ReturnLoop.Path.ret basic #[mem tag, mkDecideProof]
  | (``Code.cases, #[_, cs]) =>
    let rule := mkAppN (mkConst ``ReturnLoop.Path.branch) (basic.push cs)
    let type := (← inferType rule).bindingDomain!
    let #[_, _, _, _, arms] := (← Body.kernelWhnf cs).getAppArgs | throwError "expected cases"
    let proofs ← (← Body.listElements (← mkAppM ``Array.toList #[arms])).toList.mapM fun arm => do
      return (arm, ← returnPath loop owned borrowed tag room (← mkAppM ``Alt.getCode #[arm]))
    return mkApp rule (← Module.forallMem type.bindingDomain! (← Module.memPredicate type) proofs)
  | (``Code.inc, #[_, x, n, c, _, k, _]) =>
    let .lit (.natVal count) ← Body.kernelWhnf n | throwError "expected a literal increment"
    let more ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.replicate #[n, x], owned]
    let next ← returnPath loop more borrowed tag (room - count) k
    letReady ``ReturnLoop.Path.inc start #[x, tag, mkNatLit (room - count), k, n, c]
      #[] #[sourceProof x owned borrowed, mkDecideProof] next
  | (``Code.let, #[_, d, k]) =>
    let x := mkApp2 (mkConst ``LetDecl.fvarId) imp d
    let v := mkApp2 (mkConst ``LetDecl.value) imp d
    let bind (y : Expr) := start ++ #[y, tag, mkNatLit room, d, k]
    match (← Body.kernelWhnf v).getAppFnArgs with
    | (``LetValue.oproj, #[_, i, y, _]) =>
      let next ← returnPath loop owned (← mkAppM ``List.cons #[x, borrowed]) tag room k
      letReady ``ReturnLoop.Path.project (bind y) #[i] #[]
        #[reflOfEquation, sourceProof y owned borrowed, mkDecideProof] next
    | (``LetValue.unbox, #[_, y, _]) =>
      letReady ``ReturnLoop.Path.unbox (bind y) #[] #[] #[reflOfEquation, mkDecideProof]
        (← returnPath loop owned borrowed tag room k)
    | (``LetValue.ctor, #[_, info, args, _]) =>
      let fields ← argumentLocals args
      let (rest, perm) ← ownedErase owned fields
      let next ← returnPath loop (← mkAppM ``List.cons #[x, rest]) borrowed x room k
      letReady ``ReturnLoop.Path.pack basic
        #[d, k, info, args, ← mkListLit (mkConst ``FVarId) fields, rest] #[]
        #[reflOfEquation, mkDecideProof, reflOfEquation, give perm, mkDecideProof, mkDecideProof] next
    | (``LetValue.fvar, #[_, y, args]) =>
      let fields ← argumentLocals args
      let (rest, perm) ← ownedErase owned (y :: fields)
      let next ← returnPath loop (← mkAppM ``List.cons #[x, rest]) nil tag room k
      letReady ``ReturnLoop.Path.applyClosure (bind y)
        #[args, ← mkListLit (mkConst ``FVarId) fields, rest] #[]
        #[reflOfEquation, reflOfEquation, give perm, mkDecideProof, mkDecideProof, mkDecideProof] next
    | (``LetValue.fap, #[_, _, args, _]) =>
      endPath ``ReturnLoop.Path.restart (basic ++ #[d, args])
        #[reflOfEquation, mem tag, kernelTrueEq "spinesPassed", kernelTrueEq "movedArguments"]
    | _ => throwError "unsupported binding on the accumulator path"
  | _ => throwError "unsupported accumulator path"

/-- The largest sum of the increments `inc x n` on a path of the body `code`: the room one
iteration spends before it returns or restarts. -/
private partial def pathIncrements (code : Expr) : MetaM Nat := do
  let head ← Body.kernelWhnf code
  let mut most := 0
  for next in ← tailsNext head do
    most := max most (← pathIncrements next)
  let (``Code.inc, #[_, _, n, _, _, _, _]) := head.getAppFnArgs | return most
  let .lit (.natVal count) ← Body.kernelWhnf n | throwError "expected a literal increment"
  return count + most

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
entry. The entry room covers the increments of every iteration (`pathIncrements`). The source
loop adds two premises to the loop's (`xs`): applications that keep the counts in range
(`ApplicationsKeepCounts`) and self tail calls from heaps with the entry room. -/
def proveAccumulator (wrapper memberReady applications : Expr) (xs : Array Expr) : TermElabM Expr := do
  let type ← inferType wrapper
  let #[init, _, _, _, globals, _, _, _, member, args, _, _, _, _, _, _, _, apply] :=
      type.getAppArgs | throwError "expected case wrapper"
  let acc ← accumulator member init.getAppArgs[0]! args
  let decl ← mkAppM ``Closing.Input.declaration #[member]
  let body ← mkAppM ``Closing.Input.code #[member]
  let entry ← pathIncrements body
  let restrict ← mkAppM ``Closing.SelfTailCallsFrom
    #[apply, globals, decl, body, mkApp (mkConst ``Closing.HeapCountsFit) (mkNatLit entry)]
  let keepsCounts := mkApp (mkConst ``ApplicationsKeepCounts)
    (mkApp (mkConst ``MatchedApplyClosure) xs[0]!)
  withLocalDeclD `counts keepsCounts fun counts => do
  withLocalDeclD `restart restrict fun more => do
    let mut proof ← mkAppM ``CaseWrapperRefines.accumulator
      #[wrapper, memberReady, applications, xs[5]!, xs[7]!, counts, more, acc]
    for prove in #[mkDecideProof, mkDecideProof, mkDecideProof, kernelTrueEq "initial accumulator"] do
      proof := mkApp proof (← prove (← inferType proof).bindingDomain!)
    let #[loop, owned, borrowed, tag, _, _] := (← inferType proof).bindingDomain!.getAppArgs
      | throwError "expected an accumulator path"
    let path ← returnPath loop owned borrowed tag entry body
    mkLambdaFVars (xs ++ #[counts, more]) (mkApp proof path)

/-- Reuse the checked wrapper theorem at its entry room, the literal that `proveAccumulator`
computed (`pathIncrements`), which is reduced to decide the count bound. -/
def accumulatorRoots? (wrapper : Expr) : MetaM (Option Expr) := do
  forallTelescope (← inferType wrapper) fun xs claim => do
    unless claim.isAppOfArity ``AccumulatorWrapperRefines 13 do return none
    let .lit (.natVal room) ← Body.kernelWhnf claim.getAppArgs[11]! | return none
    let some fits := roomFits? (some (mkNatLit room)) | return none
    let roots ← mkAppM ``AccumulatorWrapperRefines.roots #[mkAppN wrapper xs, fits]
    return some (← mkLambdaFVars xs roots)

end CertiLean.Tactic.Certify.Forward
