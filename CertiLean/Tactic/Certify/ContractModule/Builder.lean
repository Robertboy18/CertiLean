/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Contract.Cells
public import CertiLean.Tactic.Certify.ContractModule.Premises

/-!
# The caller of a certified builder

`builderClaim` proves the caller of an `Int` builder from the certified table of its helpers and the validated
rest of its body. It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The claim of a plan with `builder`: the caller, from the certified helper table and the rest of its body
after the call. -/
def builderClaim (request : Request) (plan : Plan) (table : Table) (bodies : Bodies) (names : Names)
    (premises : Premises) : TermElabM (Array (Name × Nat)) := do
    let { hooks, context, header, .. } := request
    let { declarationsE, costs, inputE, first, members, globalsE, counted, drops, statics, reads, .. } := plan
    let { staticsE, cellsE, functionsE, targets, targetNames, .. } := table
    let { claimTheorem, impureDecl, checkedE, refinesName, .. } := names
    let { claimType, arguments, trueE, .. } := premises
    let { costs, .. } := bodies
    let value := table.value
    let declarationOf := mkConst ``Closing.Input.declaration
    let onceNames := (plan.reads.map (·.name)).toArray
    let helper := members[0]!
    let helperDecl := mkApp declarationOf helper.input
    let helperCode := mkApp (mkConst ``Closing.Input.code) helper.input
    let code := mkApp (mkConst ``Closing.Input.code) inputE
    let found := mkApp2 (mkConst ``IntBuilder.find?) (toExpr helper.name) code
    let site := mkApp3 (mkConst ``Option.get [0]) (mkConst ``IntBuilder.Site) found trueE
    let rest := mkApp (mkConst ``IntBuilder.Site.rest) site
    let callArgs := mkApp (mkConst ``builderArgs) site
    let rows := onceNames.toList.zipIdx ++
      (targetNames.toList.zipIdx.filterMap fun (name, i) => name.map (·, i))
    let indices := mkApp (mkConst ``builderIndex) (toExpr rows)
    let program := mkApp (mkConst ``Closing.Input.program) inputE
    let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) program functionsE) (targets program)
    let moduleE := mkApp5 (mkConst ``BodyModule.mk) program functionsE targetsE staticsE
      (← mkListLit (mkApp (mkConst ``OnceTarget) program)
        (← reads.mapM fun read => Once.targetE inputE read))
    let (profile, witness, targetType, targetProof) ←
      withLocalDeclD `entry blockAllocation fun entry =>
      withLocalDeclD `entryHeap heapType fun entryHeap => do
        let (runtime, profile) ← memberRuntimeProfile true header inputE program globalsE
          entry entryHeap false true false none
        let callee ← Module.generatedCalleeE true inputE first.ready program runtime
        let searchContext : Body.SearchContext :=
          { profile, module := moduleE, P := declarationsE, callee, targetNames, onceNames,
            checkNodes := true, counted := true, drops := true }
        let (witness, holes) ← (Body.search searchContext rest).run #[]
        unless holes.isEmpty do throwError "unresolved steps in the builder suffix"
        let w ← Body.witnessExpr witness
        let checked ← mkAppM ``IntBuilder.Site.targetCheck
          #[site, profile, moduleE, declarationsE, callee, indices, mkRawNatLit 0, w]
        return (← mkLambdaFVars #[entry, entryHeap] profile, w,
          ← mkForallFVars #[entry, entryHeap] (← mkEq checked (mkConst ``Bool.true)),
          ← mkLambdaFVars #[entry, entryHeap] trueE)
    let cost ← hooks.addTheorem first.bodyReady targetType targetProof
      "The caller's projections, builder call and retained fields pass the Clight checks."
    let args := arguments ++ #[← mkEqRefl staticsE, trueE]
    let args := args.push (← mkDecideProof (← binderAt claimType args))
    let args := args.push helperDecl
    let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) impureDecl helperDecl checkedE
    let args := args ++ #[mem, helperCode, value helper, site, callArgs]
    let mut proofArgs := args
    for _ in [:3] do
      let some (_, lhs, _) := (← binderAt claimType proofArgs).eq?
        | throwError "expected an equality in the builder site"
      proofArgs := proofArgs.push (← mkEqRefl lhs)
    let proof := mkAppN (mkConst claimTheorem) (proofArgs ++
      #[trueE, moduleE, ← mkEqRefl staticsE, ← mkEqRefl cellsE, indices, mkRawNatLit 0,
        witness, profile, mkConst first.bodyReady])
    let result ← hooks.addTheorem refinesName (← inferType proof) proof
      "The caller refines from well-formed unshared input images with warm cells."
    let reachedName := refinesName.appendAfter "_reached"
    let reached ← mkAppM ``EndToEnd.IntBuilderCallRefines.reached #[mkConst refinesName]
    let costReached ← hooks.addTheorem reachedName (← inferType reached) reached
      "A reached caller memory supplies the reference counts and the arithmetic tie."
    let cold ← ContractCells.addCounted hooks context reads statics [] inputE
    return costs ++ #[(first.bodyReady, cost), (refinesName, result), (reachedName, costReached)] ++ cold

end CertiLean.Tactic.Certify.ContractModule
