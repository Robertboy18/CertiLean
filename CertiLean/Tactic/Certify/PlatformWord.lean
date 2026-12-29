/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Call.Graph
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-! # Scalar calls with a target-width condition

A scalar wrapper may use a header proved only on a 64-bit target.
The same call derivation works with the target equation in scope.
It becomes an explicit hypothesis of the source theorem, and does
not change the C signature or restrict its arguments.
-/

public meta section

namespace CertiLean.Tactic.Certify.PlatformWord

open Lean Meta Compiler.LCNF EndToEnd EmitC

/-- Fill only the width hypotheses present in the registered theorem. -/
private def supply (width : Expr) (node : Calls.HeaderNode) : MetaM Calls.HeaderNode := do
  let decl ← getConstInfo node.row.computes
  forallTelescope decl.type fun xs _ => do
    for x in xs do
      let binder ← x.fvarId!.getDecl
      if Header.isPlatformPremise binder.type then
        return { node with premises := (binder.userName, fun _ => pure width) :: node.premises }
    return node

/-- Run after the unconditional rules. Check the same actual call and
source equation, including any intermediate operations of the body. -/
def total (spec : Name) (recording : Recording) (d : Decl .impure)
    (result : Certified) : DecisionM Certified := do
  unless d.params.any (fun p => (LeanScalar.row .usize).fitsImpure p.type) do return result
  let .ok signature ← scalarSignatureWith? true spec d.params.toList | return result
  withObjectTotal spec result "platformTotal" (signature.scope .every) do
    let ns := spec ++ `certified
    let input := mkConst (ns ++ `input)
    let inline ← isDefEq (mkApp (mkConst ``Closing.Input.inlineClosure) input) (mkConst ``Bool.true)
    let config := if inline then Config.lp64InlineClosure else Config.lp64
    let .ok e := evaluate config recording | throwError "could not lower the word operations"
    let some index := e.definitions.findIdx? (·.declaration.name == d.name)
      | throwError "no definition for {d.name}"
    let headers ← Calls.headerNodes (← Header.headerRows) e [index] input
    let .ok node ← Calls.nodeOf? ns e index index | throwError "no scalar signature for {d.name}"
    let program := mkApp (mkConst ``Closing.Input.program) input
    let nodup ← Calls.namesNodup input
    let width ← mkEq (mkConst ``System.Platform.numBits) (mkRawNatLit 64)
    let proof ← withLocalDeclD `width width fun h => do
      let headers ← headers.mapM fun n => do return ← supply h n
      let (_, run) ← Calls.computesTheorem program nodup node [] headers
      unless run.containsFVar h.fvarId! do throwError "no target-width premise in the call"
      let claim ← Calls.silentTotal program node node.functionE node.signature.fn (mkApp run)
      mkLambdaFVars #[h] claim
    addTheorem (ns ++ `total) (← inferType proof) proof
      s!"On 64-bit targets the C function computes {spec} at every represented input."

end CertiLean.Tactic.Certify.PlatformWord
