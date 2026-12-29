/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.StoredCall
public meta import CertiLean.EndToEnd.Evaluation.StoredCall
public import CertiLean.Tactic.Certify.Arithmetic.TotalRoute
public import CertiLean.Tactic.Certify.CallArguments

/-!
# Arithmetic with a constant in a once cell

Recover the second operand from the checked initialization theorem. The
kernel checks its tag, the entire wrapper, the header and the equation on
the original source arguments. No unfolding of the initializer is trusted.
-/

public meta section

namespace CertiLean.Tactic.Certify.Stored
open Lean Meta Elab Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.EndToEnd

/-- Read the stored word as a signed tagged integer. Both the small range
and re-encoding to exactly the value in the theorem are checked below. -/
private def operand (site : Expr) (name : Name) (closed : Expr) : MetaM (Expr × Expr) := do
  let t ← inferType closed
  unless t.isAppOfArity ``ContractOnceClosedCellRuns 10 do
    throwError "expected a checked once initializer"
  let a := t.getAppArgs
  let cell := (mkApp a[5]! (toExpr name)).headBeta
  unless cell.isAppOfArity ``CertiLean.Runtime.Value.tagged 1 do
    throwError "the stored operand is a heap object"
  let some n ← getNatValue? cell.appArg! | throwError "unknown integer payload"
  let c := toExpr (Int32.ofNat n).toInt
  let tag := mkApp (mkConst ``Source.Model.intPayload) c
  let start := mkAppN (mkConst ``StoredCall.installed)
    (#[a[1]!, site, tag, a[0]!] ++ a.extract 2 a.size ++ #[closed, toExpr name])
  let .forallE _ member _ _ ← inferType start | throwError "missing cell membership"
  return (c, mkApp2 start (← mkDecideProof member) (← mkEqRefl cell))

/-- Match a wrapper and its external calls in the program in which its
initialization proof was checked. Only the first operand is a parameter. -/
private def add (spec root : Name) (recording : Recording) (k : IntArithClight.Kind)
    (closed : Expr) : Term.TermElabM KernelCost := do
  let ns := spec ++ `certified
  let inline ← Direct.inlineHelpers ns
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "cannot lower the arithmetic wrapper"
  let some target := e.definitions.find? (·.declaration.name == root) | throwError "missing root"
  let .code code := target.declaration.value | throwError "expected a body"
  let some read := Once.onceRead? e.functions code | throwError "no operand read"
  let id := LP64ClightContext.sourceIdentifier target.definition.name
  let some (.function (.internal fn)) := e.lowered.definitions.lookup id | throwError "missing wrapper"
  let some site := Scale.site? fn read | throwError "unexpected wrapper body"
  let (c, init) ← operand site read.name closed
  let input := mkConst (ns ++ `input)
  let names ← Calls.namesNodup input
  let some (_, once) ← Calls.dispatcherMember? e input (LP64ClightContext.sourceIdentifier read.once)
    | throwError "no once helper"
  let ready ← Scale.readyProof e input (mkConst (ns ++ `program)) (mkConst (ns ++ `function)) site k once
  let some node ← Calls.intArithNode? e input names inline k | throwError "no arithmetic slice"
  let slice ← if k.builds then mkAppM ``Header.IntArithRun.Slice.toSliceCore #[node.slice]
    else pure node.slice
  let _ :: fs := Calls.reachedFunctions (Calls.dispatcherDefinitions e) id
    | throwError "missing entry in the reachable call graph"
  let ty := mkConst ``Int
  let small ← mkDecideProof (mkApp (mkConst ``Source.Model.IntSmall) c)
  let checked ← mkEqRefl (mkConst ``Bool.true)
  Direct.add spec 1 #[0] ty fun fields value => do
    let (view, inj) ← Direct.resultView ty value
    let proof := mkAppN (mkConst ``StoredCall.signed)
      #[site, input, ← inferType value, toExpr fs, ready.getArg! 4, Calls.quoteIntKind k,
        checked, checked, ready, ← mkEqRefl (mkApp (mkConst ``ClightSemantics.functionType)
          (mkApp (mkConst ``Header.IntArithRun.lp64Function) (Calls.quoteIntKind k))),
        slice, c, small, init, fields[0]!, view, inj, value]
    Direct.agree proof

/-- Keep the original initializer and any bounded dispatcher theorem.
Publish an additional source theorem on unrestricted integer arguments. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let closed := spec ++ `certified.refines_initial_closed
  unless (← getEnv).contains closed do return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let .code (.let _ call@(.let _ (.return _))) := d.value | return result
  let some (k, _) := Calls.intArithCall? call | return result
  withObjectTotal spec result "storedTotal"
    { runtime := .chosen, inputs := [.storedInteger], output := .integer }
    (add spec root recording k (mkConst closed))

end CertiLean.Tactic.Certify.Stored
