/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Calls
public import CertiLean.Tactic.Certify.Verdict.State

/-!
# Step I of the certification decision: the program and its links

`instantiate` adds the program, the function, the declaration (or its parameters), the body and the links of
the `lean.h` functions with a header row under `f.certified`. It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The constants of `f.certified` that the claims are about, for the selected body. -/
def instantiate (selected : Selected) (progress : Progress) : DecisionM (Stated × Progress) := do
  let { f, ns, configName, evaluation, callee, joinSteps, joinCalls, joinShaped, joinShapedCalls, index,
        inputE, .. } := selected
  let push := selected.push
  let recordName := ns ++ `record
  let mut { mark, .. } := progress
  -- I
  let program := mkApp (mkConst ``Closing.Input.program) inputE
  let function := mkApp (mkConst ``Closing.Input.function) inputE
  let params := mkApp (mkConst ``Closing.Input.parameters) inputE
  let declarationValue := mkApp (mkConst ``Closing.Input.declaration) inputE
  let body := mkApp (mkConst ``Closing.Input.code) inputE
  let paramsName := ns ++ if callee || joinSteps || joinCalls || joinShaped then `declaration
    else `params
  let (programE, functionE, paramsE, codeE) ← inPhase "I (instantiation)" do
    addDefinition (ns ++ `program) (← inferType program) program
      s!"The CompCert program assembled from the C file of `{recordName}`, with the \
        checked composite environment of the header of `{configName}`."
    addDefinition (ns ++ `function) (← inferType function) function
      s!"The Clight function of the C definition of `{f}`."
    if callee || joinSteps || joinCalls || joinShaped then
      addDefinition paramsName (← inferType declarationValue) declarationValue
        s!"The impure LCNF declaration of `{f}`."
    else
      addDefinition paramsName (← inferType params) params
        s!"The parameters of the impure LCNF declaration of `{f}`."
    addDefinition (ns ++ `code) (← inferType body) body
      s!"The impure LCNF body of `{f}`."
    return (mkConst (ns ++ `program), mkConst (ns ++ `function), mkConst paramsName,
      mkConst (ns ++ `code))
  push (← StepCost.since mark "instantiation"
    [ns ++ `program, ns ++ `function, paramsName, ns ++ `code])
  mark ← Mark.now
  let refinesName := ns ++ `refines
  let returnsName := ns ++ `returns
  let totalName := ns ++ `total
  -- On the callee and line routes, the call targets include the functions of `lean.h` with a
  -- header row (`Calls.lineHeaders`), linked to the functions of the module or of the
  -- declaration (`f.certified.links`).
  let headers ← if callee || joinCalls || joinShapedCalls then
      inPhase "I (instantiation)" (Calls.lineHeaders evaluation index inputE)
    else pure []
  let linksName := ns ++ `links
  let (linksE, linkedE) ← inPhase "I (instantiation)" (Calls.headerLinks headers)
  unless headers.isEmpty do
    inPhase "I (instantiation)" <|
      addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksE
        s!"The functions of `lean.h` that the bodies of the C file of `{f}` call, with their \
          Clight functions in the lowered file, whose bodies are those of their rows of the \
          header table or of the narrow conversions (`Header.ExternLink`)."
  let headerNames := (headers.map fun header => some header.row.function).toArray
  let headerTargets := fun program functions namesNodup =>
    headers.map (·.target program functions namesNodup)
  let links? := if headers.isEmpty then none else
    some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE)
  return ({ toSelected := selected, programE, functionE, paramsE, codeE, params, body, headers, linksName,
            linksE, linkedE, headerNames, headerTargets, links?, refinesName, returnsName, totalName },
    { progress with mark })

end CertiLean.Tactic.Certify.Verdict
