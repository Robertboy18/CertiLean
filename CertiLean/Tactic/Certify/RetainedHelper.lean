/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Call.Route

/-!
# `Computes` theorems of the other roots of a joint recording

`RetainedHelper.add` extends the certificate of the primary root `primary` of a joint recording
with `Computes` theorems for its other explicit roots `roots`.

* It checks that the `record`, `valid`, `input` and `program` constants of the primary namespace
  belong to this recording, at the `Config.lp64` or `Config.lp64InlineClosure` header. Otherwise it
  throws an error.
* Each distinct root must be a unique row of the recording. Roots that the primary function
  reaches are then left out; each other root needs its explicit declaration, its checked member
  input and a fresh theorem name. Otherwise it throws an error.
* For each other root it derives the theorem by `Calls.computesTheoremAt`. The root's body may call
  only header and external nodes, none of them a recorded definition, and needs a scalar signature
  with a tagged result. The theorem is stated at the dispatcher when there are dispatcher nodes.
* A root without such a derivation is skipped. The axioms of each added theorem must be in
  `Axioms.defaultAllowed`.
-/

public meta section

namespace CertiLean.Tactic.Certify.RetainedHelper

open Lean Meta
open Lean.Elab.Term (TermElabM)
open CertiLean.EmitC
open CertiLean.EndToEnd

private def checkedInput (ns inputName : Name) (index : Nat) (inline : Bool) : MetaM Expr := do
  let .defnInfo info ← getConstInfo inputName | throwError "not a member input: {inputName}"
  let expected := mkAppN (mkConst ``Closing.Input.ofChecks)
    #[mkConst (ns ++ `record), mkConst (ns ++ `evaluation), toExpr inline,
      mkConst (ns ++ `valid), mkConst (ns ++ `checks), mkRawNatLit index]
  unless info.type == mkConst ``Closing.Input && info.value.isApp && info.value.appFn! == expected do
    throwError "{inputName} is not the checked input of joint row {index}"
  return mkConst inputName

private structure Member where
  raw : Name
  index : Nat
  input : Expr
  theoremName : Name

private def leafProof? (evaluation : Evaluation) (member : Member)
    (program nodup : Expr) (headers : List Calls.HeaderNode) (externals : List Calls.ExternalNode)
    (runtime? : Option Expr) : MetaM (Option (Expr × Expr)) := commitWhenSome? do
  let some row := evaluation.definitions[member.index]? | throwError "missing joint row {member.index}"
  let .ok calls := Calls.statementCalls row.lowered.function.body | return none
  let recorded := evaluation.definitions.map (LP64ClightContext.sourceIdentifier ·.definition.name)
  unless calls.all (fun ident => !recorded.contains ident &&
      (headers.any (·.identifier == ident) || externals.any (·.identifier == ident))) do return none
  let .ok signature ← scalarSignatureWith? true member.raw row.declaration.params.toList
      (taggedResult := true) | return none
  let node : Calls.Node := {
    name := member.raw, index := member.index, function := row.lowered.function
    identifier := LP64ClightContext.sourceIdentifier row.definition.name, signature
    input := member.input, computes := member.theoremName, lean := ← Calls.declarationLean member.raw }
  let some pair ← Calls.optionalDerivation
    (Calls.computesTheoremAt program nodup node [] headers externals runtime?) | return none
  return some (← instantiateMVars pair.1, ← instantiateMVars pair.2)

/-- Extend a joint certificate with the independent leaf proofs that can be derived for its
distinct explicit roots. A missing derivation does not invalidate the module certificate. -/
def add (primary : Name) (recording : Recording) (roots : List Name) (result : Certified) :
    TermElabM Certified := commitIfNoEx do
  if roots.isEmpty then return result
  let ns := certileanNamespace (← getEnv) primary
  let .defnInfo stored ← getConstInfo (ns ++ `record) | throwError "missing joint recording"
  let .ok quoted := quoteRecording recording | throwError "cannot quote joint recording"
  unless stored.type == mkConst ``Recording && stored.value == quoted do
    throwError "retained roots do not belong to the certified recording"
  let valid := (← getConstInfo (ns ++ `valid)).type
  unless valid.isAppOfArity ``Evaluation.Valid 3 && valid.getArg! 1 == mkConst (ns ++ `record) &&
      valid.getArg! 2 == mkConst (ns ++ `evaluation) do throwError "unexpected joint validity"
  let inline := valid.getArg! 0 == mkConst ``Config.lp64InlineClosure
  unless inline || valid.getArg! 0 == mkConst ``Config.lp64 do throwError "unsupported joint header"
  let .ok evaluation := evaluate (Config.lp64With inline) recording
    | throwError "joint evaluation failed"
  let names := evaluation.definitions.map (·.declaration.name)
  unless names.count primary == 1 do throwError "not a unique primary {primary}"
  let some parentIndex := names.findIdx? (· == primary) | throwError "missing primary {primary}"
  let some parent := evaluation.definitions[parentIndex]? | throwError "missing primary row"
  let reached := Calls.reachedFunctions evaluation.lowered.definitions
    (LP64ClightContext.sourceIdentifier parent.definition.name)
  let input ← checkedInput ns (ns ++ `input) parentIndex inline
  let .defnInfo jointProgram ← getConstInfo (ns ++ `program) | throwError "missing joint program"
  unless jointProgram.value == mkApp (mkConst ``Closing.Input.program) input do
    throwError "program is not the projection of the primary joint input"
  let mut members : Array Member := #[]
  for raw in roots.eraseDups do
    unless recording.declarationNames.contains raw && names.count raw == 1 do
      throwError "{raw} is not a unique recorded member row"
    let some index := names.findIdx? (· == raw) | throwError "missing {raw}"
    let some row := evaluation.definitions[index]? | throwError "missing row {index}"
    if reached.contains (LP64ClightContext.sourceIdentifier row.definition.name) then continue
    let publicName := specName (← getEnv) raw
    unless (← getEnv).contains publicName do throwError "missing explicit declaration {publicName}"
    let name := Calls.nodeComputesName ns publicName false
    if (← getEnv).contains name then throwError "retained theorem name already exists: {name}"
    if members.any (·.theoremName == name) then throwError "ambiguous retained theorem name: {name}"
    let member ← checkedInput ns (Calls.nodeInputName ns publicName false) index inline
    members := members.push ⟨raw, index, member, name⟩
  if members.isEmpty then return result
  let program := mkConst (ns ++ `program)
  let nodup ← Calls.namesNodup input
  let headers := (← Calls.headerNodes (← Header.headerRows) evaluation
    (Calls.everyIndex evaluation) input) ++ (← Calls.instructionNodes evaluation input)
  let (extra, externals) ← if inline then Calls.dispatcherNodes evaluation input program nodup headers
    else pure ([], [])
  let runtime? := if extra.isEmpty then none else some (mkApp (mkConst ``dispatcher) program)
  let headers := headers ++ extra
  let mut result := result
  for member in members do
    let raw := member.raw
    let name := member.theoremName
    let mark ← Mark.now
    let some (type, proof) ← leafProof? evaluation member program nodup headers
        externals runtime? | continue
    if type.hasMVar || proof.hasMVar || type.hasFVar || proof.hasFVar then
      throwError "open retained proof for {name}"
    let cost ← addCallsTheorem name type proof
      s!"Computation of the independently recorded member `{raw}` in `{ns ++ `program}`."
    let axioms ← Axioms.of name
    unless axioms.all Axioms.defaultAllowed.contains do throwError "unapproved axioms in {name}: {axioms}"
    result := { result with
      axioms := (result.axioms ++ axioms).toList.eraseDups.toArray
      kernelHeartbeats := result.kernelHeartbeats.push (s!"retained {raw}", cost.heartbeats)
      costs := result.costs.push (← StepCost.since mark "retained" [name] cost) }
  return result

end CertiLean.Tactic.Certify.RetainedHelper
