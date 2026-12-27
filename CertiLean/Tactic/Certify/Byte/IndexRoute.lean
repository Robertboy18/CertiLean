/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.TotalNat
public import CertiLean.Tactic.Certify.Byte.IndexProof
public import CertiLean.Tactic.Certify.HeaderRoute

/-!
# The byte-enumeration index route of `certify`

For the constructor index `spec` of a closed fieldless enumeration passed as a byte, implemented by
`root` (taken in `Tactic.Certify.Declaration` when the other routes reject the root and its body
does not box the index), `byteIndexRoute` adds the theorems of `addByteIndexReturns` under
`spec.certified` and `spec.certified.total`, the total correctness claim at every runtime on the
represented inputs with a tagged `Nat` output (`Source.Claim.totalCorrect_of_byteIndexReturns`).
Its principal claim is `spec.certified.refines`, under `Source.Model.ByteTagSound`.
`byteIndexRecordRoute` adds only the recording constants and `refines` (`addByteIndexRefines`),
with no claim about the Lean function of the same name.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta CertiLean.EndToEnd

/-- Certify only the implementation recording. This route does not claim that a Lean
function of the same name in the certifying environment denotes the module's function. -/
def byteIndexRecordRoute (spec root : Name) : DecisionM Certified := do
  let ns := spec ++ `certified
  let mark ← Mark.now
  let theoremName := ns ++ `refines
  let kernel ← inPhase "K (kernel)" <| addByteIndexRefines root (ns ++ `record) ns
  let cost ← StepCost.since mark "byteIndex" [theoremName] kernel
  let axioms ← auditedAxioms [theoremName]
  return {
    fragment := "byteIndex", refines := theoremName, returns? := none, axioms
    kernelHeartbeats := #[("refines", kernel.heartbeats)], costs := #[cost] }

/-- Certify the byte ABI on source inhabitants. The principal claim is the refinement
`f.certified.refines` under the premise that the source primitives satisfy the byte laws
(`Source.Model.ByteTagSound`); total correctness `f.certified.total` and the returned value
`f.certified.returnsValue` hold at every runtime with no premise. -/
def byteIndexRoute (spec root : Name) : DecisionM Certified := do
  let ns := spec ++ `certified
  let mark ← Mark.now
  let refines := ns ++ `refines
  let returned := ns ++ `returnsValue
  let total := ns ++ `total
  let kernel ← inPhase "K (kernel)" <| addByteIndexReturns spec root (ns ++ `record) ns
  let checked ← inPhase "K (kernel)" do
    let proof ← mkAppM ``Source.Claim.totalCorrect_of_byteIndexReturns
      #[mkConst (ns ++ `byteIndexEncoding), mkConst returned]
    let proof ← instantiateMVars proof
    if proof.hasMVar then throwError "unresolved metavariables in the total for {spec}"
    addTheorem total (← inferType proof) proof
      s!"Every execution of the recorded constructor index returns the tagged Nat specified by `{spec}`."
  let cost ← StepCost.since mark "byteIndex" [refines, returned, total]
    { heartbeats := kernel.heartbeats + checked.heartbeats, milliseconds := kernel.milliseconds + checked.milliseconds }
  let axioms ← auditedAxioms [refines, returned, total]
  return {
    fragment := "byteIndex", refines, returns? := none
    returnsValue? := some returned, total? := some total
    totalScope? := some { runtime := .every, inputs := [.scalar], output := .taggedNat }
    axioms, kernelHeartbeats := #[("returnsValue", kernel.heartbeats), ("total", checked.heartbeats)], costs := #[cost] }

end CertiLean.Tactic.Certify
