/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.OfBitVecCalls
import LeanCodegenTest.Header.FilteredHeader

/-!
# The rule of the `ofBitVec` selection of the contract route

`Calls.ofBitVecNodes` selects a kind exactly when the lowered file defines its internal
`lean_uintN_of_nat_mk`, the unsigned `ofNat` node of the kind and the internal `lean_dec` at the
identifiers `Calls.ofBitVecDecIdentifiers?`, and the body of `lean_uintN_of_nat_mk` calls those
two; none at the inline-closure header. At `ofBits` (`LeanCodegenTest.Header.FilteredHeader`, the
filtered input `Closing.Input.ofDefinedChecks` of a unit that defines `lean_dec`) it selects
`uint8` alone, with the name `UInt8.ofBitVec`, and the kernel checks the slices of the selection
(`Contract.OfBitVec.OfBitVecSlice` at every selected kind) and the lookup of
`Contract.OfBitVec.ofBitVecFunctions` at `UInt8.ofBitVec`.

The negative tests: no kind at the inline-closure header, none when the lowered file does not
define `lean_dec`, none without the `ofNat` node of the kind; the selection is `false` at every
other kind, and the kernel rejects the lookup at another function (the `ofNat` function).
-/

namespace LeanCodegenTest.Header.OfBitVecSelection

open Lean Meta
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen.Calls

/-- The evaluation of `ofBits` under `Config.lp64` and the input of `FilteredHeader`. -/
def ofBitsEvaluation : MetaM (Evaluation × Expr) := do
  let recording ← LeanCodegen.Tactic.Codegen.evalRecording
    ``LeanCodegenTest.Header.FilteredHeader.ofBits.codegen.record
  let .ok evaluation := evaluate Config.lp64 recording
    | throwError "the evaluation of ofBits fails"
  return (evaluation, mkConst ``LeanCodegenTest.Header.FilteredHeader.ofBitsInput)

/-- The kinds (constructor indices) of `nodes` and their names. -/
def summary (nodes : List OfBitVecNode) : String :=
  s!"{nodes.map (·.kind.ctorIdx)} {nodes.map (·.names)}"

/-- The kernel's verdict on `declaration`, without adding it. -/
def kernel (declaration : Declaration) : MetaM String := do
  match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
  | .ok _ => return "accepted"
  | .error _ => return "rejected"

/--
info: selected: [0] [[UInt8.ofBitVec]]
---
info: inline: [] []
---
info: without lean_dec: [] []
---
info: without the ofNat node: [] []
-/
#guard_msgs in
run_meta do
  let (evaluation, input) ← ofBitsEvaluation
  let ofNat ← ofNatNodes evaluation input false
  logInfo m!"selected: {summary (← ofBitVecNodes evaluation input false ofNat)}"
  logInfo m!"inline: {summary (← ofBitVecNodes evaluation input true ofNat)}"
  let some decIds := ofBitVecDecIdentifiers? | throwError "no lean_dec identifiers"
  let withoutDec : Evaluation := { evaluation with
    lowered := { evaluation.lowered with
      definitions := evaluation.lowered.definitions.filter (·.1 != decIds.dec) } }
  logInfo m!"without lean_dec: {summary (← ofBitVecNodes withoutDec input false ofNat)}"
  logInfo m!"without the ofNat node: {summary (← ofBitVecNodes evaluation input false [])}"

/--
info: slices: accepted
---
info: lookup UInt8.ofBitVec: accepted
---
info: lookup at the ofNat function: rejected
---
info: unselected kinds: accepted
-/
#guard_msgs in
run_meta do
  let (evaluation, input) ← ofBitsEvaluation
  let nodes ← ofBitVecNodes evaluation input false (← ofNatNodes evaluation input false)
  let some node := nodes.head? | throwError "no node"
  let program := mkApp (mkConst ``Closing.Input.program) input
  let namesNodup ← mkAppOptM ``Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) input]
  let (selected, ids, mk, _, slices) ← ofBitVecSelection nodes program namesNodup
  let slicesType ← instantiateMVars (← inferType slices)
  let slicesDecl : Declaration := .thmDecl
    { name := `LeanCodegenTest.Header.OfBitVecSelection.slices, levelParams := [],
      type := slicesType, value := slices }
  logInfo m!"slices: {← kernel slicesDecl}"
  let lookup := mkAppN
    (mkConst ``LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecFunctions)
    #[selected, ids, mk, toExpr node.kind.ofBitVecName]
  let lookupAt (function : Clight.Function) : MetaM Declaration := do
    let value := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.Function) (quote function)
    return .thmDecl { name := `LeanCodegenTest.Header.OfBitVecSelection.lookup, levelParams := [],
                      type := ← mkEq lookup value, value := ← mkEqRefl value }
  logInfo m!"lookup {node.kind.ofBitVecName}: {← kernel (← lookupAt node.function)}"
  logInfo m!"lookup at the ofNat function: {← kernel (← lookupAt node.ofNat.function)}"
  -- `selected` is `false` at every kind but `uint8`
  let others := [LeanCodegen.Source.ScalarKind.uint16, .uint32, .uint64, .usize].map fun kind =>
    mkApp selected (quoteScalarKind kind)
  let type ← others.foldrM (init := mkConst ``True) fun e rest => do
    mkAppM ``And #[← mkEq e (mkConst ``Bool.false), rest]
  let proof ← others.foldrM (init := mkConst ``True.intro) fun _ rest => do
    mkAppM ``And.intro #[← mkEqRefl (mkConst ``Bool.false), rest]
  let unselected : Declaration := .thmDecl
    { name := `LeanCodegenTest.Header.OfBitVecSelection.unselected, levelParams := [], type,
      value := proof }
  logInfo m!"unselected kinds: {← kernel unselected}"

end LeanCodegenTest.Header.OfBitVecSelection
