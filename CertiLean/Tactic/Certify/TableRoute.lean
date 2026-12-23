/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.ByteArrayClosing
import CertiLean.Tactic.Certify.ByteWriteClosing
import CertiLean.Tactic.Certify.FloatClosing
import CertiLean.Tactic.Certify.IPClosing
import CertiLean.Tactic.Certify.NumberClosing
import CertiLean.Tactic.Certify.ContractModule
import CertiLean.Tactic.Certify.DispatcherNodes
import CertiLean.Tactic.Certify.ExactClosing

/-!
# Selecting and checking calls of a single table

A body whose unresolved calls all belong to one table is checked under that table's profile.
The same row supplies the program checks, runtime and closing theorem. The kernel checks
the resulting proof against the generated program, including every definition lookup.
-/

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header

/-- Apply a slice theorem to its lookup equalities. The unbox lookup also supplies
the choice of header, which is checked together with the other definitions. -/
private def sliceProof (lemmaName : Name) (program nodup inlineE : Expr) : MetaM Expr := do
  let lemmaE := mkApp2 (mkConst lemmaName) program nodup
  forallTelescope (← inferType lemmaE) fun fields _ => do
    let proofs ← fields.mapM fun field => do
      let type ← inferType field
      let_expr Exists α p := type | Calls.reflProof type
      let lookup := (mkApp p inlineE).headBeta
      return mkApp4 (mkConst ``Exists.intro [1]) α p inlineE (← Calls.reflProof lookup)
    return mkAppN lemmaE proofs

/-- A header function is absent or it has the dependencies required by its slice.
When the body itself is part of the condition, check that lookup as well. A prediction
from the evaluated translation unit decides which proof to build. -/
private def checkedSlice (evaluation : Evaluation) (input program nodup : Expr)
    (checked member slice : Name) (symbol : String) : MetaM Expr := do
  let target := mkApp2 (mkConst checked) program (mkConst member)
  let_expr Or absent present := ← unfoldDefinition target
    | throwError "unexpected definition check at {symbol}"
  unless evaluation.lowered.definitions.any (·.1 == LP64ClightContext.sourceIdentifier symbol) do
    return mkApp3 (mkConst ``Or.inl) absent present (← Calls.reflProof absent)
  let inlineE := mkApp (mkConst ``Closing.Input.inlineClosure) input
  let dependencies ← sliceProof slice program nodup inlineE
  let proof ← match_expr present with
    | And body required =>
        pure (mkApp4 (mkConst ``And.intro) body required (← Calls.reflProof body) dependencies)
    | _ => pure dependencies
  return mkApp3 (mkConst ``Or.inr) absent present proof

/-- Check the exact quotients independently. A unit may define just one of them. -/
private def exactChecks (evaluation : Evaluation) (input program nodup : Expr) : TermElabM Expr := do
  let check := checkedSlice evaluation input program nodup ``DivExact.Checked
  return mkApp3 (mkConst ``DivExact.Checks.mk) program
    (← check ``Source.Model.ExactOp.nat ``NatDivExact.Slice.of_lookups Source.Model.ExactOp.nat.symbol)
    (← check ``Source.Model.ExactOp.int ``IntDivExact.Slice.of_lookups Source.Model.ExactOp.int.symbol)

/-- Check the signed and unsigned helper sets independently. -/
private def numberChecks (evaluation : Evaluation) (input program nodup : Expr) : TermElabM Expr := do
  return mkApp4 (mkConst ``Number.Checks.mk) program
    (← tableExternals ``Number.Externals ``Source.Model.NumberOp program)
    (← checkedSlice evaluation input program nodup ``Number.Checked ``Source.Model.NumberOp.ofNatLT
      ``Number.of_lookups Source.Model.NumberOp.ofNatLT.symbol)
    (← checkedSlice evaluation input program nodup ``Number.Checked ``Source.Model.NumberOp.toInt
      ``Number.int64_of_lookups Source.Model.NumberOp.toInt.symbol)

/-- The declarations required to close the standalone table selected by the body search. -/
structure TableRoute where
  op : Name
  runtime : Name
  profile : Name
  claim : Name
  closing : Name
  check : Evaluation → Expr → Expr → Expr → TermElabM Expr
  calls : String
  model : String
  tie : String

/-- Select the matching runtime, validator profile, definition checks and refinement claim.
All rows close the same kind of proof over a declaration whose name is outside the table. -/
def TableRoute.of : Body.ExternTable → TableRoute
  | .nat => {
      op := ``Source.Model.NatCallOp
      runtime := ``EndToEnd.natCallRuntime
      profile := ``BodyProfile.natCall
      claim := ``EndToEnd.NatCallRefines
      closing := ``Closing.Input.CalleeEntryReady.natCallRefines
      check := fun _ _ program _ => natExternals program
      calls := "the calls of the exported `Nat` runtime functions"
      model := "the calls of the table"
      tie := "the MPZ tie" }
  | .runtime .bytes => {
      op := ``Source.Model.ByteArrayOp
      runtime := ``EndToEnd.byteArrayCallRuntime
      profile := ``BodyProfile.byteArrayCall
      claim := ``EndToEnd.ByteArrayCallRefines
      closing := ``Closing.Input.CalleeEntryReady.byteArrayCallRefines
      check := fun _ _ program _ =>
        tableExternals ``ByteArrayCall.Externals ``Source.Model.ByteArrayOp program
      calls := "the reads of a byte array"
      model := "the reads"
      tie := "the MPZ tie and the byte array tie" }
  | .runtime .floats => {
      op := ``Source.Model.FloatOp
      runtime := ``EndToEnd.floatCallRuntime
      profile := ``BodyProfile.floatCall
      claim := ``EndToEnd.FloatCallRefines
      closing := ``Closing.Input.CalleeEntryReady.floatCallRefines
      check := fun _ _ program _ =>
        tableExternals ``FloatCall.Externals ``Source.Model.FloatOp program
      calls := "the reads of a float array"
      model := "binary64 reads"
      tie := "the MPZ tie and the scalar array tie" }
  | .runtime .ip => {
      op := ``Source.Model.IPOp
      runtime := ``EndToEnd.ipRuntime
      profile := ``BodyProfile.ip
      claim := ``EndToEnd.IPRefines
      closing := ``Closing.Input.CalleeEntryReady.ipRefines
      check := fun _ _ program _ =>
        tableExternals ``IPCall.Externals ``Source.Model.IPOp program
      calls := "the IP address conversions"
      model := "the address parser and printer"
      tie := "the address and string representations" }
  | .runtime .writes => {
      op := ``Source.Model.ByteWriteOp
      runtime := ``EndToEnd.byteWriteRuntime
      profile := ``BodyProfile.byteWrite
      claim := ``EndToEnd.ByteWriteRefines
      closing := ``Closing.Input.CalleeEntryReady.byteWriteRefines
      check := fun _ _ program _ =>
        tableExternals ``ByteWrite.Externals ``Source.Model.ByteWriteOp program
      calls := "byte array writes"
      model := "byte array reads and writes"
      tie := "the byte array tie, counts and storage permissions" }
  | .runtime .numbers => {
      op := ``Source.Model.NumberOp
      runtime := ``EndToEnd.numberCallRuntime
      profile := ``BodyProfile.numberCall
      claim := ``EndToEnd.NumberCallRefines
      closing := ``Closing.Input.CalleeEntryReady.numberCallRefines
      check := numberChecks
      calls := "the integer conversions, the trailing-zero count and the hash functions"
      model := "the calls of the table"
      tie := "the MPZ tie, with count agreement for consuming calls" }
  | .exacts => {
      op := ``Source.Model.ExactOp
      runtime := ``EndToEnd.exactRuntimeAt
      profile := ``BodyProfile.exactAt
      claim := ``EndToEnd.ExactCallRefines
      closing := ``Closing.Input.CalleeEntryReady.checkedExactRefines
      check := exactChecks
      calls := "the exact quotients of `Nat` and `Int`"
      model := "exact division on divisible inputs"
      tie := "the MPZ tie at the caller's word ghost" }

/-- Remove the count condition only with a checked negative lookup.
This applies to both a single function and a list of local callees. -/
def TableRoute.borrowed (route : TableRoute) (evaluation : Evaluation)
    (program declarations function declaration code ids claim proof : Expr) :
    MetaM (Expr × Expr) := do
  if route.op != ``Source.Model.NumberOp || evaluation.lowered.definitions.any
      (·.1 == LP64ClightContext.sourceIdentifier Source.Model.NumberOp.negSucc.symbol) then
    return (claim, proof)
  let args := #[program, declarations, function, declaration, code, ids]
  let close := mkAppN (mkConst ``EndToEnd.borrowedNumbersRefine) args
  let .forallE _ absent _ _ ← inferType close | throwError "missing number lookup"
  return (mkAppN (mkConst ``EndToEnd.BorrowedNumbersRefine) args,
    mkApp2 close (← Calls.reflProof absent) proof)

/-- The first unresolved call can hide a write in its continuation. Use the larger
table only if the body contains a write. Pure reads retain their original claim. -/
def TableRoute.ofBody? (holes : List (Compiler.LCNF.Code .impure))
    (code : Compiler.LCNF.Code .impure) : Option TableRoute := do
  let table ← Body.ExternTable.ofHoles? holes
  if table == .runtime .bytes && (Module.codeCalls code).any
      (fun name => Body.ExternTable.ofName? name == some (.runtime .writes)) then
    return of (.runtime .writes)
  return of table

end CertiLean.Tactic.Certify.Verdict
