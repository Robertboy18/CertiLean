/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Array.MarkCalls
public import CertiLean.Tactic.Certify.Byte.ArrayClosing
public import CertiLean.Tactic.Certify.Byte.WriteClosing
public import CertiLean.Tactic.Certify.Calls.Name
public import CertiLean.Tactic.Certify.Calls.Owner
public import CertiLean.Tactic.Certify.Calls.Panic
public import CertiLean.Tactic.Certify.Calls.Promise
public import CertiLean.Tactic.Certify.Calls.Ref
public import CertiLean.Tactic.Certify.Closing.Exact
public import CertiLean.Tactic.Certify.Closing.Float
public import CertiLean.Tactic.Certify.Closing.Number
public import CertiLean.Tactic.Certify.Contract.Module
public import CertiLean.Tactic.Certify.DispatcherNodes
public import CertiLean.Tactic.Certify.Fresh.BytesRoute
public import CertiLean.Tactic.Certify.IP.Closing
public import CertiLean.Tactic.Certify.Scalar.ExportClosing
public import CertiLean.Tactic.Certify.String.Tests
public import CertiLean.Tactic.Certify.String.WriteCalls

/-!
# Selecting and checking calls of a single table

A body whose unresolved calls all belong to one table is checked under that table's profile.
The same row supplies the program checks, runtime and closing theorem. The kernel checks
the resulting proof against the generated program, including every definition lookup.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header

/-- Apply a slice theorem to its lookup equalities. The unbox lookup also supplies
the choice of header, which is checked together with the other definitions. -/
private def sliceProof (slice program nodup inlineE : Expr) : MetaM Expr := do
  let lemmaE := mkApp2 slice program nodup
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
    (checked : Name) (member slice : Expr) (symbol : String) : MetaM Expr := do
  let target := mkApp2 (mkConst checked) program member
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
def exactChecks (evaluation : Evaluation) (input program nodup : Expr) : TermElabM Expr := do
  let check := checkedSlice evaluation input program nodup ``DivExact.Checked
  return mkApp3 (mkConst ``DivExact.Checks.mk) program
    (← check (mkConst ``Source.Model.ExactOp.nat) (mkConst ``NatDivExact.Slice.of_lookups)
      Source.Model.ExactOp.nat.symbol)
    (← check (mkConst ``Source.Model.ExactOp.int) (mkConst ``IntDivExact.Slice.of_lookups)
      Source.Model.ExactOp.int.symbol)

deriving instance ToExpr for Source.ScalarKind
deriving instance ToExpr for Source.Model.BoundedWord

/-- Each runtime table lists operations and symbols in the same order. -/
private def runtimeExternals (evaluation : Evaluation) (program : Expr)
    (kind : Source.Model.RuntimeTable) (externals op : Name) : TermElabM Expr :=
  tableExternals externals op program evaluation (kind.all.map kind.table.symbol)

/-- Check the helper sets of the unsigned and of the signed conversion of each kind independently. -/
private def numberChecks (evaluation : Evaluation) (input program nodup : Expr) : TermElabM Expr := do
  let check := checkedSlice evaluation input program nodup ``Number.Checked
  let kinds := Contract.OfNat.kinds.toArray
  let bounded ← kinds.mapM fun kind => do
    let w := Source.Model.BoundedWord.word kind
    let slice := if (Contract.OfNat.clightKind kind).wide then ``Number.wide_of_lookups
      else ``Number.narrow_of_lookups
    check (mkApp (mkConst ``Source.Model.NumberOp.ofNatLT) (toExpr w)) (mkApp (mkConst slice) (toExpr kind))
      w.symbol
  let signed ← kinds.mapM fun kind =>
    check (mkApp (mkConst ``Source.Model.NumberOp.toInt) (toExpr kind))
      (mkApp (mkConst ``Number.toInt_of_lookups) (toExpr kind))
      (Source.Model.NumberOp.toInt kind).symbol
  return mkAppN (mkConst ``Number.Checks.mk) (#[program,
    ← runtimeExternals evaluation program .numbers ``Number.Externals ``Source.Model.NumberOp] ++ bounded ++ signed)

deriving instance ToExpr for Source.Model.RuntimeTable

/-- The proof that the definitions of the program at the C names of the operations of a table are the
ones that its contracts describe: at a runtime table the statement that the counted route takes
(`(routeTable kind).Defined program`), which is also the one of the standalone route. -/
def definitionChecks (table : Body.ExternTable) (evaluation : Evaluation)
    (input program nodup : Expr) : TermElabM Expr :=
  match table with
  | .nat => natExternalsAt program evaluation
  | .exacts => exactChecks evaluation input program nodup
  | .runtime kind =>
      let check := runtimeExternals evaluation program kind
      match kind with
      | .bytes => check ``ByteArrayCall.Externals ``Source.Model.ByteArrayOp
      | .floats => check ``FloatCall.Externals ``Source.Model.FloatOp
      | .ip => check ``IPCall.Externals ``Source.Model.IPOp
      | .writes => check ``ByteWrite.Externals ``Source.Model.ByteWriteOp
      | .scalars => check ``ScalarExport.Externals ``Source.Model.ScalarOp
      | .names => check ``NameCall.Externals ``Source.Model.NameOp
      | .panics => check ``PanicCall.Externals ``Source.Model.PanicOp
      | .refs => check ``RefCall.Externals ``Source.Model.RefOp
      | .stringWrites => check ``Source.Model.StringWriteOp.Externals ``Source.Model.StringWriteOp
      | .numbers => numberChecks evaluation input program nodup
      | .freshBytes => check ``FreshBytes.Externals ``Source.Model.FreshBytesOp
      | .stringTests => check ``StringTests.Externals ``Source.Model.StringTestOp
      | .owners => check ``OwnedCall.Externals ``Source.Model.OwnedOp
      | .arrayMarks => check ``ArrayLinearCall.Externals ``Source.Model.ArrayHeaderOp
      | .allocations => check ``AllocationCall.Externals ``Source.Model.FreshCall
      | .promises => check ``PromiseCall.Externals ``Source.Model.PromiseOp
      | .waits => check ``WaitCall.Externals ``Source.Model.WaitOp

/-- The declarations required to close the standalone table selected by the body search. -/
structure TableRoute where
  op : Name
  runtime : Name
  profile : Name
  claim : Name
  closing : Name
  table : Body.ExternTable
  calls : String
  model : String
  tie : String

/-- The checks of the definitions for a standalone table. -/
def TableRoute.check (route : TableRoute) (evaluation : Evaluation) (input program nodup : Expr) :
    TermElabM Expr :=
  definitionChecks route.table evaluation input program nodup

/-- Select the matching runtime, validator profile, definition checks and refinement claim.
All rows close the same kind of proof over a declaration whose name is outside the table. A table
that only the counted route takes has no row. -/
def TableRoute.of? : Body.ExternTable → Option TableRoute
  | .nat => some {
      op := ``Source.Model.NatCallOp
      runtime := ``EndToEnd.natCallRuntime
      profile := ``BodyProfile.natCall
      claim := ``EndToEnd.NatCallRefines
      closing := ``Closing.Input.CalleeEntryReady.natCallRefines
      table := .nat
      calls := "the calls of the exported `Nat` runtime functions"
      model := "the calls of the table"
      tie := "the MPZ tie" }
  | .runtime .bytes => some {
      op := ``Source.Model.ByteArrayOp
      runtime := ``EndToEnd.byteArrayCallRuntime
      profile := ``BodyProfile.byteArrayCall
      claim := ``EndToEnd.ByteArrayCallRefines
      closing := ``Closing.Input.CalleeEntryReady.byteArrayCallRefines
      table := .runtime .bytes
      calls := "the reads of a byte array"
      model := "the reads"
      tie := "the MPZ tie and the byte array tie" }
  | .runtime .floats => some {
      op := ``Source.Model.FloatOp
      runtime := ``EndToEnd.floatCallRuntime
      profile := ``BodyProfile.floatCall
      claim := ``EndToEnd.FloatCallRefines
      closing := ``Closing.Input.CalleeEntryReady.floatCallRefines
      table := .runtime .floats
      calls := "the reads of a float array"
      model := "binary64 reads"
      tie := "the MPZ tie and the scalar array tie" }
  | .runtime .ip => some {
      op := ``Source.Model.IPOp
      runtime := ``EndToEnd.ipRuntime
      profile := ``BodyProfile.ip
      claim := ``EndToEnd.IPRefines
      closing := ``Closing.Input.CalleeEntryReady.ipRefines
      table := .runtime .ip
      calls := "the IP address conversions"
      model := "the address parser and printer"
      tie := "the address and string representations" }
  | .runtime .writes => some {
      op := ``Source.Model.ByteWriteOp
      runtime := ``EndToEnd.byteWriteRuntime
      profile := ``BodyProfile.byteWrite
      claim := ``EndToEnd.ByteWriteRefines
      closing := ``Closing.Input.CalleeEntryReady.byteWriteRefines
      table := .runtime .writes
      calls := "byte array writes"
      model := "byte array reads and writes"
      tie := "the byte array tie, counts and storage permissions" }
  | .runtime .numbers => some {
      op := ``Source.Model.NumberOp
      runtime := ``EndToEnd.numberCallRuntime
      profile := ``BodyProfile.numberCall
      claim := ``EndToEnd.NumberCallRefines
      closing := ``Closing.Input.CalleeEntryReady.numberCallRefines
      table := .runtime .numbers
      calls := "the integer conversions, the trailing-zero count and the hash functions"
      model := "the calls of the table"
      tie := "the MPZ tie, with count agreement for consuming calls" }
  | .runtime .scalars => some {
      op := ``Source.Model.ScalarOp
      runtime := ``EndToEnd.scalarExportRuntime
      profile := ``BodyProfile.scalarExport
      claim := ``EndToEnd.ScalarExportRefines
      closing := ``Closing.Input.CalleeEntryReady.scalarExportRefines
      table := .runtime .scalars
      calls := "the exported functions on floats"
      model := "the calls of the table"
      tie := "no condition on the caller's memory" }
  | .runtime .names | .runtime .panics | .runtime .refs | .runtime .stringWrites
  | .runtime .freshBytes | .runtime .stringTests | .runtime .arrayMarks | .runtime .owners
  | .runtime .allocations | .runtime .promises | .runtime .waits => none
  | .exacts => some {
      op := ``Source.Model.ExactOp
      runtime := ``EndToEnd.exactRuntimeAt
      profile := ``BodyProfile.exactAt
      claim := ``EndToEnd.ExactCallRefines
      closing := ``Closing.Input.CalleeEntryReady.checkedExactRefines
      table := .exacts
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
    of? (.runtime .writes)
  else of? table

end CertiLean.Tactic.Certify.Verdict
